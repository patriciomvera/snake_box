import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s35810 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506533) (lf 57349) (lf 57349)) (node (lf 10847144912193109417990) (lf 128656283091016) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1646665) (lf 1130512367248523272) (lf 1646665) (lf 1646665)) (node (lf 15772442827) (lf 1044936277747367944) (lf 15772442827) (lf 15772442827))) (node (node (lf 9740205143287027277830) (lf 11543863340) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12819226795) (lf 9150539918246993887276) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 137998776270870) (lf 14966972615) (lf 14966972615)) (node (lf 7986798679) (lf 6051252713483388846100) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 1144030862041055243) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 954865381355978810) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711885013) (lf 1130512369261789222) (lf 16711885013) (lf 16711885013)) (node (lf 3260681) (lf 7010483408616565243930) (lf 3260681) (lf 3260681))) (node (node (lf 2214813717) (lf 1144024264971190296) (lf 2214813717) (lf 2214813717)) (node (lf 106115557171377) (lf 9372062992111659581512) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930162520101) (lf 1103503967784779846) (lf 59930162520101) (lf 59930162520101)) (node (lf 3522869) (lf 1044939579503476798) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335429) (lf 3506547) (lf 1335429) (lf 1335429)) (node (lf 129205167038635) (lf 125358956118106) (lf 129205167038635) (lf 129205167038635)) (node (lf 57730333810761) (lf 1130494775330652172) (lf 57730333810761) (lf 57730333810761)) (node (lf 2089135) (lf 5534689831825006821388) (lf 2089135) (lf 2089135))) (node (node (lf 1155085) (lf 1138774) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 8043618185729653817398) (lf 11879686289) (lf 11879686289)) (node (lf 102157552558725185994768402) (lf 137999044706330) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136904835801273) (lf 7305703368091958116372) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7748434236364146507923) (lf 12885426200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 9371999934020294885434) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825607806998102042) (lf 1130512369530224682) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277079) (lf 7969732118148251156512) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 1117018059967332376) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 9371999948313946046548) (lf 13356277955) (lf 13356277955)) (node (lf 1099004218327990436) (lf 5460866824533992112136) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440961) (lf 8560199085085080240196) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416805) (lf 7822239236948668891180) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874296258696) (lf 1130491477332590612) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1007667) (lf 6051225687487578062860) (lf 1007667) (lf 1007667))) (node (node (lf 647199) (lf 981879282806915083) (lf 647199) (lf 647199)) (node (lf 20669939732) (lf 8412670160794827784246) (lf 20669939732) (lf 20669939732)) (node (lf 12544182333624451366932) (lf 137999447359520) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 893021) (lf 891794095449096212) (lf 893021) (lf 893021))) (node (node (lf 47830836387863) (lf 1116987273641295896) (lf 47830836387863) (lf 47830836387863)) (node (lf 69823350956091) (lf 1144019866924793920) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451359) (lf 138000521101360) (lf 69825364451359) (lf 69825364451359)) (node (lf 3490077) (lf 792723699739787300) (lf 3490077) (lf 3490077))) (node (node (lf 2886000675) (lf 109963377180726) (lf 2886000675) (lf 2886000675)) (node (lf 13490495683) (lf 9371999951612480929882) (lf 13490495683) (lf 13490495683)) (node (lf 127008828350631) (lf 8559955857719852957704) (lf 127008828350631) (lf 127008828350631)) (lf 3195211))) (node (node (node (lf 1105927) (lf 1138712) (lf 1105927) (lf 1105927)) (node (lf 792728653582860428) (lf 8412580083304722071596) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13624713357) (lf 1130488178931875862) (lf 13624713357) (lf 13624713357)) (node (lf 2056371) (lf 972878683977744396) (lf 2056371) (lf 2056371))) (node (node (lf 3288473613) (lf 105558888153099) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669463) (lf 9150620988537844842550) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151126) (lf 1103492970386636836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 7969732112650693017622) (lf 3187075) (lf 3187075))) (node (node (lf 48929945329673) (lf 981886979388424216) (lf 48929945329673) (lf 48929945329673)) (node (lf 140200551866543) (lf 1026930672914841672) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859683) (lf 134705745166440) (lf 1859683) (lf 1859683)) (node (lf 3326251) (lf 909828290939273254) (lf 3326251) (lf 3326251))) (node (node (lf 6778298373) (lf 136351925076026) (lf 6778298373) (lf 6778298373)) (node (lf 56629748359235) (lf 1130491476527284232) (lf 56629748359235) (lf 56629748359235)) (node (lf 16712016103) (lf 7969714090555602108424) (lf 16712016103) (lf 16712016103)) (lf 3408215)))) (node (node (node (node (lf 548869) (lf 3457383) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 119860995244116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 137997836746760) (lf 40136939708425) (lf 40136939708425)) (node (lf 1126029114627145898) (lf 7969876220142187741192) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 109960357789828) (lf 12483354682) (lf 109960357789828) (lf 109960357789828)) (node (lf 1564847) (lf 1116987273641639980) (lf 1564847) (lf 1564847)) (node (lf 1513254010252492816) (lf 1103509462121775126) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16712130791) (lf 720657309608706068) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570224147) (lf 139647037456470) (lf 5570224147) (lf 5570224147)) (node (lf 16644571321) (lf 1026922976333447226) (lf 16644571321) (lf 16644571321)) (node (lf 1794139) (lf 137999850012710) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 6272640667264605274138) (lf 3195149) (lf 3195149))) (node (node (lf 2214764557) (lf 1035944469373550616) (lf 2214764557) (lf 2214764557)) (node (lf 869299194305118384) (lf 1053958868151484500) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 57731139018789) (lf 134703731048522) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359035) (lf 108863999836230) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 6862972516324592599178) (lf 139652607492186) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128106595147973) (lf 1130500272888872972) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114685615) (lf 6124985642184786214924) (lf 17114685615) (lf 17114685615))) (node (node (lf 11610988677) (lf 15301640203) (lf 11610988677) (lf 11610988677)) (node (lf 450611) (lf 7822284278442500816950) (lf 450611) (lf 450611)) (node (lf 14698569923) (lf 1130494776672829472) (lf 14698569923) (lf 14698569923)) (node (lf 1121530463204868280) (lf 882806691967041556) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 5704458261) (lf 14630469656) (lf 5704458261) (lf 5704458261)) (node (lf 102816351084699) (lf 8043681241621995257920) (lf 102816351084699) (lf 102816351084699)) (node (lf 1126021967331868874) (lf 134701583564842) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3490073) (lf 891813892027105312) (lf 3490073) (lf 3490073))) (node (node (lf 6375596055) (lf 105564659515436) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 1117012562409111638) (lf 13624729795) (lf 13624729795)) (node (lf 56631493189671) (lf 5903624711100845686792) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178821) (lf 8560289157077627813956) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786243596) (lf 8486322023603420708908) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 58829979607107) (lf 1130496974890811412) (lf 58829979607107) (lf 58829979607107)) (node (lf 13651140118577370775602) (lf 7453178237092054122508) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1187975) (lf 981884780365135883) (lf 1187975) (lf 1187975)) (node (lf 34638307680295) (lf 981884780365398070) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098997070630109380) (lf 1103473179177041956) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16779215036) (lf 909808493958610964) (lf 16779215036) (lf 16779215036))) (node (node (lf 84023517546408279781031942) (lf 900819985864507416) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823216705591) (lf 8486529200181396406336) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357382577569822) (lf 134702926594110) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227941) (lf 972878685588357156) (lf 3227941) (lf 3227941))) (node (node (lf 11476967587) (lf 125356540198966) (lf 11476967587) (lf 11476967587)) (node (lf 14295834821) (lf 9150639029324633423974) (lf 14295834821) (lf 14295834821)) (node (lf 135805189808295) (lf 7305586267904576503816) (lf 135805189808295) (lf 135805189808295)) (lf 3211601))) (node (node (node (lf 581639) (lf 116553869885451) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 9371810775139363586092) (lf 1433647) (lf 1433647)) (node (lf 13557596300) (lf 1130494776001740822) (lf 13557596300) (lf 13557596300)) (node (lf 9224480056518695862450) (lf 828744804740546580) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5435957257) (lf 981894678989979720) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 864793388808405050) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882133) (lf 1103503965503078436) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260675) (lf 828759098526138390) (lf 3260675) (lf 3260675))) (node (node (lf 10330573015638421438472) (lf 954868679756480536) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1144019871287656622) (lf 1144024264971305032) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7181492323) (lf 1130525565012131902) (lf 7181492323) (lf 7181492323)) (node (lf 3457325) (lf 1044936279760633894) (lf 3457325) (lf 3457325))) (node (node (lf 94569074278532) (lf 12885606464) (lf 94569074278532) (lf 94569074278532)) (node (lf 56630687948871) (lf 1130494775062216712) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241481) (lf 7305649318299359805448) (lf 15638241481) (lf 15638241481)) (lf 3342681)))) (node (node (node (node (lf 548875) (lf 3441003) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 136353669906516) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 1130525561388253192) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925351) (lf 7969885227341442498568) (lf 1925351) (lf 1925351))) (node (node (lf 106507) (lf 13422878792) (lf 106507) (lf 106507)) (node (lf 1369121227842879504) (lf 9371972904725949218860) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1728595) (lf 1130494776270176282) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 738671708118220820) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 1144034160575987723) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 8412697184591615311930) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909905995) (lf 1130531060959739942) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211535) (lf 7453250302382673575962) (lf 3211535) (lf 3211535))) (node (node (lf 1279072873855795220) (lf 119852807929880) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 869298094524989600) (lf 8634058127770183745620) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 13134550210374361710628) (lf 1130531063375659082) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3506491) (lf 111063023091786) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 8633913991695749628042) (lf 139653278580836) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128106595147913) (lf 1103492968776024076) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908913) (lf 7010429357724455305228) (lf 1908913) (lf 1908913))) (node (node (lf 253969) (lf 15704342539) (lf 253969) (lf 253969)) (node (lf 3959873587) (lf 7822320307239519846454) (lf 3959873587) (lf 3959873587)) (node (lf 51132995625029) (lf 1130500274231050272) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007707) (lf 999900282278887444) (lf 1007707) (lf 1007707))) (node (node (lf 10000416900) (lf 16643981336) (lf 10000416900) (lf 10000416900)) (node (lf 9224218816401005428890) (lf 9371846814931498893376) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956382669815962) (lf 134702523875376) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244315) (lf 1044936279357980704) (lf 3244315) (lf 3244315))) (node (node (lf 4362346521) (lf 119858310889516) (lf 4362346521) (lf 4362346521)) (node (lf 15235375299) (lf 1117018059967332438) (lf 15235375299) (lf 15235375299)) (node (lf 15638257891) (lf 828743704423596040) (lf 15638257891) (lf 15638257891)) (node (lf 3342661) (lf 1044957166320730192) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059301) (lf 7084387488397454164012) (lf 103915460059301) (lf 103915460059301)) (node (lf 99740291233317385788735498) (lf 1130512368053829652) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007251) (lf 6272631652368769122316) (lf 2007251) (lf 2007251))) (node (node (lf 1695883) (lf 954865381221548043) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578646) (lf 1116992771199778870) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1098997070629994644) (lf 1130500274499485732) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1720444884832141374) (lf 6272586621870053474326) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 18143619768341) (lf 1026920777309929496) (lf 18143619768341) (lf 18143619768341)) (node (lf 96114251522628260181950494) (lf 9372062987713613070400) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17114587355) (lf 138001998348358) (lf 17114587355) (lf 17114587355)) (node (lf 3227943) (lf 7969885242734605287460) (lf 3227943) (lf 3227943))) (node (node (lf 12013854883) (lf 139650191573046) (lf 12013854883) (lf 12013854883)) (node (lf 117111478853765) (lf 1130480481410842632) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273498697) (lf 6272586614173472079880) (lf 57731273498697) (lf 57731273498697)) (lf 3277139))) (node (node (node (lf 1630343) (lf 125351036649483) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 8633977040986658373676) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 134702523662358) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 8559964871516177481748) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 1117002667811340360) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 9371810782835944980538) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882073) (lf 1130496976098770982) (lf 66526426882073) (lf 66526426882073)) (node (lf 3350935) (lf 999900282413105174) (lf 3350935) (lf 3350935))) (node (node (lf 50029859659795) (lf 1116998268757737496) (lf 50029859659795) (lf 50029859659795)) (node (lf 175926223028272) (lf 9371927884122838220872) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 134703328395332) (lf 15369789603) (lf 15369789603)) (node (lf 3260721) (lf 909820588586516522) (lf 3260721) (lf 3260721))) (node (node (lf 1026915284114751620) (lf 128655746220096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768159698950) (lf 1130500272620437512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 7453250292487068925960) (lf 1925227) (lf 1925227)) (lf 3539291)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 15435874390) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 1130484879725854732) (lf 57729796874309) (lf 57729796874309)) (node (lf 2089191) (lf 972852292208951304) (lf 2089191) (lf 2089191))) (node (node (lf 1155211) (lf 14227767307) (lf 1155211) (lf 1155211)) (node (lf 11879702701) (lf 9372062976718496792620) (lf 11879702701) (lf 11879702701)) (node (lf 5839151171) (lf 1130507970409906202) (lf 5839151171) (lf 5839151171)) (node (lf 206716307161176) (lf 747678907372978196) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013723795) (lf 1144039658134208523) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559979) (lf 9371927876426256826426) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825608357357961290) (lf 138001058709546) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326223) (lf 999900282681540634) (lf 3326223) (lf 3326223))) (node (node (lf 2214846491) (lf 139646433148952) (lf 2214846491) (lf 2214846491)) (node (lf 5570601027) (lf 8634103163766457532500) (lf 5570601027) (lf 5570601027)) (node (lf 128108474179749) (lf 138004279394384) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309887) (lf 891820483728162884) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 59926672416811) (lf 139653681234026) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668906121) (lf 1103464382010146836) (lf 128107668906121) (lf 128107668906121)) (node (lf 974931) (lf 666609716033650700) (lf 974931) (lf 974931))) (node (node (lf 385035) (lf 17046757502) (lf 385035) (lf 385035)) (node (lf 12550824099) (lf 8633977046484216512566) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 891800695404544032) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056411) (lf 7305793440084505690132) (lf 2056411) (lf 2056411))) (node (node (lf 14228299908) (lf 94563771711512) (lf 14228299908) (lf 14228299908)) (node (lf 12953559213) (lf 9150539929242110165056) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 1130512369932877872) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 828753601907441700) (lf 3375389) (lf 3375389))) (node (node (lf 12886220944) (lf 136350985551916) (lf 12886220944) (lf 12886220944)) (node (lf 55531042054213) (lf 1144050653250650198) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805324288199) (lf 7453151213295266594824) (lf 135805324288199) (lf 135805324288199)) (lf 3260743))) (node (node (node (lf 13221601413) (lf 116557292929035) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 7379562415175108132908) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772246211) (lf 137998642053140) (lf 15772246211) (lf 15772246211)) (node (lf 2023635) (lf 828755799320117260) (lf 2023635) (lf 2023635))) (node (node (lf 927837190414745734) (lf 1053944574500093963) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 105015777091751) (lf 8486529194683838267446) (lf 105015777091751) (lf 105015777091751)) (node (lf 47834326425623) (lf 1103489671851704356) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783935) (lf 720658409120333846) (lf 17114783935) (lf 17114783935))) (node (node (lf 48930482233367) (lf 864793387331960856) (lf 48930482233367) (lf 48930482233367)) (node (lf 140200686117047) (lf 8634031099575349706824) (lf 140200686117047) (lf 140200686117047)) (node (lf 14899937440) (lf 16845832272) (lf 14899937440) (lf 14899937440)) (node (lf 3162411) (lf 828759099599880230) (lf 3162411) (lf 3162411))) (node (node (lf 8338730055520019054755) (lf 119859250413626) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182341) (lf 1103464381204840456) (lf 125908377182341) (lf 125908377182341)) (node (lf 1621361843598311496) (lf 8559982879317617229832) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3473749))) (node (node (node (lf 9739988966106397196292) (lf 139646432641035) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879702695) (lf 8043735273822407524396) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 1130512368188047382) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 7010456383720266088468) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456905) (lf 981901273039798283) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651826838) (lf 8412616119798322495546) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426767385) (lf 138001058676774) (lf 66526426767385) (lf 66526426767385)) (node (lf 3383707) (lf 882787995705966614) (lf 3383707) (lf 3383707))) (node (node (lf 102264984453258) (lf 981894675969933336) (lf 102264984453258) (lf 102264984453258)) (node (lf 106115691421857) (lf 8634112164368642523208) (lf 106115691421857) (lf 106115691421857)) (node (lf 15772442787) (lf 134703462613062) (lf 15772442787) (lf 15772442787)) (node (lf 3391797) (lf 882809992917844030) (lf 3391797) (lf 3391797))) (node (node (lf 56628540203047) (lf 13422477384) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486430125394151096454) (lf 1130507969201946632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13355992207901063921706) (lf 891813890416492552) (lf 13355992207901063921706) (lf 13355992207901063921706)) (lf 3375461))))) (node (node (node (node (node (lf 90117) (lf 3539301) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 136352864600136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 1103492968507588616) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772442795) (lf 7305793433487435923464) (lf 15772442795) (lf 15772442795))) (node (node (lf 79174032212100) (lf 12214919222) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433771) (lf 9371900847131911159852) (lf 1433771) (lf 1433771)) (node (lf 1695943) (lf 1130522263792844822) (lf 1695943) (lf 1695943)) (node (lf 7986798647) (lf 828750302298767380) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 119855827861590) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 8634031091878768312378) (lf 136352328261814) (lf 136352328261814)) (node (lf 136903762026697) (lf 1103492970520854566) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293449) (lf 7453205266386399789082) (lf 3293449) (lf 3293449))) (node (node (lf 2214813709) (lf 116554004594712) (lf 2214813709) (lf 2214813709)) (node (lf 106115557171361) (lf 981901273039814740) (lf 106115557171361) (lf 106115557171361)) (node (lf 55531981545509) (lf 1130525565549002822) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359031) (lf 891820490707484740) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597573) (lf 3539315) (lf 1597573) (lf 1597573)) (node (lf 102816082649251) (lf 126458467762266) (lf 102816082649251) (lf 102816082649251)) (node (lf 48933703852041) (lf 1103475376589717516) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114685671) (lf 5682263784414951669772) (lf 17114685671) (lf 17114685671))) (node (node (lf 9887652990688889487364) (lf 14630469643) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12953460881) (lf 8412553067204515938358) (lf 12953460881) (lf 12953460881)) (node (lf 14698586323) (lf 1130525562596212762) (lf 14698586323) (lf 14698586323)) (node (lf 1121531563521933528) (lf 792714903646765076) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1220629) (lf 13422362648) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 9372062984415078187066) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066955) (lf 1103492970789290026) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293463) (lf 828753601639006240) (lf 3293463) (lf 3293463))) (node (node (lf 4228112411) (lf 1144039658134208536) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 9372062998708729348180) (lf 13624713411) (lf 13624713411)) (node (lf 1099005867796758692) (lf 828739306377019400) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3522881) (lf 972885277557784644) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416781) (lf 819749695953223724) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044953874296242312) (lf 1103472078591655956) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 811091) (lf 6272586616372495335436) (lf 811091) (lf 811091))) (node (node (lf 647215) (lf 1053936877918584843) (lf 647215) (lf 647215)) (node (lf 169328146415636) (lf 8486457137089800208438) (lf 169328146415636) (lf 169328146415636)) (node (lf 12544200348022960848916) (lf 1130525562998865952) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 208915397443676) (lf 7969885233938512265236) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 47832447000599) (lf 1144008871808172056) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356211743) (lf 8412697187890150195264) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825364418639) (lf 1103503966308384816) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522845) (lf 855785095276511268) (lf 3522845) (lf 3522845))) (node (node (lf 3422871587) (lf 116560447045686) (lf 3422871587) (lf 3422871587)) (node (lf 14295802051) (lf 9371981942711529554020) (lf 14295802051) (lf 14295802051)) (node (lf 16577781959) (lf 5903633718300100444168) (lf 16577781959) (lf 16577781959)) (lf 3244363))) (node (node (node (lf 73735) (lf 109960223064088) (lf 73735) (lf 73735)) (node (lf 846773498580123788) (lf 8486367059599694495788) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1654980) (lf 1103469879702585366) (lf 1654980) (lf 1654980)) (node (lf 1859795) (lf 1044936278015803404) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 1144019866924613643) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841255) (lf 9371981917422762115126) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038389123694614) (lf 1130514568150859812) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3195139) (lf 828753600967917590) (lf 3195139) (lf 3195139))) (node (node (lf 48930482233353) (lf 1026922976333217816) (lf 48930482233353) (lf 48930482233353)) (node (lf 864796144299327662) (lf 1035937872303800392) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6913040483) (lf 1130512370872401982) (lf 6913040483) (lf 6913040483)) (node (lf 3375405) (lf 101166210482214) (lf 3375405) (lf 3375405))) (node (node (lf 10773348923200854310916) (lf 139650460008506) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 47834058006599) (lf 1103472077786349576) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257865) (lf 8560009900915381501960) (lf 15638257865) (lf 15638257865)) (lf 3178841)))) (node (node (node (node (lf 548871) (lf 3309929) (lf 548871) (lf 548871)) (node (lf 1035927981061849222) (lf 125358553464916) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852103) (lf 1103500665089097736) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742821) (lf 8191237149027105013768) (lf 7315742821) (lf 7315742821))) (node (node (lf 109960827576454) (lf 12482723851) (lf 109960827576454) (lf 109960827576454)) (node (lf 1450033) (lf 9150566939844758159404) (lf 1450033) (lf 1450033)) (node (lf 184723389923344) (lf 1130531059885998102) (lf 184723389923344) (lf 184723389923344)) (node (lf 16712130743) (lf 7969714097152671875092) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422773267) (lf 139646433148939) (lf 3422773267) (lf 3422773267)) (node (lf 1531963) (lf 1053944574500323386) (lf 1531963) (lf 1531963)) (node (lf 52233044189259) (lf 1103503965637296166) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244301) (lf 828753601236353050) (lf 3244301) (lf 3244301))) (node (node (lf 6241394709) (lf 1053958868151468056) (lf 6241394709) (lf 6241394709)) (node (lf 869299194305118368) (lf 1117009263874195540) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 59930162274341) (lf 138002265931850) (lf 59930162274341) (lf 59930162274341)) (node (lf 3391803) (lf 972886383511928902) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 126459138850916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 134702523580428) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114652879) (lf 6272559594774731063308) (lf 17114652879) (lf 17114652879))) (node (node (lf 774698310208405636) (lf 15436144742) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 483379) (lf 864791189785149494) (lf 483379) (lf 483379)) (node (lf 14698569875) (lf 1103475377931894816) (lf 14698569875) (lf 14698569875)) (node (lf 2056315) (lf 891813891221798932) (lf 2056315) (lf 2056315))) (node (node (lf 1677893637) (lf 15301640216) (lf 1677893637) (lf 1677893637)) (node (lf 9224227824150620029098) (lf 8412616123096857378880) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126021967331868826) (lf 138000118448170) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3522841) (lf 909828290536620064) (lf 3522841) (lf 3522841))) (node (node (lf 6375858207) (lf 109962706092076) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 1144034160575987798) (lf 14161600707) (lf 14161600707)) (node (lf 65427854647335) (lf 6051198663690790535176) (lf 65427854647335) (lf 65427854647335)) (node (lf 3195205) (lf 972886377069412422) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 8633895976193365557292) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175256455500754599946) (lf 1103478675661520916) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023669) (lf 6051252709085342334988) (lf 2023669) (lf 2023669))) (node (node (lf 1433745) (lf 1026920777309929483) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 1026920777310191670) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098997070630109332) (lf 1130494776941264932) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2089087) (lf 972858889278717972) (lf 2089087) (lf 2089087))) (node (node (lf 100065692762246) (lf 954863182198259736) (lf 100065692762246) (lf 100065692762246)) (node (lf 69823216705583) (lf 8634103152771341254720) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913288357382309134366) (lf 138001461477438) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3309861) (lf 7305793448880598712356) (lf 3309861) (lf 3309861))) (node (node (lf 12013838499) (lf 126456051843126) (lf 12013838499) (lf 12013838499)) (node (lf 15369576645) (lf 9371999958209550696550) (lf 15369576645) (lf 15369576645)) (node (lf 9076843046387410583718) (lf 675614716265152520) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244369))) (node (node (node (lf 1122439) (lf 9060401176) (lf 1122439) (lf 1122439)) (node (lf 3288719403) (lf 900814489246040108) (lf 3288719403) (lf 3288719403)) (node (lf 1605772) (lf 1130496975025029142) (lf 1605772) (lf 1605772)) (node (lf 2040053) (lf 7305586274501646270484) (lf 2040053) (lf 2040053))) (node (node (lf 3288604689) (lf 1026930675263766600) (lf 3288604689) (lf 3288604689)) (node (lf 135802505322663) (lf 8043645209526441345082) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106603545) (lf 1130525563267301412) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293443) (lf 891813891356016662) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 105558888153112) (lf 1269787) (lf 1269787)) (node (lf 1144019321196298414) (lf 8412697192288196706376) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15504023779) (lf 1103509464806129726) (lf 15504023779) (lf 15504023779)) (node (lf 3178801) (lf 828759099868315690) (lf 3178801) (lf 3178801))) (node (node (lf 125355869642914) (lf 119859653066816) (lf 125355869642914) (lf 125355869642914)) (node (lf 98530627489893313900199942) (lf 1103475376321282056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899593) (lf 738665111048454152) (lf 136904835899593) (lf 136904835899593)) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3457387) (lf 286739) (lf 286739)) (node (lf 58827831877675) (lf 139652204838996) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166964745) (lf 1103509461182251016) (lf 48933166964745) (lf 48933166964745)) (node (lf 2089195) (lf 8560181037701221892104) (lf 2089195) (lf 2089195))) (node (node (lf 221195) (lf 13422362635) (lf 221195) (lf 221195)) (node (lf 11215908654132681342992) (lf 8634112148975479734316) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839167571) (lf 1130496975293464602) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 7969732111551181389844) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 1144034161448697946) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 8486484160886587736122) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232909905947) (lf 1103478677137915946) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244303) (lf 7453277323980437848090) (lf 3244303) (lf 3244303))) (node (node (lf 1279072873855795212) (lf 125351037157400) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 1597507) (lf 9150566961834990714964) (lf 1597507) (lf 1597507)) (node (lf 13134568224772871192612) (lf 134704670638160) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3522875) (lf 118759604551760) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 136354877866086) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 1130514566540247052) (lf 128107668906181) (lf 128107668906181)) (node (lf 1900720) (lf 7231790286609372577804) (lf 1900720) (lf 1900720))) (node (node (lf 385041) (lf 15704612970) (lf 385041) (lf 385041)) (node (lf 12550856883) (lf 900819986804178998) (lf 12550856883) (lf 12550856883)) (node (lf 51132995624981) (lf 134702523744288) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007675) (lf 1044936278552674324) (lf 1007675) (lf 1007675))) (node (node (lf 14228299922) (lf 17046683672) (lf 14228299922) (lf 14228299922)) (node (lf 9224227823600260169882) (lf 954868679890862144) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241869909) (lf 1130507971886301232) (lf 6241869909) (lf 6241869909)) (node (lf 3277083) (lf 891800692518862880) (lf 3277083) (lf 3277083))) (node (node (lf 4362346513) (lf 125355869110316) (lf 4362346513) (lf 4362346513)) (node (lf 1613893) (lf 1144040757645852758) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 7010429355525432049672) (lf 16577798375) (lf 16577798375)) (lf 3162439))) (node (node (node (lf 13221568645) (lf 9059893259) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 7379535393577343860780) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698537163) (lf 1130514567077117972) (lf 14698537163) (lf 14698537163)) (node (lf 2007219) (lf 828752500785184780) (lf 2007219) (lf 2007219))) (node (node (lf 1433735) (lf 981886979388424203) (lf 1433735) (lf 1433735)) (node (lf 11437512780695877238806) (lf 1144014369366655030) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232775721031) (lf 134702523777060) (lf 52232775721031) (lf 52232775721031)) (node (lf 14093884496544902398014) (lf 828747003898052630) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 13745439023113) (lf 1053942375476805656) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691405495) (lf 954873077937373256) (lf 106115691405495) (lf 106115691405495)) (node (lf 139652943790286) (lf 134703731900490) (lf 139652943790286) (lf 139652943790286)) (node (lf 3260711) (lf 8560181053094384680996) (lf 3260711) (lf 3260711))) (node (node (lf 15235080355) (lf 105565599039546) (lf 15235080355) (lf 15235080355)) (node (lf 15369674949) (lf 1103463281693196296) (lf 15369674949) (lf 15369674949)) (node (lf 66527500755017) (lf 7231817306008113594376) (lf 66527500755017) (lf 66527500755017)) (lf 3375445))) (node (node (node (lf 1122313) (lf 128649974185995) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 9150485875051465343020) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 138001058545686) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 6051225691885624573972) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715085) (lf 1144024265575612488) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 7822320309438543102010) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865737) (lf 1103478676869480486) (lf 66526426865737) (lf 66526426865737)) (node (lf 3449251) (lf 1044936278686892054) (lf 3449251) (lf 3449251))) (node (node (lf 50031738740763) (lf 1144019866924613656) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926223028256) (lf 8634103157169387765832) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772475619) (lf 138001863278660) (lf 15772475619) (lf 15772475619)) (node (lf 3309873) (lf 855785096081817648) (lf 3309873) (lf 3309873))) (node (node (lf 125355869642884) (lf 136352327729216) (lf 125355869642884) (lf 125355869642884)) (node (lf 127007083520195) (lf 134702523547656) (lf 127007083520195) (lf 127007083520195)) (node (lf 59930564976683) (lf 828759097586614280) (lf 59930564976683) (lf 59930564976683)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3391859) (lf 1106053) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 15704342614) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120437257) (lf 1130488178260787212) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892559) (lf 999873890375827464) (lf 1892559) (lf 1892559))) (node (node (lf 1269899) (lf 14228217940) (lf 1269899) (lf 1269899)) (node (lf 12953460911) (lf 7379535399074901999670) (lf 12953460911) (lf 12953460911)) (node (lf 5839151123) (lf 1130511268944838682) (lf 5839151123) (lf 5839151123)) (node (lf 206716307046488) (lf 828755799856988180) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14161207443) (lf 11543085080) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559963) (lf 9371972912422530613306) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357961242) (lf 1130507971483648042) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162391) (lf 882790194729222170) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 1026940568519524376) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 9150611997831264501844) (lf 5033746499) (lf 5033746499)) (node (lf 1099005867797004484) (lf 1103503968992739416) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3350935) (lf 7969885260326791331908) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 139654620758136) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874296258756) (lf 675621316220600340) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 974899) (lf 7969660049559096819724) (lf 974899) (lf 974899))) (node (node (lf 647179) (lf 17046683659) (lf 647179) (lf 647179)) (node (lf 12550824083) (lf 9371846809433940754486) (lf 12550824083) (lf 12550824083)) (node (lf 51132995510293) (lf 1130512368859136032) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056379) (lf 882786896194338836) (lf 2056379) (lf 2056379))) (node (node (lf 1237015) (lf 981879282806915096) (lf 1237015) (lf 1237015)) (node (lf 105565801365676) (lf 981890277923536960) (lf 105565801365676) (lf 105565801365676)) (node (lf 52232909938767) (lf 1103492971191943216) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391773) (lf 828755800930730020) (lf 3391773) (lf 3391773))) (node (node (lf 1335331) (lf 139649520484396) (lf 1335331) (lf 1335331)) (node (lf 11953868501719538221060) (lf 9150612001129799385178) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 128108608413863) (lf 666607517010395144) (lf 128108608413863) (lf 128108608413863)) (lf 3293511))) (node (node (node (lf 11074183301) (lf 9060401163) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511117) (lf 7822284272944942678060) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772377291) (lf 1130522263658627092) (lf 15772377291) (lf 15772377291)) (node (lf 2023603) (lf 828759097855049740) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 1144016568389681163) (lf 1187857) (lf 1187857)) (node (lf 105015777091735) (lf 8634103147273783115830) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641372183) (lf 1103490771363348516) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114587327) (lf 7969714098252183502870) (lf 17114587327) (lf 17114587327))) (node (node (lf 48929945346057) (lf 900822184887795736) (lf 48929945346057) (lf 48929945346057)) (node (lf 140200686117039) (lf 9150539933640156676168) (lf 140200686117039) (lf 140200686117039)) (node (lf 1818784) (lf 134704671424600) (lf 1818784) (lf 1818784)) (node (lf 3195179) (lf 855785095410728998) (lf 3195179) (lf 3195179))) (node (node (lf 1351717) (lf 125356808634426) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 1130485978969063432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257893) (lf 828750301493461000) (lf 15638257893) (lf 15638257893)) (lf 3490133))) (node (node (node (lf 79791760533807327459983364) (lf 11543085063) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819243183) (lf 8412670155297269645356) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 1103492969447112726) (lf 13893198023) (lf 13893198023)) (node (lf 8523800679) (lf 7305604288900155785236) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879587985) (lf 1026937269984591883) (lf 11879587985) (lf 11879587985)) (node (lf 9076653868811560468630) (lf 8633977048683239768122) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691760790363645214744) (lf 1103486373450989606) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3178761) (lf 6051252716781923729434) (lf 3178761) (lf 3178761))) (node (node (lf 119857170497674) (lf 1026930672914726936) (lf 119857170497674) (lf 119857170497674)) (node (lf 106115691389105) (lf 9371981927318366765128) (lf 106115691389105) (lf 106115691389105)) (node (lf 8634112179769926238370) (lf 138001997496390) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424565) (lf 891817192172601406) (lf 3424565) (lf 3424565))) (node (node (lf 10846928735012479320070) (lf 119860189937736) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035937878814244998) (lf 1103489669972656136) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13355992207901063725098) (lf 101164197216264) (lf 13355992207901063725098) (lf 13355992207901063725098)) (lf 3391845))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 139651399532616) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964805) (lf 1130514566271811592) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772246187) (lf 7453367386077380771848) (lf 15772246187) (lf 15772246187))) (node (node (lf 900799099506311300) (lf 12214255627) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226791) (lf 1026915279752052780) (lf 12819226791) (lf 12819226791)) (node (lf 1827023) (lf 1103503964563554326) (lf 1827023) (lf 1827023)) (node (lf 7986667575) (lf 7010483405318030360596) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 125351037157387) (lf 1812127763) (lf 1812127763)) (node (lf 16644513974) (lf 9150539925943575281722) (lf 16644513974) (lf 16644513974)) (node (lf 16711885001) (lf 1130514568285077542) (lf 16711885001) (lf 16711885001)) (node (lf 3326217) (lf 828752501724708890) (lf 3326217) (lf 3326217))) (node (node (lf 6241394715) (lf 981901273039798296) (lf 6241394715) (lf 6241394715)) (node (lf 106115557105825) (lf 1026937269984608340) (lf 106115557105825) (lf 106115557105825)) (node (lf 59930430971973) (lf 1103509465343000646) (lf 59930430971973) (lf 59930430971973)) (node (lf 3424567) (lf 107764488208452) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 129205167055019) (lf 128657491050586) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729796874249) (lf 1130496974353940492) (lf 57729796874249) (lf 57729796874249)) (node (lf 15772475599) (lf 5903624713299868942348) (lf 15772475599) (lf 15772475599))) (node (node (lf 9731940485) (lf 14630871130) (lf 9731940485) (lf 9731940485)) (node (lf 864788446912544912) (lf 9150422830154240180278) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916739) (lf 1130531060154433562) (lf 14295916739) (lf 14295916739)) (node (lf 1121531563521933496) (lf 7969786154746709934100) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 172051) (lf 14227767320) (lf 172051) (lf 172051)) (node (lf 105015911276699) (lf 7822320312737077985344) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 909820591472197674) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 747685504442744864) (lf 3326231) (lf 3326231))) (node (node (lf 6375596059) (lf 100067101294636) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 1026940568519524438) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 5534689829625983565832) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 999906875724660804) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 8043600165833586163756) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 738671711003901972) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 828747003226963980) (lf 811059) (lf 811059))) (node (node (lf 81605370723245044590002182) (lf 900819990092513334) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 20669825044) (lf 9150539923744552026166) (lf 20669825044) (lf 20669825044)) (node (lf 12544200349672429617172) (lf 1103509462792863776) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2056381) (lf 8191246162823429537812) (lf 2056381) (lf 2056381))) (node (node (lf 84022336846697872777953286) (lf 837769590141796376) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823350956087) (lf 9150566950839874437184) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364418591) (lf 1130525564072607792) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244321) (lf 891813892295540772) (lf 3244321) (lf 3244321))) (node (node (lf 6644097059) (lf 12214517814) (lf 6644097059) (lf 6644097059)) (node (lf 15369543875) (lf 9150639028225121796196) (lf 15369543875) (lf 15369543875)) (node (lf 16577781927) (lf 6493929528659879837704) (lf 16577781927) (lf 16577781927)) (lf 3342667))) (node (node (node (lf 188423) (lf 109955994812427) (lf 188423) (lf 188423)) (node (lf 846771849111306380) (lf 8633941012189639344172) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13557596300) (lf 1130491477466808342) (lf 13557596300) (lf 13557596300)) (node (lf 1859763) (lf 5903633724897170210836) (lf 1859763) (lf 1859763))) (node (node (lf 2214731785) (lf 954873081225707592) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841239) (lf 9150639002936354357302) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 134701180911652) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 7010510428015306260502) (lf 3227907) (lf 3227907))) (node (node (lf 10330573015638421454868) (lf 1144016568389681176) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1144019871287689398) (lf 1053952271081717832) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 7181475939) (lf 1130514569895690302) (lf 7181475939) (lf 7181475939)) (node (lf 3391789) (lf 972878685722574886) (lf 3391789) (lf 3391789))) (node (node (lf 125905692565667) (lf 109964048269376) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630151028807) (lf 1130493675550572552) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835915977) (lf 828752500516749320) (lf 136904835915977) (lf 136904835915977)) (lf 3227993)))) (node (node (node (node (lf 155659) (lf 3359083) (lf 155659) (lf 155659)) (node (lf 1035927981531652230) (lf 126458065109076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874311) (lf 1130522262853320712) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742765) (lf 8560172030501967134728) (lf 7315742765) (lf 7315742765))) (node (node (lf 109960827576452) (lf 12886007872) (lf 109960827576452) (lf 109960827576452)) (node (lf 11215908654132681342992) (lf 8486529189186280128556) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1513254010252492816) (lf 1130491477735243802) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 17114783975) (lf 8560009907512451268628) (lf 17114783975) (lf 17114783975))) (node (node (lf 5570256915) (lf 1026940568519524363) (lf 5570256915) (lf 5570256915)) (node (lf 34638576115755) (lf 1116994970223034426) (lf 34638576115755) (lf 34638576115755)) (node (lf 52233044189211) (lf 1130525563401519142) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326221) (lf 6494019610548032061466) (lf 3326221) (lf 3326221))) (node (node (lf 6241296397) (lf 1117009263874179096) (lf 6241296397) (lf 6241296397)) (node (lf 869299194305052832) (lf 1144030862041071700) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 13134568226422340206660) (lf 1103500669518282826) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3440955) (lf 999907981276201030) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 8633913991695816810634) (lf 128658162139236) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 128107668906183) (lf 1130507969470382092) (lf 128107668906183) (lf 128107668906183)) (node (lf 17114652847) (lf 6493920523659648335884) (lf 17114652847) (lf 17114652847))) (node (node (lf 139275) (lf 15435874315) (lf 139275) (lf 139275)) (node (lf 417827) (lf 8043645207327418089526) (lf 417827) (lf 417827)) (node (lf 981901281160872082) (lf 1130496975696117792) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1040507) (lf 101165002522644) (lf 1040507) (lf 1040507))) (node (node (lf 5704458261) (lf 15435874328) (lf 5704458261) (lf 5704458261)) (node (lf 9224227824150620029082) (lf 8633977051981774651456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126021967331803290) (lf 1130525563669954602) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162395) (lf 101165807829024) (lf 3162395) (lf 3162395))) (node (node (lf 1318945) (lf 116559775957036) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 1035953265466703958) (lf 15235342531) (lf 15235342531)) (node (lf 13208400238713586335814) (lf 6124985639985762959368) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3227973) (lf 1044943972181082182) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511147) (lf 9150404810258172526636) (lf 103915728511147) (lf 103915728511147)) (node (lf 12175328513094792527882) (lf 134702523645972) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2056437) (lf 828750301761896460) (lf 2056437) (lf 2056437))) (node (node (lf 1695889) (lf 864793387331960843) (lf 1695889) (lf 1695889)) (node (lf 65425170161703) (lf 1035927976699150390) (lf 65425170161703) (lf 65425170161703)) (node (lf 9002984002601856041108) (lf 1103475378200330276) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826975096895) (lf 999880487445594132) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10134634630) (lf 100061329932312) (lf 10134634630) (lf 10134634630)) (node (lf 96111964126363120197550110) (lf 8634112159970596012096) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 105785658223678075989245982) (lf 134703329247300) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162407) (lf 882795692287361060) (lf 3162407) (lf 3162407))) (node (node (lf 15235063971) (lf 128655075131446) (lf 15235063971) (lf 15235063971)) (node (lf 13490495621) (lf 9372063008604333998182) (lf 13490495621) (lf 13490495621)) (node (lf 1908841) (lf 7969669054559328321544) (lf 1908841) (lf 1908841)) (lf 3293521))) (node (node (node (lf 1237127) (lf 119852807421963) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 8043681230626878980140) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 1103478675795738646) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 675621313334919188) (lf 2007269) (lf 2007269))) (node (node (lf 5436088337) (lf 1035937874518523976) (lf 5436088337) (lf 5436088337)) (node (lf 135802505322647) (lf 8633941019886220738618) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882121) (lf 1103509463061299236) (lf 66526426882121) (lf 66526426882121)) (node (lf 3318163) (lf 101165136740374) (lf 3318163) (lf 3318163))) (node (node (lf 6107160603) (lf 981890277923356696) (lf 6107160603) (lf 6107160603)) (node (lf 1581121) (lf 8486484168583169130568) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 1130531062570352702) (lf 15772459235) (lf 15772459235)) (node (lf 3211569) (lf 972878685991010346) (lf 3211569) (lf 3211569))) (node (node (lf 1026915284114751620) (lf 125357211287616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 1130496974085505032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016073) (lf 7969732104954111623176) (lf 16712016073) (lf 16712016073)) (lf 3391835)))) (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 58827831894059) (lf 14630469718) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729259986953) (lf 1130531058946473992) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925327) (lf 909801896888844296) (lf 1925327) (lf 1925327))) (node (node (lf 352267) (lf 13422911560) (lf 352267) (lf 352267)) (node (lf 1369129474381430800) (lf 9150638997438796218412) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 6107603027) (lf 1130500273828397082) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264484952) (lf 828753600833699860) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14161191059) (lf 1053967664244621323) (lf 14161191059) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 8634058113476532584506) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909840411) (lf 1130500274902138922) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 909828290133966874) (lf 3260687) (lf 3260687))) (node (node (lf 1279072873453092876) (lf 128649974693912) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 4765294659) (lf 9371927890719907987540) (lf 4765294659) (lf 4765294659)) (node (lf 13134568226422339960868) (lf 134705073340496) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3244351) (lf 122058139484240) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 139653412798566) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502109321) (lf 137998105182220) (lf 119310502109321) (lf 119310502109321)) (node (lf 1007735) (lf 7305577262904345001996) (lf 1007735) (lf 1007735))) (node (node (lf 647185) (lf 16644104312) (lf 647185) (lf 647185)) (node (lf 12282388643) (lf 8412616117599299239990) (lf 12282388643) (lf 12282388643)) (node (lf 51133264076869) (lf 138001058627616) (lf 51133264076869) (lf 51133264076869)) (node (lf 2089211) (lf 855765298430066708) (lf 2089211) (lf 2089211))) (node (node (lf 116558232961156) (lf 900814488306286616) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953559227) (lf 8043735284817523802176) (lf 12953559227) (lf 12953559227)) (node (lf 761947) (lf 1103489672657010736) (lf 761947) (lf 761947)) (node (lf 3293467) (lf 8560181050895361425440) (lf 3293467) (lf 3293467))) (node (node (lf 10625612834976808763408) (lf 126455380754476) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 46734143692867) (lf 1117021358502264918) (lf 46734143692867) (lf 46734143692867)) (node (lf 15638257863) (lf 7231790284410349322248) (lf 15638257863) (lf 15638257863)) (lf 3211591))) (node (node (node (lf 10000375941) (lf 1105931) (lf 10000375941) (lf 10000375941)) (node (lf 103915460059277) (lf 8043618180232095678508) (lf 103915460059277) (lf 103915460059277)) (node (lf 15772278987) (lf 134700107169812) (lf 15772278987) (lf 15772278987)) (node (lf 2056439) (lf 7453223273088327909388) (lf 2056439) (lf 2056439))) (node (node (lf 1695879) (lf 981886982677020730) (lf 1695879) (lf 1695879)) (node (lf 105015777091763) (lf 9150566945342316298294) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232775720983) (lf 1103486373316771876) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720444884831944766) (lf 7453178242589612261398) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 48929945346069) (lf 1116992771199516696) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691405487) (lf 8043735289215570313288) (lf 106115691405487) (lf 106115691405487)) (node (lf 14967054497) (lf 138002266783818) (lf 14967054497) (lf 14967054497)) (node (lf 3309863) (lf 972867685371740196) (lf 3309863) (lf 3309863))) (node (node (lf 12013887651) (lf 109963645616186) (lf 12013887651) (lf 12013887651)) (node (lf 14295801989) (lf 666607519896076296) (lf 14295801989) (lf 14295801989)) (node (lf 66527500738633) (lf 7453178234893030866952) (lf 66527500738633) (lf 66527500738633)) (lf 3391829))) (node (node (node (lf 40133852209157) (lf 136348502523928) (lf 40133852209157) (lf 40133852209157)) (node (lf 4228243495) (lf 9371846803936382615596) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 1103486372377247766) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 6493947549655459119124) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 116557292945492) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 900822185827434554) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972287513) (lf 1130500274633703462) (lf 48933972287513) (lf 48933972287513)) (node (lf 3514795) (lf 7305766419586253045782) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897410068490) (lf 954873077803057176) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926222913568) (lf 9150611991234194735176) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 1130525565414785092) (lf 15504007331) (lf 15504007331)) (node (lf 3326257) (lf 909828291610361904) (lf 3326257) (lf 3326257))) (node (node (lf 1368103) (lf 139650862661696) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 138001058430984) (lf 127007486189767) (lf 127007486189767)) (node (lf 58830516477995) (lf 855785093397463048) (lf 58830516477995) (lf 58830516477995)) (lf 3342687)))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 1138821) (lf 1138821)) (node (lf 102816082665643) (lf 16643981398) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166948361) (lf 1130491476795719692) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892527) (lf 1044909887320621064) (lf 1892527) (lf 1892527))) (node (node (lf 1400971) (lf 1106006) (lf 1400971) (lf 1400971)) (node (lf 106114751766673) (lf 7822257256844736544822) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107586627) (lf 1130512368456482842) (lf 6107586627) (lf 6107586627)) (node (lf 136905775456441) (lf 7453250299084138692628) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013756563) (lf 12214255640) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 8634112156672061128762) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357895706) (lf 1130511270018580522) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211543) (lf 8560172040397571784730) (lf 3211543) (lf 3211543))) (node (node (lf 4228128799) (lf 1053962166686400536) (lf 4228128799) (lf 4228128799)) (node (lf 5570617411) (lf 9371972926716181774420) (lf 5570617411) (lf 5570617411)) (node (lf 1099005867797004452) (lf 1130525566756962392) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3375425) (lf 8560181070686570725444) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964965) (lf 6863008545114027376684) (lf 59926403964965) (lf 59926403964965)) (node (lf 972888033719779464) (lf 1130488178797658132) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1007715) (lf 8191020978444014092300) (lf 1007715) (lf 1007715))) (node (node (lf 385031) (lf 17046790270) (lf 385031) (lf 385031)) (node (lf 3422855189) (lf 954863182332723254) (lf 3422855189) (lf 3422855189)) (node (lf 12544200349672429731908) (lf 1130514567882424352) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1007725) (lf 8560172037099036901396) (lf 1007725) (lf 1007725))) (node (node (lf 30238247673875) (lf 1026915279751708696) (lf 30238247673875) (lf 30238247673875)) (node (lf 1564735) (lf 1026926274868330560) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 1130514568956166192) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440925) (lf 7453250307880231714852) (lf 3440925) (lf 3440925))) (node (node (lf 2617548835) (lf 102266795671606) (lf 2617548835) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 9371972930014716657754) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15504007367) (lf 7969660047360073564168) (lf 15504007367) (lf 15504007367)) (lf 3342663))) (node (node (node (lf 13221666949) (lf 1105944) (lf 13221666949) (lf 13221666949)) (node (lf 103915460010125) (lf 864785692227010604) (lf 103915460010125) (lf 103915460010125)) (node (lf 129207314768067) (lf 1103509461987557396) (lf 129207314768067) (lf 129207314768067)) (node (lf 2056419) (lf 891813890684928012) (lf 2056419) (lf 2056419))) (node (node (lf 1140957193) (lf 900825487650652224) (lf 1140957193) (lf 1140957193)) (node (lf 101717107859607) (lf 9150611981338590085174) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 891802894427799588) (lf 65426780905495) (lf 65426780905495)) (node (lf 1148555360443547838) (lf 8560009908611962896406) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 18143619751945) (lf 954865381221548056) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911309487) (lf 9371900862525073948744) (lf 105015911309487) (lf 105015911309487)) (node (lf 14899937440) (lf 134705074077790) (lf 14899937440) (lf 14899937440)) (node (lf 3244331) (lf 882806693175001126) (lf 3244331) (lf 3244331))) (node (node (lf 6778298403) (lf 126456320278586) (lf 6778298403) (lf 6778298403)) (node (lf 1630279) (lf 1103466580228128776) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 7305631303900850290696) (lf 136904835916005) (lf 136904835916005)) (lf 3539285))) (node (node (node (lf 9740205138888510980100) (lf 11543830572) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450159) (lf 8486457131592242069548) (lf 1450159) (lf 1450159)) (node (lf 14966972619) (lf 1130514567211335702) (lf 14966972619) (lf 14966972619)) (node (lf 8523800663) (lf 7453178241490100633620) (lf 8523800663) (lf 8523800663))) (node (node (lf 792721505079361672) (lf 1053958868151468043) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 136902151184567) (lf 9150485882748046737466) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691900403601361141784) (lf 1130507971215212582) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3211529) (lf 6272613645666841002010) (lf 3211529) (lf 3211529))) (node (node (lf 119859250946186) (lf 1053952271081603096) (lf 119859250946186) (lf 119859250946186)) (node (lf 106115691389089) (lf 9150639012831959007304) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 1103500669249847366) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 909831590682116158) (lf 3473717) (lf 3473717))) (node (node (lf 10847144907794593103878) (lf 125357748158536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035941177416278150) (lf 1130511267736879112) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 109412288167125515646877738) (lf 972878683709308936) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3424613))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 286725) (lf 286725)) (node (lf 819750800901554310) (lf 14227783764) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259987013) (lf 134699301863432) (lf 57729259987013) (lf 57729259987013)) (node (lf 129207851638955) (lf 882780299124572168) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 900799099506311300) (lf 12482723847) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433767) (lf 1053936877918928940) (lf 1433767) (lf 1433767)) (node (lf 1513254010252492816) (lf 1130525562327777302) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 17114800375) (lf 7305631310497920057364) (lf 17114800375) (lf 17114800375))) (node (node (lf 3422740499) (lf 136348502523990) (lf 3422740499) (lf 3422740499)) (node (lf 136352328261814) (lf 981886979388653626) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354006204616) (lf 134701315129382) (lf 136354006204616) (lf 136354006204616)) (node (lf 3178765) (lf 7453223280784909303834) (lf 3178765) (lf 3178765))) (node (node (lf 1812111373) (lf 1026937269984591896) (lf 1812111373) (lf 1812111373)) (node (lf 106115288670369) (lf 1035944469373567060) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930430971941) (lf 1130531063107223622) (lf 59930430971941) (lf 59930430971941)) (node (lf 3522871) (lf 972885284000301124) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 129205167022243) (lf 136354072559706) (lf 129205167022243) (lf 129205167022243)) (node (lf 119310502125765) (lf 1103478675124649996) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114685647) (lf 6051198665889813790732) (lf 17114685647) (lf 17114685647))) (node (node (lf 11611021453) (lf 15301927012) (lf 11611021453) (lf 11611021453)) (node (lf 1466419) (lf 7379562420672666271798) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 1130493677161185312) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521802424) (lf 855785094202769428) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 204821) (lf 704536) (lf 204821) (lf 204821)) (node (lf 105015911211163) (lf 900825484362317888) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 1130514568553513002) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408153) (lf 7453250305681208459296) (lf 3408153) (lf 3408153))) (node (node (lf 4228112407) (lf 102266124582956) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 1053962166686400598) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 5682263782215928414216) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359043) (lf 1044942872669454404) (lf 3359043) (lf 3359043)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 8412535047308448284716) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 58829979639883) (lf 1103473178103300116) (lf 58829979639883) (lf 58829979639883)) (node (lf 679987) (lf 7010456379322219577356) (lf 679987) (lf 679987))) (node (node (lf 1187979) (lf 954863185621057590) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 9371900852629469298742) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 1130531060557086752) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007229) (lf 8560181044298291658772) (lf 2007229) (lf 2007229))) (node (node (lf 84023517438318590189256710) (lf 864791188308672536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823350956079) (lf 9371927879724791709760) (lf 69823350956079) (lf 69823350956079)) (node (lf 12913148743045081579550) (lf 1130531061630828592) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277089) (lf 101166076264484) (lf 3277089) (lf 3277089))) (node (node (lf 11208532131) (lf 119858981978166) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 9371999957110039068772) (lf 125908377182403) (lf 125908377182403)) (node (lf 15503777959) (lf 828744803935240200) (lf 15503777959) (lf 15503777959)) (lf 3178833))) (node (node (node (lf 319495) (lf 116557292929048) (lf 319495) (lf 319495)) (node (lf 846773498580074636) (lf 9150449846254446313516) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1654924) (lf 1103472078725873686) (lf 1654924) (lf 1654924)) (node (lf 1728691) (lf 6493929535256949604372) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 109960223178824) (lf 3288473609) (lf 3288473609)) (node (lf 100617327796375) (lf 7379562422871689527354) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603593) (lf 137999715794980) (lf 48934106603593) (lf 48934106603593)) (node (lf 3252619) (lf 7453250300183650320406) (lf 3252619) (lf 3252619))) (node (node (lf 10330573015638421454856) (lf 900825483422728216) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1144019871287689390) (lf 1117002666804428872) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 6778806339) (lf 138001460625470) (lf 6778806339) (lf 6778806339)) (node (lf 3440941) (lf 999900283486847014) (lf 3440941) (lf 3440941))) (node (node (lf 125905692565637) (lf 116561118134336) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687899719) (lf 1103473177297993736) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712016101) (lf 7231862342004387381256) (lf 16712016101) (lf 16712016101)) (lf 3277145)))) (node (node (node (node (lf 286731) (lf 3391851) (lf 286731) (lf 286731)) (node (lf 8486322024707295297670) (lf 128657088397396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 1103503963624030216) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693613) (lf 891787498379329544) (lf 7315693613) (lf 7315693613))) (node (node (lf 1138699) (lf 12885426187) (lf 1138699) (lf 1138699)) (node (lf 1369129474381430828) (lf 9150611975841031946284) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 184723389874192) (lf 1130493676758532122) (lf 184723389874192) (lf 184723389874192)) (node (lf 17114783927) (lf 828752501322055700) (lf 17114783927) (lf 17114783927))) (node (node (lf 10134659219) (lf 1053962166686400523) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 1144016568389910586) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398212635) (lf 1103509463195516966) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162383) (lf 828755800259641370) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888104259596) (lf 1144030862041055256) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 869299194036617376) (lf 8412697198885266473044) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13134568226422340206628) (lf 1130525565817438282) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3473723) (lf 1044943977549987910) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (node (lf 8633913990596238000266) (lf 136354743648356) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119310502125705) (lf 1130512367516958732) (lf 119310502125705) (lf 119310502125705)) (node (lf 1144042963649282222) (lf 828743704692031500) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 139271) (lf 15704580202) (lf 139271) (lf 139271)) (node (lf 417811) (lf 8412580088802280210486) (lf 417811) (lf 417811)) (node (lf 1744981) (lf 1103478676466827296) (lf 1744981) (lf 1744981)) (node (lf 1007723) (lf 972878684514615316) (lf 1007723) (lf 1007723))) (node (node (lf 696341) (lf 15704342552) (lf 696341) (lf 696341)) (node (lf 9224227824150619963546) (lf 9150485886046581620800) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126020317460381850) (lf 1130531061228175402) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195163) (lf 972878685319921696) (lf 3195163) (lf 3195163))) (node (node (lf 4362346527) (lf 11543429164) (lf 4362346527) (lf 4362346527)) (node (lf 14161633475) (lf 1053967664244621398) (lf 14161633475) (lf 14161633475)) (node (lf 13208400238713586335782) (lf 6493920521460625080328) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3260741) (lf 1044946171204337738) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 9371765739143089799212) (lf 97318390292621) (lf 97318390292621)) (node (lf 12175328519692063694858) (lf 138001058529300) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2007267) (lf 7010483400919983849484) (lf 2007267) (lf 2007267))) (node (node (lf 1433739) (lf 900822189115768890) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578662) (lf 1053942375477067830) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1098995421161226388) (lf 1103478676735262756) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1720444884832141406) (lf 1044916484390387732) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 12215050374) (lf 981884780365135896) (lf 12215050374) (lf 12215050374)) (node (lf 96114251527134608588390430) (lf 9150639008433912496192) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14967070927) (lf 134703463465030) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 891802891542118436) (lf 3211559) (lf 3211559))) (node (node (lf 11476983971) (lf 136351656640566) (lf 11476983971) (lf 11476983971)) (node (lf 125908377215173) (lf 9372063010803357253738) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755045) (lf 8559964864919107715080) (lf 66527500755045) (lf 66527500755045)) (lf 3342673))) (node (node (node (lf 1368199) (lf 125353386082328) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 8412616112101741101100) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 1130500273559961622) (lf 5436465227) (lf 5436465227)) (node (lf 2007253) (lf 7969669061156398088212) (lf 2007253) (lf 2007253))) (node (node (lf 5436219409) (lf 1053952273028038728) (lf 5436219409) (lf 5436219409)) (node (lf 135801968320663) (lf 9150449853951027707962) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106505241) (lf 1103475378334548006) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326211) (lf 972878684648833046) (lf 3326211) (lf 3326211))) (node (node (lf 6107389979) (lf 1026926274868150296) (lf 6107389979) (lf 6107389979)) (node (lf 35738356162593) (lf 9150566955237920948296) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 1130512371275055172) (lf 15369789635) (lf 15369789635)) (node (lf 3244337) (lf 7453376411968333201450) (lf 3244337) (lf 3244337))) (node (node (lf 125355399856260) (lf 126456722931776) (lf 125355399856260) (lf 125355399856260)) (node (lf 98531217821735768226848774) (lf 1103478674856214536) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1117020816129425608) (lf 828753600028393480) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490139)))) (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 90067113590792198824411146) (lf 15301640278) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852101) (lf 1103463281961631756) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925295) (lf 8560199052099731406856) (lf 1925295) (lf 1925295))) (node (node (lf 614411) (lf 14228185172) (lf 614411) (lf 614411)) (node (lf 1369129474381414416) (lf 9371999926323713490988) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 6107619411) (lf 138001058578458) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161192) (lf 7305658332095684329492) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10403111059) (lf 1117018060974129252) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559987) (lf 9150566947541339553850) (lf 105016045559987) (lf 105016045559987)) (node (lf 50033349713947) (lf 134702523826218) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 101165405175834) (lf 3293455) (lf 3293455))) (node (node (lf 1279072873855746060) (lf 136347495612440) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 5033730115) (lf 8486529211176512684116) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425541) (lf 138003608223824) (lf 128108474425541) (lf 128108474425541)) (node (lf 3277119) (lf 127555697705040) (lf 3277119) (lf 3277119)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 136355146301546) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595131529) (lf 1130525561656688652) (lf 128106595131529) (lf 128106595131529)) (node (lf 974947) (lf 7453151215494289850380) (lf 974947) (lf 974947))) (node (node (lf 253963) (lf 16643981323) (lf 253963) (lf 253963)) (node (lf 12282388627) (lf 8486403093894271664182) (lf 12282388627) (lf 12282388627)) (node (lf 51133264076821) (lf 1130507970812559392) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056427) (lf 7969849205141493235732) (lf 2056427) (lf 2056427))) (node (node (lf 116558232961156) (lf 954857684640038936) (lf 116558232961156) (lf 116558232961156)) (node (lf 12685107373) (lf 8486457142587358347328) (lf 12685107373) (lf 12685107373)) (node (lf 761941) (lf 1103490772168654896) (lf 761941) (lf 761941)) (node (lf 3326235) (lf 1044923081460154400) (lf 3326235) (lf 3326235))) (node (node (lf 12953329809) (lf 128654404042796) (lf 12953329809) (lf 12953329809)) (node (lf 55530236715075) (lf 1144042956669141078) (lf 55530236715075) (lf 55530236715075)) (node (lf 15638257831) (lf 7305577260705321746440) (lf 15638257831) (lf 15638257831)) (lf 3227975))) (node (node (node (lf 11074117765) (lf 102263909990407) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511141) (lf 8633913990591875072044) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504387) (lf 81372115501076) (lf 14698504387) (lf 14698504387)) (node (lf 2023651) (lf 828753600296828940) (lf 2023651) (lf 2023651))) (node (node (lf 1695919) (lf 1026922976333217803) (lf 1695919) (lf 1695919)) (node (lf 101717107957927) (lf 9371927874227233570870) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 1130507971080994852) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783967) (lf 828750302432985110) (lf 17114783967) (lf 17114783967))) (node (node (lf 18143619768329) (lf 1144014369366392856) (lf 18143619768329) (lf 18143619768329)) (node (lf 140200686117051) (lf 8412670170690432434248) (lf 140200686117051) (lf 140200686117051)) (node (lf 1818840) (lf 16443179088) (lf 1818840) (lf 1818840)) (node (lf 3326247) (lf 828755801064947750) (lf 3326247) (lf 3326247))) (node (node (lf 15235113123) (lf 116560715481146) (lf 15235113123) (lf 15235113123)) (node (lf 15369543813) (lf 1130484879457419272) (lf 15369543813) (lf 15369543813)) (node (lf 1621353597059760200) (lf 693629114774667272) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3424597))) (node (node (node (lf 40133852274697) (lf 139647037456408) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702699) (lf 954857684774584364) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 1130507970141470742) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 828747003763834900) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715081) (lf 116554004594699) (lf 10805715081) (lf 10805715081)) (node (lf 9076626847213796245654) (lf 8043681238323460374586) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865689) (lf 134702523793446) (lf 66526426865689) (lf 66526426865689)) (node (lf 3547567) (lf 8560145016600784257046) (lf 3547567) (lf 3547567))) (node (node (lf 120409073868947) (lf 109956934729752) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691421881) (lf 9371972920119112007752) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772442819) (lf 1130514570432561222) (lf 15772442819) (lf 15772442819)) (node (lf 3375413) (lf 972878686393663536) (lf 3375413) (lf 3375413))) (node (node (lf 56628540137507) (lf 116561655005256) (lf 56628540137507) (lf 56628540137507)) (node (lf 927851487757353094) (lf 1103486371437723656) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13355992207901063921738) (lf 882806691161735176) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3473779) (lf 1204357) (lf 1204357)) (node (lf 102815948431523) (lf 17046683734) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729259970569) (lf 1103472078054785036) (lf 57729259970569) (lf 57729259970569)) (node (lf 2089167) (lf 8560289124092278980616) (lf 2089167) (lf 2089167))) (node (node (lf 1663115) (lf 704523) (lf 1663115) (lf 1663115)) (node (lf 12953460909) (lf 837769592020877366) (lf 12953460909) (lf 12953460909)) (node (lf 6107586579) (lf 1130514567479771162) (lf 6107586579) (lf 6107586579)) (node (lf 136905775325369) (lf 828759098391920660) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161240211) (lf 12482723864) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 9150639005135377612858) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584816600607743361050) (lf 1103490771766001706) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227927) (lf 1044919782925271066) (lf 3227927) (lf 3227927))) (node (node (lf 6375612447) (lf 1053967664244621336) (lf 6375612447) (lf 6375612447)) (node (lf 97322144410151951708749891) (lf 9150639019429028773972) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003056068993060733092) (lf 1130531064717836382) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408193) (lf 909834882237677636) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 7379517379178834346028) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044945627757707400) (lf 1103469879568367636) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1007699) (lf 8559955859918876213260) (lf 1007699) (lf 1007699))) (node (node (lf 385055) (lf 954857684640038923) (lf 385055) (lf 385055)) (node (lf 20669939748) (lf 8043735279319965663286) (lf 20669939748) (lf 20669939748)) (node (lf 12544200349672429731860) (lf 134700912476192) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1007709) (lf 7453376399873705295892) (lf 1007709) (lf 1007709))) (node (node (lf 30238650343447) (lf 1053936877918584856) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738356244535) (lf 1116998268757917760) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451407) (lf 134701986218032) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473693) (lf 828759099465662500) (lf 3473693) (lf 3473693))) (node (node (lf 2885984291) (lf 105565330604086) (lf 2885984291) (lf 2885984291)) (node (lf 11953940565910847266820) (lf 9150639022727563657306) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15504007335) (lf 8191020976244990836744) (lf 15504007335) (lf 15504007335)) (lf 3162443))) (node (node (node (lf 13221798021) (lf 196619) (lf 13221798021) (lf 13221798021)) (node (lf 846773498580123812) (lf 8043645201829859950636) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8634058124478159274122) (lf 1130531059751780372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056403) (lf 101164465651724) (lf 2056403) (lf 2056403))) (node (node (lf 2214731789) (lf 954868679756480523) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669479) (lf 9371972910223507357750) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 1130512369127571492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162371) (lf 828752501456273430) (lf 3162371) (lf 3162371))) (node (node (lf 48930482233365) (lf 102260353220632) (lf 48930482233365) (lf 48930482233365)) (node (lf 140200551866551) (lf 981894675970048072) (lf 140200551866551) (lf 140200551866551)) (node (lf 1769632) (lf 138003608961118) (lf 1769632) (lf 1769632)) (node (lf 3309867) (lf 891813892429758502) (lf 3309867) (lf 3309867))) (node (node (lf 6778363941) (lf 128655343566906) (lf 6778363941) (lf 6778363941)) (node (lf 47833655337027) (lf 1130488177992351752) (lf 47833655337027) (lf 47833655337027)) (node (lf 128108608659657) (lf 720650712538939400) (lf 128108608659657) (lf 128108608659657)) (lf 3359063))) (node (node (node (lf 9740205143286557491204) (lf 11543085067) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745452199) (lf 8634031084182186917932) (lf 11745452199) (lf 11745452199)) (node (lf 1695947) (lf 134700241387542) (lf 1695947) (lf 1695947)) (node (lf 8523800631) (lf 693635711844433940) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 1117009264881107028) (lf 1204243) (lf 1204243)) (node (lf 12886417590) (lf 9371846811632964010042) (lf 12886417590) (lf 12886417590)) (node (lf 14564368585) (lf 1103490771497566246) (lf 14564368585) (lf 14564368585)) (node (lf 3227913) (lf 828750302701420570) (lf 3227913) (lf 3227913))) (node (node (lf 981886983751221386) (lf 1117002666804314136) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115691323553) (lf 9371999941716876279880) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139264549) (lf 972886379418288198) (lf 57731139264549) (lf 57731139264549)) (node (lf 3506485) (lf 972881985465417790) (lf 3506485) (lf 3506485))) (node (node (lf 10847144912192639614982) (lf 126457259802696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035941177349128326) (lf 1103490769484300296) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13355992207350703931434) (lf 999900281473581064) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p35810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa2413680670d6a1adc0e090cb08da18bc2d29001220d111e019802b051242ac896913304da07d403381f30d721ad435b86bb06ce0db44d889b710fe420c23684470c5e117c2d291131a4d44ce14490ab0d721ad435d836b05b642346325127855644ca632d12718c20664632514d818a42c43ad4759906a1d62805c0512015452e35c86b71a4e401c6905149813a0a0435d86b7045a08c411981bb2195451e0629145a1d2421a8a1c8250ea145066358c4917da054c0a2513f803e01340279067188330746208187191944f616d9138a277209437f513980da053a89bc6b90d6e30148038c00a247019c891513580ca03148758148a2670afc0e98312a26321243c4512f874611aa896c0eb01ce2f82895c2bf2253414434b51278336068464650f38eb643cc1485125809e0212891c03d00f1448635d86b50cc2195485582f706d51c2641b8708a1034204148511f858e421a7e9c6490d863f4c40c46f98df21b4a88ec6f920a9426e324909b0ff1446e04a80670382441c10c874f223320dc3ad50e9a1d21d4288bc067220d44562409102a2273414602910701ce4002888c70f106a1c1a870c0e1047e0a423a6c099009a02aa378c7bd0ddb031437887188dc31d343aa86e10dda1bec3dd90e0a21f1c4c06246e7818a1c3c38986e10dce1bec3db90e1a1c201f2886c0c507da1c4c885c8250f6d442603380691a01441e0e081fca20b0e6c26d83f0a2071ae435a8552a20300c411850ff80ce1aec35b81fb210e06ec68a82810461421604d9084a1fb401c6c150fb81fe04148338c92a1f332748038c9ea1ef01e40028144a1eb1c24879c8370ed943c602780829853060c61450ef830632b2873d0e7018943b6412871ea1d71c7c874c8250e25439e38a8ff502891dce3768772a1cb438c65181a918c1438e0d081a5190d438600483eca1bf024c04a8c92a1bb03bc0738c08a0fb026483e471b906a1c6a86dc06f01054366032803f01ca055c86bc07921ab031483fd07f0df5434e26d8148a1a30a1403782d9040d1cce40a8732a19f1aec35a837b05b20d92866c2c706da431a865c26d00ce1aec35a80c521061c4c1b686e706ca1d4416381faa13b42743a650c983420512863c28d1ffe07ea862c8350e99430e41b872ea1831b1435d86b704c6099c04e8281217942fe13390bd839208c285dc47d0aa542e641a87b2a16f11c403481a5216b0314859d04b0e1d42c641b8710a15f1aec35a827b215b0dfc1b3507b8cc21954036806f05ee41ea855c6bb0d6a0df41b350a981e2020a853c05701554296087814aa147019c0ab814503f61c8440a8752a143051403c909f8e36427641a86faa137212440c41f38d761adc04e81f29fdb027c7f650998dda1d5284bc04d01054256425880f907a203a849c2db029542463aa80c50dda1c5a842c6bb0d7242120f9c281045907ae0f5802103e5423e35d86b9211b026c0be508b886a41d2844c09b2109421e0e081faa10b045c0bf5083851a4206062876b20ff20d4387507d80aa02aa83dc6bb0d6a034c1b5507981960daa83bc1c7040d41d60358088a0e7131c09a507180de0a140e38208a0df19cc3688fc10d2941b603883a107f541ae011803503d11be642386f9107320e4361506981ee020a833c6bb0d72419604d817ea0c712042a94fc38ce63f0a830c6bb0d6a40ee14483668f0f19bc1e484c88def1bdc3c341d3a0761e220e8c1d103a619a282fc66b0a061794351505d897e416e3ed86990deb1bd441850598cde1b2282bc16f03214156339877aa06740cc3c4505385824146414904f907a1de2826c28b06e1412e37090498f8e1222823c68107ce137a822c68b0cd60bf435350318cd640c2821c1cd006d410633f86d2a07f1be43ce83728f0721243c1477b8d5a1b4a379c77b06e61bcc3d0503d908e40ee4248776a0730b047f8c6c31fe21dea81bc14305a1207640e86488faf20b43eb47eb8fd6212439c47298dea1ca281ac8490fd540ce4248826a0631784351502f81f60a92816c66b0bda1a8a815c4df0fa61f7e42487dea0531aec196832f057208aa813d0210cd1409639e9023905a1dea14dc2a305360362810c031006615ea80fc1d7050608aa270c14309c140761408228a03709fc115501987a6118a24fc495093e0eec00c87a9106a1b7a80bc45b08c5166e336859aa02b139c809c493097940461968ffd013a0724140822a84a307241288228a01f01ac806c0f90105402e0358439011140260898130a00f027c23d83a908bd40160878130a00704c401881eea0030a447ffc74d106a1daa198c6bb066e0cc27fec6bb06613fee35a8ff986721b221fbc07107ed021603580f701093fde3dc8ff5902a1c827f9c6c30ffa3fc6416883e839b072c0e686689fdf01c423d83f69fdb11f422f4feb8c6609f47f4c48501b13f9e237848a9fcb03dc7f1c06b01053f8607b806b086a0212354c5050d513f7e33586a89fbb19ac34386a69fb701ac21b80869fb31ecc41a87c69faf301428a8c109fab1b0c1b8883b107a1e7a7e9c84910713f46141822c9f9f073c1144fcd8d2e163c7e5c8290ff720f43fd4fc98cbe3f1e32886c89f8b171c7d94fc38d2e1b447e0c8271f7f21244234fbd8cee13c434c4fbb823e05ea7dcc6790d313ede25284a7006d3ed634c863b057d3ece0e7827f041d) (ReplayFast.packedGroup 6 0x47a623c851501261ae435b8ce3013e11fc22f8035074611ac8f480f3216e03641418d2a99c7018c35b86bb1a4e362c04e9077050603a467151e788f2145404986b90d6e1aec8f3809f08fe117c01a83a308d647a485b8d2b050608c285bc09301d2103c85b51e98d6e1aec134826f01b208c407a8d14a3cf018c35b86bb197a349c6c580e5013a41dc1418ce38462103c68281c904ea338c8f2c0c5007e478e389913b00f947868ba8d2aa3bf46646bd47198e3203128eecc870a2a31f28edd1db04e646646b151dba2ea466469051d98d721adc6b18d69200e14546b251d782a6051a8eac06302ae051a8e9c2c7040d474686f8c931942473e13990b4a39b412c3d94cb1a2761f2a614cc291961466635a86b72331472e139830f002a005c0ba844904351b9e20a80630dcd472626d9134a2cf055c8b351c780c600fc03c86ff104a1dbc1489197046a346a8e2c70f018929461b7830f14a1470e8cd826f1a35470606290810e1e20d43b591971a3608d466b51bfa1be324c8dec1c1212143e635c86b708ee11e487c51bb88ee362a8dcc6311b31351e6a385b51a7132963188ca4a36f18c46b650fda1fa363a8dac2cd05923f4a848d09103f9464e8c980c4a14f3ffc1004c2d846a30b48538cd69fff3ffc14a51b3818a1c4c4128751233a07f28d8c6a1060546be41e881b903619228d6d18308cd46ae1a089bca32b1ae435a86bb232a0cfc1a28b18968f1ae435a86bb155a2d1c1a48aeaa35314f457451a180c646828d3c29f07194696187834ca34744ec3b751a1807e01e28cfc15701ca09b4850519d8b4a18ba8cdc27304d634ca8ccc5c70c5d465e1b78294a1ef169410450a180c643dc3f9875503f6004c00390a0a1ef018c381872321ed43a68748200998f18c466351958d721ad435d8ad706822a828c9c715232320543cb518f818a1c3c41a876b052942f635a86bb04f60daa858c019018a42c4371475f8fe61d7a668c6b70d76334468a809d2179463613e862ea31701b4087814c8f5b20943d6518983d607bc0e48262a30f01b40a651858f361ef28c1c0990d6e1aec127822ca3031fcc39a5111a22203128bfc05704a645f60e481e8a2f71c440625179870e0c228bbcd15061e34ca8bac09d20ed45ce83f8374a2e30dec17d516f853e098a868c1c721a145b6036814aa2d71a4c1845169a2761c2a8b3c105028945961878216a2c71ad435d91628f1301bc3c4516384f60d9a8b0c095042d457e1a08370a2bb1b1435b86bb04ce099413b8230a0ef1adc35d90768f1720f43c54745a1da1d128adc06b009e41a28acc77922ab0aac829500d80d6013c80651538f9e45463cd870ca27f03d412c82a4a14b026407a8259214d41fe32687a08ddb1bb43e75077839e09fc118503f824e04bc4c546eb8fe61baa802c279040d27c634b88b38d8620a441e883a9057031483f807a8fdb01b485246f58dea1f6a3c4c27920ed1de633986968da720f43f643d1a07e1e220bec6bb0d6e1b4c4ef817d13e21ad451c8341035a0dcc89f879e82fb1b4c1e8817d19320df464b417d8d721adc45986bb02f90f46802813b0da61adc35d89df0d721ad451c88b30cc2195419e8349139a0bd417e8387146e05f41e8464d905a20aa1e8c6b70d76277c15586b5147219cc36286ab192a0f4434c8829107a1de43c582bf062a076c11a821104be26da1e8c6b7125e401436988af0c9a197c27284f709f2056c5078a0117be13241e890688e2f1c5c06250058d6e1aec4ef82ab200a454c1605005a2a21adc35a8a390d76277c15586ab0eee21243c48313068227c47eb89cd0f021e9441988b30c9a1ae432f82fd146e24bc339869909ca13dc27c8a0f1402132c26483d102fa401463046d38d6e1aec4ef86b514721b14369833d06820d244f889cd07160bf451b86730556455416087810f4a20cc34c915789ca157a8aac6b722a7049c497515198e621ee8428c968da71adc35d89df0d72289435a8a390d56286c33e853d0da6212c41e878b10f51f5641e87d4a27f20f43c5913ea29f0aac160513f8d6e1aec4ef86ab10f544ce1bd8c96a227421c1a28294a1f70aac15f50e581361adc35d822f0062419a7ebc2b106920c4a440c0f320f921ee1558312908f212442390548113014404445419fae2f7a223c1f30caa198435a82890d760dac22390e505ee421486f90ab0d8a0a2c1b3839106da41ec35c89bb134e26c4440887b0a8206dc06c454188da11fc2428541210603bc6cb8d8b0a2a32822a0c1730a82328a872c6bb05121ad41b5844720f607cc35b82e921f618bc104846d090a00c483390df21ca1ad435d836b05d20d9c1b68c7300ca34646ac826b01de420a87dc28b21a716dc31950ab84d609b46784ca980ca34b469090fb0352434a620c6b50d760b6c1b544478516111c14490ab0d6a1aec48d8c4120ce0dac842801f05b202246348ca902ae2fa2620c6b913621aec62089a68e9b03c43a64c4182de1ad435d8c9105b20daa61ecc41187a30640c08c1a987b06240c18c3c888f111c8998289215607cc145864d0cbe022400f804f00a644fc83384cf01d6246c86f81f3200226b40948c48811301ac35a86b701060224066862f2197178c3194447888e432c849c06d2125432e0f9844720ce437c14490ab225a44cc8008bed195a31ac0ab891aa003)) (q (ReplayFast.packedGroup 6 0x33c41cd8d73045a0fac61082330f7a454411c51fb80c61c443898837104a1cbc3db91f907d5367e6b984669917322c2d38d0d09b631a2645cd9f09b6322a8fcc1a302da024c00a839b02ea0c3c67150a7818a43ac0a34d4780c61ad435b86bb05120d9c1b5862f06da0b1c31985a50b9a16d46a390a71a0147de1c9839b23d6362a632c16b0d6a1aec0cc8c65196e47d6174836aa3e342bc6b351eb8d721adc8f4c09f08bd479e037827901b1478e61a8d731a5546f632e86550d6a1adc8de51c1850e47028ecc41b090d144e04f86b90d6e117c1d1802904f2144c06c5199850e46628dac65d0caa1ad435b827d0c5e44548da4d8784f2477c8cc8631091a10946c351c780c647aa6bac1a3012635d28d9c0630d6a1adc8d951c1a1a618ba8dec27d0c5e46d631885caa30711c469550efa1de30920b6cfff02d9459e16590a0a20f441c6bb914788de35ea883c47508e2362a87bc26f04ea33d285bc6b50d6e0a0c31785b50c65428e03186b70d763404690809d050608c40dd81fc9fff1ae435a8fd9890a154a6bac105059644d26b9c277230535be8678d588dcf018c06286df8e1e20d43e391f28a2703d423542398076028a0b6c6b90d6e144c0b6809f200e11fc22f8d8307260e8c6ba80410812365c049806301d211c411c8269051235a40d1904a847311c407486b50d6e18bc2d284891fb231020b8c0e708ea1b9a0b6c5131b1e143c28b816f0126018c3558d9701d211bc0b6826904fa0a1c14482831a8a34346b48d2d0382068c06287110e2620dc412875b0ea2420410d9087047217d48da416d8a26363c6cb846f01d2018c35a86bb02e205b469686df017e068c87181991ad2330c1b58367215e0b1c174836d1a8a33ac68646df8d6a1adc31785a50a26363c23780e90126018c35d8cdf1ad20dac36f8c331b0646646868271237930ce2378063073630ca66fc6b50d6e18bc2d2846f01d2024c0318273018a1c443898837104a1cbc3ad87b70ea2472c6208d832332441c6864c4180c630ce20783ec82db1adc2898d9701d2024c03186bb013a41dc11682311a1a08cc01380d905423514136816d210105c62898d8f1b2e03442418d830736103c6198d6902e234b466f8c4121c533ae7ff908699bf1aec35a8367081e144c6c780e90126018c66f826b1a8a0dec6af4cdf88de42d236fc2c71b1e11bc074809300c61edc3dc8825102a1c4c39080c504d609c46a28d0d215e0ba4661916723b905c635a86bb06d60b1c6cb80e90126018c35b9077046234340dd81c919d600fc03e86fb106a1b7c00c8171228d30ce28984831b06103c068846f01d2024c03181a31866473c6964c3380c61adc35d9077046234340e4827523ca33aa289cc33051209a428991d9216e359a289cc33050e09f413480d7019e14342898515034a05bc04980630d721adc66f90a3200e117c1d18d6f1a8235ec6b980e708f20104204904ba3c603126b7c1a50126018c0748473216e03146b7870f0836412a851c0630d56362c69e8d0501d211cc0e080c521221c3c3888713106a20dc412876b0eb61d44148821b03f618342b491b499bf30cc14180d30a2a06948f34c338d721adc87b8c33013e117c01483a301b211ac079855a98671ad435b90f70c5e337c6198515034a35948f891dd020a428c890d0af0ab5428e35a86bb06d60b1c3198d3d0b6e09ac68291210382428c65e51ad85360dec83d50f799be30cc28a81a501261ad435d846d090611fc6bb8d6523e2362c1b591dd01d20b1c08284db226a09ac2ad90af1a7930ce28a81a501261ae435a86b70d7630cc31790f7013e47bc22f8d2b1a36452c0148367053642dc3198d150b6e42aa87bc6b50d6e1aec6b28d8b1a4e0d9c0748473013a41dc1168d05053e452469e4c3381260344236847f1aca362c69380e920ee34148a48d3d230642bc61981831979337e8e0833d0d721ad435b91ad042209cc87b809f200e11fc22f862f006a00a401183a301b211ac06d80f3014e03d431985db03da47dc66f8c79197634e40ab91c6a1ef46b413991c10a2a06940b7809300c61ad435b91dd1b1603a423980c50e1e1c443898835106e20943e3875b0f6e1d4487b862f0b4a47d46bb91991a0a0b2c0e08202a1ef362c23980d101aa43da8d6c515034a024c35c86b7235a47a48f6c09f08fe00a422f4a51846e29428e0c06d067a06940b7809300c61ae435a86b723d2084413991ed013e401c23f845f01b218bc01a80230746036c23580f3014e03d431985db03da47dc6bd8cbb1a7211cc8e051f7834a024c0318479216e33048e08d40a3db14540d2809300c61ad435b8d8b01d211cc062870f0e2620d441287c70ea247b431785a523ea35dc8cc91071a0947d623980e923e7103c24651ed812614546c580e9034a018c23980c50e2620943db8711106e1d6c03680d121ef03342418d77081e43dc8f68216a1ef018c0dd801703820fb487b8d04a3db08cc23380ab00b2118a8f4c515034a024c8d691ef23cf452c8f491e6a35b1adc35d8d8b1a4e11cc04e90770462338c0dd91ec988331046af51479b2e024c23791ad1a5a09c48a351ad9b2e11bc2228093229246b46a251f19aca0a246208d54a3df1aec04e86b7050608c401a86b908fe117a8f6c0630d6a1adc6bb8d8b1a0a120c074847304ea46ca8f5c5a52121) (q (ReplayFast.packedGroup 6 0x1c3c3888713106a20dc41286fb0e5e1edc3a886ff061e33f48e7908700fa02042d282c7001218bc1f580d30286053c63b46ff82da024c0318175000a01f214bc45f052e1bfc87b826d19f91bfe14b8215081e024c03186b50d6e031428991ef050646746aa45138126018c0628713104a1d4438888370e5e1c3c41a876b0df605b46788d1b00fa0014003817503f60cfc14a429788be34cc68a91ef19c5085614b80d70d6a1aec24282151a3247d4871421588fe121414b917501ae103c22f816d00c61ae435a86b70d76144c1b582c705d21ef437f826b18de2e9c10a8b0698df351426d8c6e8f7b0f746968d2718d60e6c65484db0e4a46141f54513881e117c04980630f7a11fc14b917508be05b404980631a363454693826f18c90a5e06b845f00c61ad435d8485052e02fc0d28d191a1a35141b3836b06da0b1c2898ceb1a59144e06b80d10d6e1aec118822d037608cc8634297890a035c22f809300c61ad435d851306d60b1c14b8d0d1a8a09b406291451af50a5e22f829704221bfc85587b384e233d237fc0930dcd0a5e35d80d70d6a144c1b3836d08fe0344207845f0126018c35b8d6f046208b401881c9046635ec3d9826d199600fc03e86ff104a1dbc14b47b381ae035422f80631a7a33441cd803f00fa1bec41a87b307d6136c0a68c6e9af71adc06b80d10d761ad41b3836d1ade08b41198063018a1c4c412875121061ad406b86bb06d60b1c06890ff19e935be0318d1519e209b48c74c21861e2762289c47f01ae0344207845f0126018c35b86bb1842144c11881c919c633f46998cd704da4792671c45f02da024c03190f719c63196062839b0dbd3086207845f0126018c3ded19b2169144e066845f0126018c68a8d1b04de031438788350df61dac03e8291007600f41198c2520fa312222fc7bd04f2117c2368c2123be308423684750a26362a610c46d08e211bc8cc85131aed117e3de827908be30840d191f118c93086610845f0f7a09e48ef8d5f890635ea610c45f0f7a35bc22f87bd04f245d40498c2100c61ad435b862f0c6234ac2d28d6723ee366413984152219337e2428d969843117c3de917502da018c049847f1b16359c695839b04e6031436fcc210e21117e3de82790d721ad436f845f0346319485789138aa6346222fc45f0f7a1b7c48990cf2206357a489c45f215e46ea22fc09300c61b7c3de827908be476c062870f106a1f1c36f8d870f79117e36f8913081e0f743de827922ea18c48818d6902da01cc35c86b70d7634b466f830f08be363a489c6df0f7a09e4037891323f232dc07d920581b2480e04c809f08cd47e629c91b292271ef413c86df0d6a1adc31785a500de05b404980630d721aec8dd80fb01b2027c46a89131aaa0d2c06251bb8a72156a22fc8d515ee117c1e0843ea243120c6a847458e8a06d236fc6df090a44828dcc39b08951b7e3de917502da024c031848508fe120c68c86df1ac634846bb8273235b031438888370e5e1d6c3e091ca9a33068c0d28d688dbf024c03186df018a46b468c82731a9534663de91751a3246b624287bd04f245d4037816d0126018c36f80c50c36083416e91ad0d7246ec13991b918ed46ee35c8c6b2373136c50a51b3835a156a8d6cd6904e634b26aac713104a1edc38888370e5e30cc62091f91ac91ef63de846d114a46f488a91b8914b11b4238910321f91ef66aa87bd0d7609ec35a836702da1ae445291ac996b1ad413d86bb06ce0dec8578cb49aab1ad43de827b0d760d9c1bd8d551ab143a687480c49aab1ef485784852366120c35d827b0d6a0d9c1bd8d551aa146ce0d28199198535563de86bb04f61ad41b3837b1aaa33e2859c271210d35563de847f01a21aec13d86b506ce0dec04986e704e246cc6aa839b216630ca8d9c6b70d76169c318829f045a34ba859c16d012642ca3dec7bd1ace1ef435c86b5236611b42a991b988da1ae435b91bd200e46ec6cb51b38346024c3de91b9237a09f403891fb1a1234ac13a81c12365472e8e5844aa373068c3de809300c611fc2418d8b1a1235ec1cd8275018a1c4c41287b724020fb420a91b8a403169c8dc4c2f906e1f023dec7bd0d721ad46178552a3ff027413b80d89a230c3c46a4c2f890a1ef604987bd185e43f46888d6919fa358c0d2807104fa18c48fd8d6d1a36109413891fca1fb1ae435b847308de43f2688cc2f1a21454607d80d89ae703ec6b94d118346024c03186b90d6a1adc8de827d0c5e01c480386310b4a47ec8a88d11034605b4049806304ea031438888370f8247f4212844b1b2147f603190b4a39f018c062870f106a1bec03e8007212145460d1809300c64544688cd11084a473c67851fb8d6e1aec04e822d236f0a8406c5151802e068c049806304ea4242617c7bd185e120c6b14c2f8f7a05b40318c2e9ae70e1c0dc4c2f834611b406b80d101261adc35d847f090635dc6808275018a1c3c3888835106e1c1c397875b0f82112c00491cb1a4235cc1168c2f0466028a3dec3dd237a1ef467e847102da024c23f8d65073642cc61985a7236d42ce3da8c21906e1f0422547bd8346035c06a80d108e2024c03186b70d761ef461080c504e609d46868cf109b608c4634803102993086207847121651ef623f81a301ae034420784710126018c35b86bb23f60314139827519c6) (ReplayFast.packedGroup 6 0xf74238840f237a440c081845f22ea3084031908f23a10d2e2248c2102061ae435a86bb01a211b423f848508be1b9c3908ca119be362c842817f012e320407f84db17562c1c1a58b128dcf040c242845f090611b406a80d1184209f403186b90d761b9c64e809504e642140bf80c518f203fc088871318a220940a9871f028a2d1c1658d008e43040c242845f08fe11b40688449184209f435c86b50d761c843788c9f1b1e0254139908502fe31f407f84db17562c1c589c34922691c8658991750206121422f846d01aa0344610827d00c61ae435d8c2d210a05fc01880ff022208242d28c3302161ee413988151a5a31ac624872109b6475a616cb1322ea040c242845f08da3084649827304292c4e081848508be11fc23680d1184209f435c86bb185a34143788c9f1b1e09d404a8b12985b040c242845f08da034413e86b90d6e1aec616908502fe00c41188c8b04e6329613a8cf099170e6c04b840f1842018c08580c50e26209431887b719160faa616c103090a117c2368c21192209d408585a71949112608184490f67423c64c44498206244c6108449020630b43d98c87a332423c64e4c6f8132119a3d9c6b70d72308422491bd200e30b431887b304e602540818063236a117c87e80c50e1e20d43e38c6f1b2210948fe4c6f98423f9a616cc2108921ecc13980950206018c238840f2206117c85a4c21820603a4489d08f19411126081848508be120c23f846d01aa03443d98273012a018c35c86bb018a1c4c412871f08922d1c4898ca119be42140bf8c8101fe044426d91d718b12d1e08180630d721aec64e908502fe31e401880ff022231440a98145058e4012489c10300c61ae435d8215193e363c842817f18fa03fc08884db23ae314a224c7b3012a09cc081848508be11b403180c50e2220dc371848308fe03442248b471a12244c6c54449812a040c0be80630d721aec64e8d011aee05fc0e0844901fe044400c803d18a12d1e081848508be11fc23680d10d721aec10a8c9f1b1e3414589d08502fe31f407f82cb23911ece08187b322ea423c6494a25a1721bea3d9ca2504fa040c35a86b70f6646f4317807107ba16d48fd914b1a5633c4697809708de09d4212911508be47f23d9ca2504fa040c068847f090a120c3d986e70de2117c13a8912944b037407491e29227025c236810300c6031438988250f6e08546508cdf240242148828c808dcf040c35c86b70d7632743738d208f67040c35c86b70d7632443738cf08de3040c35c86b70d76327c69386e7a20205fa22fc1a70356321c8428ca2842b025c373410b80c6025c3788c328207040c07380e91a82042c08180e5196905b686187b48217040c07480dd01ce05b435c86bb1a82359c61091e28207117c08581030f66085435b846d018205b404986b90d76350437f8d09200227641098a24842b08546a047bd86de2baa3d9c7b30f7923568ca8b468f7b040c22f85132306452c23b8fff1a59144e23691ef216e441a10acd2b05020852081c1030a26042c22f86b50d760a241b587bd04d6235416380931a120ba437f8c811abe337c08281a12391235628987bd04d61ad408186bb114b0a241b582c706ce0db40318cea8f7b040c14485130216085635a86bb06d60b1c1b3836d00c61adc695809d20ee07cc1188d09046606ec13690c68207042c3de809300c6144c22f821522ea470c0628711106e1d6c39791e11ace042c22f816d01261ae435d830f11aa05d40098103042e08cc11b823518b230d467386ff00b60334055481b80c6031438988250ea21c3c41a876b22251ef60d18d66842b08543d9c10b02da1ae435d8c211acd0856289810b0d6e1aec6848d2b1ace09d404e8283046208b40d181bb04660852289c10b08be3502085c8a502150a5e18782cb154108560498063018a1c4c412875102da420c0fd82c72329042e10a845f0d6a1aec085828906d60a5c37f82d922410a5e22f82970a26351c855826d216e3402289c6b50d760a241b582c70126018c24284831a02360c13681a5229203148a28d20852f34e424190b72332351c3d98d148217085422f816d0126018c14b810b22ea1bfc8e1848508fe120c68c8d771ac646b4690410b842a0a5c35c86b50f7a244c10a82970f7a117c04980630d6a1adc0858d6319fa42dc1368d1b0382471c31780cf0196420411982371859042e10a829708be05b404980630d721aac35a86b70d7609bc0628711106e1cbc31985cd0a260c3c58a8b1902ea004c086810b10362c4c2b4867b174f16b48d78806903716d48e38d008a27117c319809300c6085414b826f018a1c4c41287510f7a206c690851300e216d4200841b07f20e8468e481b8d6a1adc14190b70c5e169485147bd82da024c03186b70d76034406b8485090634646808d6304ea03143878713106a20943b5875121020a541199195045a0b1c8438d20852f117c0b6809300c61ae435586b50d6e1aec6998d390346401c24190b71a7a466468a917719ea43dc0e08b151632471c06285f516261c44319867b106e17342d6872f100e05d441e810d0216206a10ac215081e117c0b686b90d561ad435b8297067a0a2431786330bc617842e68b711f862dba14bc45f042a1bfc35c86b512260a5a37fc6b50d6e470214bc215081e117c04980630d6a1adc14b919b018a)))) (q (q (ReplayFast.packedGroup 6 0x53c081872f17bd053e0a782171aca117c7ff8d690a2a040c5fc85f5045e34cc66b86c50d72346c12f82351361145e141862e8a1f145c2878fd2845f03dc035809d0d6e1aec2fa822f01051c4e07981b8845f0084026915d045d144e8788c3c845b027436286b70d7642fc11642178d8a053c35b8217013a0a0c35d822d04620724133871301e6009c01090f70346024c28980d90906442443d90a90d760a0c35b809d045a08cc86e908090f7040c8548bf08e27053c10b86c50d6e027414186bb045a08c40e48267004e08cc87b81a30126040c289855b090a03640788bf102062fa45f0912d00ce0dbc8414217829e040c10b8c050e26349c1878d3d0d8a1ae435a838d197a0dbc7ec882b8d721aec57586b515e246a46c7481b8e2a03123dec6c50d76098c877830f18521ef428a8cc314a230da3dec6b90d762bac52a836f046e30723d9c1030d721aec5f68bf117c2150418787bc842f053c10b872f8d56119a389c4670d9b01347f246ab809a01ac85445f580a23f9210bd0f70346024c0818be918122fb45f8806701de11bc18781c1018a1c4441b875b042e08cc11b823517a22f9404c805708be03cc055445f8d721ad47ec855a861b10dc231414f9b3e053a14bc027042b0084041417fa222028a0a7c14f042a32640bf845e842b34640bfd1150e25053e3308655029e0bec081827d02fe326464f8bdf192601ac07c82150906481210acc9118c20b2c0be85f50be61ae435586b50d761c4c64e8ca309b62b4c54f8ac90d9a0c3410a417f829e05fc3d980710906445413e829701f21cba3d9c6610caa0bec35c8713052e1ecc6b28d631ad231dc26d851514291ece38986bb061e156c40d91dd0f6634146bb8d8f0596136c54f481b8d721aec46a8aa1160e0e1c4b0814318e51ece35d91dd0a2a34346c182cb153e135c6ce846708c601347f042978cc2195417d81030d721aec5f48bdb17f2150414b417f84fa198432a82fb02062fb468d8d2719e231ac03580f9059605fc241872f98de03620bfcc6b0d721c4c6908d2d09b61454564414f82fe01b4081827d0f6603ec0a791bd01b244540a68bdf02061ae435d85411a222fe20a7c7b30206053c0a68bde82e3206c0a5414f890a1ecc0818171029e0534608417182060534602414f8f6605fc0b890df0e5e20dc3a7814f029b01b40a6881b803e41a20a7c483221201b40818be9180207040a782c70406169c3188c148e5f1454241846d0f821cbc8dc8d628e5f11b43e0875b0e5e14548e547b38f6646f488a855a8f6712142ad47519b1603b465e47219ace03b465b46e782062f840768c08811b014c046417f82062fb407c806d04fa05fc06c802b029905fe6938d2b08de33c4033810317da05c486f8485090605fc06280e3184a1b7e02690a882ff349c690839b192634b428a846f21be1b7a0b8c17104e609c467e4171994a346a081d08f02e21c8484786e702fe02c405f81710206018c35a86b70d76324464a8751013a07cc140823104660d9c1b581bb21991d46081817f016202fc0b886b50d7622946494713890a46f20bfd08f02e21c8484787130dce040c6488c9504da05fa389d08f02e21c4c390c6b50d760a141b582d90206325a389cc210e251c7e8b190bd06f60bda389c713211e1aec0b886b504d20d9c0818c9104da44cc64a4713a11e1b9c0818c95193e3244389846f19411c4e0818c9f012e05c403186b50d7603148a48713192620941448751223e0daa373c1710206198432a86b50d7609ec1b3836b06f621ec17b450b890a1bfa1a5c46d08ea46646b1417182061ecc1a581710a16144623f86fe8a171ae40b881030d6a142c85d845e8a170d2c0b890f702ff1adc35c90070206018c23f91ef23d600cc1d190671936325464e90df00821024073807d0df620d438780c508e232820b8c10302e205fc643834b02e205fc84790f702061ae435a8c9f1922154c0818c9d216e324c0e0817d0be617d404b8c9501ce018c35c86ab0d6a1aec22f8ca321f24244062881b0e2620943a89081210e084c34182c916320856288850b1fa505fe84781710206327c1a58103192a1ae435a8553020611d404b826f01ce018c22f80c50e1e20d43e391f3194105c61a5810300c61ae435b86bb01a2035406b846d090a120c610845f0e4242140bf803101fe0444118844902e235dc63c8c51012e054c062870f0e2620d441286fb0e3e448c0a291d31a0105c61a586bb01ae1adc06886b90e4205fc0188231089204448428103090a117c06a8215041216942db81708893466c8e18d1482e311246cc8d2b1b16350404a8170842b1aec06b86b701a21ae41a5872102fe00c4118811101fe4214081848508be3084236806321ee1b9c04a80c50e1e20d437d8913042a341463e882b18a5244e6108d0919023164415c15322450856236834b21ee040c242845f18420852390c103090a117c610848308da325464f8ca1193a09bc10a46f1812a44d2373c46d01ae034403180730de233c463580970596031487591408893103c074846d01ae0344031810b0de231f46298095007a054c415434b82061ecc08189130696480c3738721237a112488a90fc8e43040c64344498d6e1ad413e834b0c5e16942248c210206018c3308655237a01c488a91fb0536117c46a82fb210a324413a91be8dcf) (ReplayFast.packedGroup 6 0x86604a821882eb024c0ba43ed80d20fb2226c09708990fae03483ea87e301a41f843ef80d20fba0ffc06703fd080e033820283fb019c0fe420180ce08020a4c0650291051e0328146828b01940a2444b812e112a227c097089d086e04a821a88a3025c22846cf8d5a1b3a188c6b30621147e358851e8a371ac428d43158d660c52189c6b306251b4635686d08dab1ab436a481380da43c2406c82d10391e1641687848ffb20b43fe47f7907a20823b2c83d0ec91cee41e873a8dcb209437247e5904a1f923a4c8250e911efe41a91c48f4b20d43df47a38f4a1e8a3c9c7a50f251e063d287808e871e943a1472b8f4a1caa3f7c7f70fdd1f6e3fb87da8e831fdc3a0480b902e204a404c81710111ffe40b87fe8ddf2124377439f90920e7a402c84910191fd642488048f371e6c3fa47e98f361fa23e7c79b0f9d1ec63cd87b08fe71fcc405474b8fe61d2a250c81509411f9e40a87e68e8f20543a346e3906e1b8a3d5c8370f551b0e42286c29047210c361482190761b0a40fc8410d85206641f86c28c93208c32447d1904219223d3c81f0c911bbe40c864889431f44250439f8f4e0e7a00cc6ef00311ba637480188dcb1b9400c46e38dc6006252ac06721652946082806521912586037900492271a2482f48d5813a407a452c09d2035221e04e901c90f7016c8044251813a09422cec66d0b39215e0378fc4840f01bc103420f80de083a105c06f041508260378208841b01bc1064231813a08c2114c09d045108ae04e822a905702747e7432d8d760cb236ec6b50db91a8e33586a2899719bc265452b8d7214aa304c6b70c1114b635c852c8a5f1ae429745298d7214a21fcc07107f1022e035808a8157026405545a38cda168a2cfc66d0b3d168633685a089a319bc26844cd8cde1332264c66f0991133e33784ce810f01ac04346a58cd61a92353c66b0d4d0cce35d8332865f1aec197432b8d760caa3e2c09b1f7505ee04d817a82f3026c0bc45318d7214c21fdc07107f50ff603883fc829f11140a747c1820644da3dec68920611ede1d48fee8f67014c7f0479980de3eca3cbc10318211da60818c0c8ec3040c604475b820630123aac10318011d460818bfc8e5f040c5f8472d82062fb2390c10317d11c7e0818be08e2b040c5ed471182062f5a37fc10317a11bae0818bde8dcf040c5fc46df8206305232ac577006d14fe40b87688a770ce412f417180da05c2149c36f0525144e3e3848a8a17142c89a81490a7e1c8c1a583508a1714f429d919306a10ffe03883fe889343b43ca434b8fe61e62117d1810ea9053e04186610caa053c842871e829f08bc041814f069642bc07c907b0a250d2e041907b0dbd0c363cd87c4845f053c0624215906a1cb20a7c6bb010609ec35a837b06cd052e00c86eb0ea9020e8478082818b040c5fa408980ca019c6344083829e031464f822f193a01a423a82150112325464c8c9702062f7c07b9175192609cc86f806f0bea020c647801f0072013411a814b1836318407081a702fd022664c8c8d192a0dbc362838d050e040c5ef8089192a45d464986c5191e097c11a89a8842b03140a7810317be01bc07c834a818b08540a780c502062fe407b806f0695052e03782dd0295085610a80c5029e0c34010917508ce03cc04c86c5061a071c12f80aa861b0a1c03790d30411085606280fb029e01bc08182150696301210ac14f018a03ec0378215061a0d2e84b8466861b08bc3cb81031802119c1cd822f020630046048631182a1034034830f04e603ec13c917521be1ae435a86b70d760c34152913f04662f940df91650eba20943db83ed0b4a18bc242854113b10c36081838717e908560a780c522ea040c5f686e7020645d45f680fb21b503161868d65029e45d486f8215069632dc0cc8d3301d645d4224822f1ac601a40628711106e1f041cd86ff090a35a428a844a861b1b1410a838d029e45d41868d3d197a349c1b7830f0a1620aa387c0cd0aa51b9e026805308d10c360a782150d8a0e34373917500de1bfc06684850f7a013418686328dcf45d428587b2861b0c3404342158ab6053c13c86b50d6e1214117862f0c62169410a8d650696359c3908d630e5e35b210ac14f0c6208bc8ba90df034608546938d8b0ea235dc6c8827300d211c420690b4842b068c0a782790d6a1adc2ad84850c5e1694318822f22ea437c37380f90f2e085415282330e2a09cc18788570e1e1d846608cbb198e038c1cd840d183a0fb489f87b5194e20dc0df875b22c91d861398233045e1e5c07c82790d6a1adc31785a500de03b406f88d523be21ec026839b037e021c8b284010ec246141f6470f84e608cc3cb81a3018a1c4441b875b22ca001c0df817f0e1e21ee67382591869215e24286bb10ae479a387c2730f2e068c062870f106a1f1c7f347158f2e45d4656887b1a5508560a7822f0f2e45d486f86b70d6a09e42ad84850c6218bc2d281a30dce01bc1b688a5061e1c5410a888711aa33040718c1c91ab03b406f8c34910f03e484b479788ea451a38ac6bb110d085613980f9034601bc0628715102a1e5c8d282c7042a4012452c22f22ea32b4695910710f734bc69080ed0e5f1034034839b239a0fb2373c10317da1b9c6048c01182a09cc237806907361034886445fa29a086a117c4832331085e04e8fd0829f)) (q (ReplayFast.packedGroup 6 0x17b435247d18fa246b63ed84bca35315942fc51a59d0639dc0c18e2ea33f04b48cec2c123371e044198698a333026400e809d005a07bc132519789fe13228cac58f23271ffc3be4e4f8672393a8c7c2a9024e0b028c1c2a90581460674081831c4d45de1a48840832b065436151759fe243ea8b7c66d0d9145a6414904f21f545962b2858ea2c7027c04d85510a59457624a84bea28b027c04d9144a06f1a1481b514d892613ac25f514b897e452616091478f021f728a2c4a30a5d45062d886689a370ce404c801d013a00b47fd8d1b04c944ce40f87ff0b1934ae23a8d2a9e030994742c01d005a07ba727c099013a45ba723c6b30fed1bde37b91331d0a061c72746f79c8e3c02168c2d10dee20ca89fc2ab207144de01d807b22d208e27e2cfc51031417682e84bc9cf31a5441487fb0fee18f42c74e479cf2062472351338302060c718512f84fe073c104512d883e16244fe5127a13e0512891c2792235448631b864309bd091682787f7048a0b1288fc1d503ae19a288ec09504d61c5a88dc1c7041132ee1d08cbaa22b04148535113812e11dc3df511184ea06ac8874f4181ce03a47a0510d864e05e2883c67b0da144167c3841b1f25440e756841b1d51440624183fc84ef09dc12581c90451211e4238826a1ff3f2c34b50fd8aca164a688cd1107d543e671d815b1c4143de17f86a6a1e703cc71c4a2588e2103c51283eea1e3145422550ef8b8e083a875c09d05020362874c11d20c9438e37186fca14f019485350df80be00da86dc6910cd1436614e833921a7029c131508788f6421a867c32705020d8a866c327110d432681187a0a18f0d4c159832aa17f0d247dc8fc10ef542f62b1858ea16f1fd43fc41398d16179c35241338272007c09950b387921342855c6630b3542a62518786a1470a041b4509789461322848c5012081421e1d483f8a0f7163483bc7fd102141be16186450b2541a635186570b39417e1548781057d41763ed8822a083128c2654d558c163552818c53d0a41407e25184cea03b1adc364501b8bd2166a808c4a307a6133a802c81f101617f23b1c8050ec5400e1e985a08f1b1e34811914ea003191c1604fff84420cc27f7c4e50aad3fa6274905c832b1d0c0ca4fe188b614a27edc74110453f5e1e7859a9fa315c401b4fcf8ce61a644138fbf0d9d3f163eb84be9f8719cc34c4fbb85020d9a7d9c7ab0f91367e41486989b3336641604d9d8ae215bc01b4d998c761a626cbc4a30a51364614c91b69b1f0cdc3644d8b8a6a147a6a3c5331a8d361e31080d89b0741fc1b94d7b825e06526bbc31b0d9135d62748d629adf44c439c4d6d8ada16726b4c22106550c5615583149acf140c8164d65839208aa6aac097012a35526b1c8b30d31357e0d6838c9aab15942fe4d47892a147a6a2c0670f76442c84c910f001e07f26a0c09901e6036269ec01f03d134e61d0842707ed34ce18783509a5f44bc8f44d2d80b607ba695c39b082a349e1f68a25944a01f2690c06509b621147fb81489a3b09bc1b7834c9a3719b40f74d198082039c20f807c9a2b09bc1b7871706960d32688ca2500f5343608b916c9a13045c0bc45258a4a1f12682c0f91a03014c7ed4cfd8cd2073401b856f03e133d6088817899e305e4846811f0a5133ae0288439010d19562bc865499cf00cc089811519c70ffc66fc5bd0b8619a21d6c3ad075619a222fc09504e60c3c22f4cd7a232086a668d09d03f9332e1c286c8998f0b1c8b64cc381f606e2660c1bd234232f684e81fa997710a41fc4cb788e61efa65ac0f520f932b6018813099530e043644ca78846329603d8ca38e0a1f3c2464ca18ada166a64ec27d0549326e03680d89933158c2c94c9781f60dfc0dc4c9584b61b22648c39507d5323e30a80d8991b0e941ed4c8b85123fa2643c48107f932062b6860898fb0e8463cc48107ed31de155831098e70afc827879f06e131be2da83fe98d709743644c6987420fda62cc7bf0e321bec8c28c5898c332c42474c5980fa314e00483ea98a319ac3644c4989b60522620c2bb026130f61448362986f0e841ff4c35804e07a2616c5a507fd30a636d8552984b07340f84c21a27601f260ec6ef0eed306e0288fe2982b169c608c39507d930361be82fe9813120c06c4c05a2861f2a600c3a108520f6a5fec05701e609740554bf98db62fd6144836897e30a2406c4bed86160db41b14be987420f6a5f2c70901450e9e36187a306e50e961d383a50cd12f860d287be94a301e484f8a50843309ac11a81bf21e608625efc04f1fc52f6e0ab8a5085f300cc8c342f185e2196c17c450b8356142a0bfc09102fd2f5e03390908df3019c874449f8d5a1be224ec49d093d042e23a810a8dc301a43704bd1833643625a3c09522c92c4e07491d8960f11cc2464af184de465a424c2751ae9211623b910490871ab488e48418d5a3f0a41fc05b200520f635d90109077066c8ea48378336467a41ac471188108e60488238905b09c488d48258d66449a410c6b31fad15060818540903b016c0f448178d5a41ba40ac6ad20811aa633586a880fb018c03e407980c601e203fc06300fd01ee031807a8103018c04045ff8d5e17fa2fdc6af0bf517f635785fc8bf31abc2fc45f78d5e17da290c6b10a411476358851c8a331ac428c41fb80ce07ea051c0910145) (q (ReplayFast.packedGroup 6 0x240a083c2030836041c038925f1d81151e165883687cb08fc0514203820e004c038925f1d7107de2b5859a820f103c2048107002601b47668ef882ff151c3cd8724802736cc012801b20e6004a09ec7d50981004e3958203020e01b400984db1cd9004e395806b0e22041c1018479224210044378db309ca01bc0368853082a3b3c3508e6d1d32315c0d4817f1c721184764839b07ca3a8c04b826d01ce10540308f29221e01d4885813d07e2004c0fb913487cb034c0648ca9192a0a920bfc17f0c623a8a0bfc0dd007601bc74c80610036009c13683e502fe3a44119859903d9214e0358dba8e57080c2079121081a01ac6d9810700da369426d847900d6370442d86a100da36940d480610e5636a4076848b0f8e444c3df8db9012211846d0472b89ca06b4435890702d21cac419869a8407041c03882031d8201c40358db7084a3b1c74b806d1cd606a423980e900c23afc4294ea1837a07ea74bc06f00e23a5c13686311d413afe0388091012e38d42308ebe8407080c6d9519b8f020b128aecdb11d56103c75651219b6644841018eaca24344840358db3081e080c6d851219b6601c41018eaaa22f19dc34c50e3a0a61a5a794c0e704da1efc85386fb000a01e26d9d25f00e236cc7948ec308463b02794c413081e3b2a6d9c07100d636cc6db4ecd89b62272762c40f1f253ad62118f889b7f07045eb45958c1e077c16291930b2936b613891169b57211c3bc43e584da06f411f817f01460f94385914303f92f5634386a292131ae42a94877a252460a437c029003619bc33683da90a71efc2894817804a006c3378134829f053c3ad44dd8a664572083d25f020d126e8cd914e89333cb42078f288407131c91b41c58c760b02084c829209e460a083c10700e201ac6db8ec1084a108c20d80e92492100403580711b6e01b47358ec51d86155474381571d8e3aac350806f1d2e21d4283885300c20f4c435886f0cee1a5441488270ff61f7c89084df0b22126424d803f037a438c8d04107820e103c20a8ecf020e104c20a840f00da3b347568ecb0d42155474480e5245a315c0378e991d5a01b4736806110d6214c43a83e709b213741f18695104e042410182751d6a205c43b410780d636fc035806f1b5a01b46d28db100c249fc6d4819b250236f46dd924924a611c4206840301da1a8408383e709b213740e2885b0406024404b8da108c236e242dc06b00de36b413686311b5d080e0cd881b0e2e1d1c84c8202838b01ac6de8db10d422f540378dad037a07140848dab0ff2209c2cc85910d2a245a101c19b04060b1c0a183070b570db40da4109838a070c377410780d62f540378dad00da3694030885b120e242413a82cb221e44d48858015020e04241f885ab0b524a0a484c06b12114a0e34a86ef104d4a060ac84d710d549fe2aa8db39b7a102c6dd49099b66210436d8908a4fb1ee48858ff5221e00340a3527b880e381a93cc5650c16163a371c56b0b3904f6136806122f61c5c90f86e3213216ac2d48107021207ec377813d104e1a5443a52778ac6163293ac27522cd34b62cc8d2c9f4f10247d348778db621da939d04f058949c60cd8e20a4df10247c2526d8a4e119a935c6470c76137a934c71b0289499e33986cea4cb096c152526386824152930c39b089544560d09114a4bf009400d8130a4bb20a492dd04f057d45568aa869aa4b3077c3078594a4af491c6fc52558de6453a929c07100d637042068db69a4f005c0038d269fa70aa43068fd2a4a31a1c352524f808201ec1de87ab0df949362499046a4970ce414f8390a49301c4924840f08363ae2924c07100d636dc2018db4827b04fc09e90b0a48f103c20d8f82a48b1a2c17e86a49f1b103c7c65243825a13120fcd1a10df607e43df4c73855231ca920d193057d48fe8d182909e430cf417d4ee19dc237b40ab8f20a47b37f40ac8dc6a47705446e35239a472055c0ae8e68a4733a0c0a98ed69b97372c0a88dbaa46f009400d8134a46b1a2c3525233868a20541b892318f462142917d04f058148b60ab815d1cd948ae093914ea3b7049c8ed5229a28e453a441c85d113a050c44152278ad6172a912c02703dd488e21c808aa4431c043dc840f07d6002403d4d1d833a347290fc26d17ad1b8637081fca43b198c33381d8a43708c411592198566485e19b832ca42b0e5420283eaa3f7121c610cc210f95422e02691fa899b014c845402f804600a401780351f6e13328fac28523e9484e06680cb0db618ba908c1d1040d483e28a8174a41b01940d48716a41703cc0555209876219a2903c021026148161388202a403046c8b651fd834e05228fdc0f1010d47de6c1869aa3e706dc2ad51f1903e202c2fb51e59a5e119a8f1c8050eed47868c382faa18f0cd486351df888a17da8eec127025e261a8edc12f10cd47660378209005a03628ebc8290ff616323f5c7eb0325475635d83350d91474e33a8694a3a3013c83a506f8a061e1a2c9c3b920de130432186470b26464c160506f8fb21f743ff878120dd472e1dc914b8aca163231cc6390c76452a8e4c6730d29471e22d84688bbf15ac2ef507ba0f617da8e2c7f9100a17da8e1c5690bed47061a28372a37f00ec0bf4cd199a201f28dec537237704a48a645df8bbe166a7e9c6830ad23f4a8dcc23f1cb146de34486a4a36b) (ReplayFast.packedGroup 6 0x4c1a379c3450de54d2e3de84e525814d268288694a68f076c15f53458ad6176c2ce5343895605dc29552f98d760d5c97c53418b9e1a5a99fc77f0f021f6c361863f09854cf61af933b8d1e1b72955d001098548960978fc4920711fc3174331a5561b72014c029120648942ad8d8f0ca60cc499381b8a673182c3fb5225866e1aec14f825f04c611fc63591e90ca600cc0bd83309207240c3368d8e9207027c0148453244a240a99bc6af0aca182c92ecff30b1d434e154925c92070cdc2ad8d8f0ca60cac481828921a5489622983370d76027c7fc829f21b2194c12f8263065602a41aa922501b147c635785650c1647c2869cd9121a6036299ac47f23d14cce8a782c105522a8a998c5d314554bf697e86988bfb19142fe532f8cde363e35d8d8ea65b14f428c532b8cfa14f424f52b5813e00dc09892b4a653094c235532782f6033401991e8a63b06c498e532586723142991c8110ffa452a990c11102614c6e1e4931b0222133a98fc6b90cde363a478c01311e14c761a292e691df004c477531b879204c4267531982460b028b9d1730d314c5e1848cd2a62b19fc1a286d0a62700cc0118134849b0ec48f44029849a00a4988513f8d6644fa819d03318ed4c4623f8283046200d48f452e1a5c22132987c4e909e62d92986c2a9183a460a2efc3cb0bbd4c2e17a9309822e05ea983c699260b20a482787d52581451e8a384bea607497434d46f38de6460a980c6ad25b107163fb88191052408c0e286969fb73f6c0cb41f78bba07da97fd023058900a623f8028a5fb49cc414421d8372156a014c24d013e47a40148d9104394bd61b892c98f3a3efc368421da5fa09348f483b1075e087433692c925ea196c36c9216a5eb1aec97a421d843e09348f4802303de087297ac66906461b7210ec24d23d200a419b8267013e087497a52fd849a47a4019817aa5e3124c9785105a20a37f297dc02303dd4be636e864b0d914bde2d98516a5eb029c06c52ed89263fa20e9c31503a643ea423c8470d314b161f385aca587179c2ce50158ad217fa7e4c3b9202909562f68632849b4b0c976852b1f92194435c86c9049a0954229845725893f2632c84571f914bce2828556a5e304bc7f44ec387ce3b0a962d2c908d64b1414183db004208c27e4c6dd05023f24118824d04aa00842ab846b0c6610cc1ed92ef8bce141a976c52b0ca21ae46c74fe98cee3fa2975c3cd08d54ba63c082c0a0a713a4829410982123ee2829c2a9025e414c7dc52e79b063ee2972c3d703ce1682971c5e9079610fa970c64d0ef14b6e32282c0a5874b0c96d52dda0460b02961d2dd066e087c0bb8457013e156c0dc80c9014e4b0a96ec3270d720cdc364864b0dba19ac22992dca5bf203440852dd853e155c9628506a5b705e401892b8a5b31fdc4148778a00b1abc80251c98d5a1fdc41491c8a5af409416252d5825e4b4e262914705894b4600988e4a59f073c13f8230a59b032c118803102f14b2e34386dca59318cc14192c78bb618ba962c6330bc6145a961c03708d6017c1508266a57f1abc30592bea583400425f52bf8aca40120cac12f03294af635686731ac54aee459869aa5730a0c11851fb81d247ea85fc67f217d117e0d1845ea51f03a49474ef98b9e3be2910c0e924414ade07b808aa223019c8884a2581d22892690c1a91a4134ce1398d3299cf120c673410b81d2042a94dc66525350f9602183e490a71054429520f834a483a8e5c60b23954a1e13d9150a063125c8184b4784e62d1a583c0ed160d2bc60758af0908b01a4422525388de4a1a8f7c0f524a543f630590fca1df045c8c34c9f850e43ba649c345102908e606e82388407024c04b8c9f012a47bc64940d580d601c43aa86b901aa1ad410185530f2d0946140825091ab180c46a482b84fe20aa95ac3a3099d4ace049809506294ac624292af85060362956c4811a714aae32d832aa553077c12346f58dea3ef2953c4ff0aad4a960e38206a5470acc17952a18a021a9a94fc27904194a76018801f03dd4a6e1968333066e2352932c27901ea4992693c287041907fe69381fea53319942e5529781ce1b8294ac66705ed1b8669386e0a40b070490252938d0219dc33e8bcca523103c61a483d9ffa092c41e4b57825e2d5a947c423090d4a360de827503f507b60e481eca517128c29550578a6a415a944c669074a15d401b5287872e112a942c36b06d20cd47fe52818b6a0fea452c1cf1149488e07b9222a4ff012c20c8589077949ee110825ea4bf09e41045253849e475e02c80aaa39b105c0718471072a475c8e69214a4931f2c24351d7882e011407184eb07763ecc24350b1812604140d090b0a2433fe40dc507381f2488a833c08b20ea03347cec02307ed3be633a856323ae1a5a3a4c70b0e92078a766c4010a0d3b26299849509793afe1bd86329d730f4c2834ea3837a487a74cd0190a0d3a5e293817a84a30c641284e9183d21682736d1610ebe4472735c2c7219d36e625686689b67196433382fa98af06a426d81468027004c093885c986b30d420d841f1f5930d67cc84251f39241e12b801b1869240e06481b890df009418d817890b7166c395c663099d041e1e981f68027041c009925f0e55214e206927a8e5701ac9248dba840714e406a806d00d600a401286b90e2a47ac83384db0a82))))) (q (q (q (ReplayFast.packedGroup 6 0x1cfe64e8029263e128c29585fd02d61114547860d0ab606b44d0812703221cf439f9023101633f2411c565127917f6014931f10461b042228a8d20f6128c295816b14c2156c0d6896f167a049c7de88290e76413c2fe818f04760b12546c8230d821114546907b8aae1594272855b037203ec31985cd26e21a6a546c029263e208c2ab86c1094614ac33786bb088a13942ad86c9035a06e418f80fb0c66173434d88291066203c3d185f70bf60dd42b086450ad219a498185b3046a2a327dad37321f924f62ad81b901f603cc319846b0b9a0ecc83d4823a63e00a4251852b263624f45a48c9d0d5e128c295816b10461d042ad81ad0322049c4b74b498c162d2249ec44526ca47c435787f70f3e208c3a088190c9a408c251852b02d6156c2ab81ad09ca064c0c883751f6a049c11f893ca6cb128c295816b0c1618345379365152219cc2ad8557035a139434c893d1052049c39d8190a6cb186454685690cea29f4542531b87924c6c267936380aa11aa9afc0cd043946568ca82c4a63f4c7c014535789464cfe02f805b099d4be633586bb05661a2c33450958bee425493352df85660cca639c34518e543fe30590ff22954b6e24b8b8aa397183c3fb51ada35a452a8d9c3b9239646b68d688009753124c5d449a983be26a27f9cff32295451e09684bea00b19ac6c74fe990963f4e33d86ce9b3f0aa48d78d9e9d4704b498343178bda3f7a014c029062e2b8267ed2db0bed2b8623f8ae0993b11148f84c4583be4cda5cdc4e508812d263068a6095c347a46978ae10ab5240e963890295c3008c9054ac3a2921312526c7f30f75245e7518e28862f027c01484572686245c97c8317149a33f44f3933d1386027c9688a930bce4b2c7e88633067a076c1458c729527141c2ab4a7d87ce174c2768a92949b245c18b8029141e4cf430c86bb088a1abc52692cb18a20c6c295849115860aa453e860d188a2e5c2b48ae094fb1abc53d8a7d0c161594570c6831fa52b0e2228a41188a2b02526c445149a2b845614b2d8cb21b72570c60d188a2e5c5cd85690bee20443268fef1f712b0e53d8a8114fa182c2b29371268129365628a4115822b0c2e7860d0aca077c33a8fcc862f245c9a18029013e0c5c67e8a4d267a2cb4097853726ca2b945be8bb509ce451a549ca930d311fd63fa8826949b4cf430c8445165a2934306812f0a6e1abc3618819103e1e043eb880b230617dc3218569097e2b342748ae0965b04bc29b86bb0cda1b242f392cb17aa0c6c272852b0cc616742cd81db07664b4a526c12f0a6e29348c1877f0f021f6c4198b2d09263fa425f84e714e52cb6544936914d529360978537149a28fc2799306952720bc31fc8090b590c5e48b8029088a4be418b812f0a6e4cf435d8b490c7e1a4c9658c51063614ac2488a9326ae183c0ef82c5267e0ee49798b2c95274b2c19e812f0a6e18645498c9d03be40148c18c73267e0a2c1dc825514014016162933f07724bcc55c4c9d825e14dc5259183267e0ee49798a7095271af43078a931496158c341930c8c7f04bc29b8619193a183c0ef936517922b948c1877d0efe1e0499f87ff0fb61b0c1d983b9217a18fc5be85cd097e13949b74c9da6c62a525a4c12f267a4d945a58adb178a460c965904f067a1e7c8d98372862f14dc99e86190d7632749658c51062e0c6c2958491200a2d227e9d2df0bed2d2635791f114c22d247e98aaea00b4cf430c812f0a6e47c480286af26be2a3452387770ad23fc615486830ddd327629b91f10d5e04bc29b9365151e3fc456e45fda09e203c2fe82c0922f4d0c2298029013e245c3368cfd23aa3272962c56925893f462d1859d07ae3f42826c33d2099245e48b8029088a26b45058a0f188b183462251c58b9a18ca622c1df0aca47146225373a3260b129b8c829101e17da963c27d0c6546368c68632993b155c2ad92c7193933f635d8cfc922f156c2ab89170cda475422992c7013e1aec014934319fa327628385e7193a18ca963c0cb01f64b1c31951478926451c8c14cfd879617a4235859b0e9a1994971807119f94dbe235874d088533f633683cb0bd211ac2cd85a30cc6195c02b8cfca6b3077c869d0d31f7131162b2860b21fa163c1d985cd08d618cc050828b0bee1d8c12449178052245c62253578d762a549ab8a64a697077c9a54c45825e14dc51689b703be183c0f582c50f021b0c0998c44a69704bc29b82c525a61dfc1d9874108d602840cb4d5fa29246ea48bc0290a6e11149b291f1122e1abc0978537088a357c3068819103e408c3eb880b23062b748e1934b15b1357e5488a4726b246cc3794917888a245c29b91f0922f1abc097853708a61aec04f936f26b21834361874313da0cd49a8835318a205ac48b81910536357a9b7c2b3088a26cc802c6af0a6e183436187431032408c09782c5058219148028211047608d46bd8fd502d60cf41994ff1a30618347f8536d85060caa9b5c66b23a94da62798fb8a6cf17548e55365825e14dc9b1cfef260d4d86282902ca6bf460c52352f9866a4be29a0c67526814d760ef935b85520afa904c3af2411466e8cd86c2a6b31aec5308a8f26af0cd4628535583be0b12748c03500463a4282fd05f0d854d4e1458632a6a30cd4159835306593a461d883a31d214d3e0979306a69b19b47fc53078c72) (ReplayFast.packedGroup 6 0x4db6141936d065e04740bd4d839b061a5aa15c2ab2853049c8ce542799ea133a6c3c61f1b0d509630f80d8a8471ad4364542184fa45421adc35b01b1507e0db838ca83b15442ad50c9a1924fbaa0dceaf1bfa054c77754198132027c23454178136027c29754158ade0f1c2cd541397722e042738ba2a8234ff42974dc582ba05446e2540fa15e020a949c5c50cd125161a08944a4cf1a442e5523b8ae207942ce52398c22187411851e3a526499a170c2e10cd12c9659284e909e62c9a37fd2391bb648ec6d845f9a3c617e2223c72f088e1bfaa04c2ab281150361f38bb89d933b2452f540b8d661abc59051b98d621acc58c4f77878e12942674f6d846a31da7b5c09b013a3ff279dcf6b23723cea730cf6d1eee08dc73053fd813e4ff2a04c3410625501e06380cf0549501606480d30549500606b9400a807014c83a53e58ada16749f2805f0b35500606682a4888f07cc22382370e594e8e33281cb27454ffe10981d29a7b00c469e53fd874600da6e6cdcd1d1636f40ab8e6ea7f704040a34edb853e099a6e6cde11b9a057476d4de182a2054c6f053f9857645b29fbc281046147ae8f58082a7eb461c17b53f3850a08229f8c2890c5d445626d9114a7df0d041b952db88ae118a24cc4991bb52ea696d8ba917250b4633982d11f8546ae34893e10cd1274e1a08a9a937f274c8d589bea7db0bdc9f5c11b0cd14fa620684251bf14f9e304861704514f962b6860922fa16729f0c2b527c14b8603780d325c14f8e06580cd0c5d4f8615b803693a70d141a489d2a7bf004c44853a1850e0822830d06101053ca633993a092e3019c794496b92d625c2823c4970a7a411a9eec539176d4f6e1a08345153d4f661a08310a7af0cfc4b253d580ba04d29e9c113022a19a29e8d1690ef11d9e3b39314a77f070422f52e180da0d9c1784d778d2e1de46bb52678cea2eca5dbd2e124cd0d561aa80d892e325c459c496b976e13a45db84f712d52e2e5c584e909ee264225ac67321fe12d4980519583be46524c5c98b09d213dc4ca4bb7966613c44b44b8b930a13c45c149979716265c27a84eb16cd2cfe9df846692e32cfc275897096ff2dfc2768bb6a79f13cc27c8982a79b4f3453584f912714f3627684f1126929de53b84e9261f13dc49c4a7794ee13c449b498b971213c44c54b59a61e2d642768b88964b2c942768b3289870af42614b8b971626342778b5a932f25fc273899695032a0454484eb12812b860ef8ae0a797456c21e53c981960da22fbc5650bed138629e84e0a78f1ab43578ba0967712542498b3a89c3125c27053c585fe1a929e1c1df13594f063459360a73b4e7441c53bf88fa34ba2f2c6890a0a179435153bd8a0a157a96dc49525b54db61b0936c91df23bc2c753b58792118a3fec60b0d5e077c40c90230ffa4ed2790c13b1e414de61d99378a7770f0c267451b8c8e146a9dcc0ed2169211e3398846983b182c95e480d83be0aa460e467f855219fc40653b78c1e182c54a5323a64646a2736c26b1cd9367e33c8d9ea76b43f425c82c4a767183c3058a7ea7631a242f086a4a75f4e743bb4c1d8d0a30749ad53ad83be26ea81ec5030d451d9e81e935a848f077c3b382469fe71abc7f95241a09e4c648d7516583be49048b250c9a1920b029d5d04f0e4d482623f920923d130260388c08a753174485e5149825a45229d3c05502694e961439210a747166c02f81e8a7031aec9c053a18d323f04368539f888a0ecc231539da06a146a9cdc2d90655428e7fe90a306594e6601880350959357e0968d5e979f1ab43578bce9d4713dc7514d758cee35d29cbc5390db94e56096897ea1b719b42b590daa72728342e989f697231ac43578b90a723004c431538fa70a0caa9c6c6730cf219d4571538ba30e0bc29c4c32d065e02749c2538781360274197538585720aec01b53838cf219dc5554bbf8d621abc5df53818656235646a8668a6ff0d5c36e5001a002146a9bec4e509a14c66248864726314dee33b84ed1ac547861a982b323c14de624884c8a6ef14f493353758b964cb624183f6a6334c6426741cd839a07a297fc49726591d9e97f8766a6370acc1af832ca4b31e7c1ba4fcd8e9a10fa5e4c23f058924f649e86350c824672570c77914c33f34414864524b523be31d9240805300a4570802923da00a496e88ee933f049c97e48ef805219bc6c784a30a564d0c2fe86bb013e4d7c98d86c90ab6155c477831f09ca06e406580f301f611ac31983b307a60f542e693750c5e4cf4530867117921a5441487fb209e267c92c893f9496463c49f499f95b6463c4cf53758b664a229b8c73d0e86408c361864105812f265e28a9516fa2f2457281df0c1e17449ad936fa32642f29b4c5ef0c654ad630793688bfb00a42fe91ed8a02155a28cc4970a312b868f6847f23d200d40198023075e4ad2379c12703621bca2fec0290bfa2b829b4c1df20bd4d9634885750cd14c7e0ef89b8a6073ff4196828104554b7633791d4a0f717544f24fcb83be26c2570c66f15c135de33a867717652b866c78ae099fb199419545fd805219bc8ea85fc993b3f2c34a4a8d8246460a49ecd63103218ec96e45fd8052128c2fe83d3099e4c7c49e4a618d7635dc36e493d8ab6220423548238ad6176c2cd473f814211aa2fec5fd0e7e28bc36084451045)) (q (ReplayFast.packedGroup 6 0x23246ec0f90115233e30a92030c26154c31988cf1fd603d422d846683e30f6c01a81f0919f004c35b8c510c2623cc31988e90d6e233c2809232919f18444768633119e158c47589071ad9233e472861311e618cc14588e900da01ac4319237119e48d437f88c5070a2372467c6b711d218cc30988f311ce124c33e86ad0cd632a4367884b235e50141558337119d48ce145866b0d463f7c3458ca9118a237691988dc91d323a4352853901921adc33586330ab632a40dc48e98a72184c32c8fe1002623cc473853d11d153be24984e9097d53b604f809d01360ccc333852ea97704bca5d54eb89fe157a936c4f7260d46061e99418992749b464950c9884a107c75d4f6b866a3daa77dc2ab219130d62e68415186939ce8c08e729c97392c77d81871d0153a60d881271d010346068862ea533196c94c54e79c4e162471954e586be4b7aa71c09f013a1822a70c4c707b5211688583ec865f027404d8335065d05b6422816d241d537e1e585e929bb11ac2d194dba14a18ca395c3d30e554ba68a590ff100618ec97454d9806612a4a6bc1790a5d327664e914aa6cf17549b35389806e05dc9c452c988a6153c2944c81813a027c64041e58ae207948014d3586824b249f74125855e04941604c018cda19bc69a8c011a6d5356097894a9afb103c6be54d38ff6496c3228590a9a303a40738d3ea99f468c14a41c3837a070c15f54cd88e21222894c67922524d6aa65c645057d52d630794b4a137426c2c64f81824e3e02a64c41d084635c2a63c0a704cd53160d393faa98703a46885395839251ca5adc66b0cde4e545ad4ff38c163fca6c1c6791b052fa6336866f17d153068b68031041d52fe27b89929f0319bc09789829de73da477982cb1f0152f61948525270152ee29b9038875f0ebc29191e8a9730bdc9f69186a96f33d429754b583be23baa59cdeb08263d3aa58c3d3099150862429420a95b018ca5654af855a0b02a56c06500d23722a55c06301ce09ac40d428d851a4682570c6730c1e2b82a54c66f294f1ae436454a5a3d60e8c04154a18ce643fa9b3d36709e63272815d013092640aa188c34905620c42726c221065e0cac332811d1d2e18223a4d4a10e923932a51c111022a14aaa50c1891c9952767bd85a71eb5526e13a8200a8b7037403e545186b61b72936d231238148f629b87f69dff14043514eef8046021a726ce4d030239123a4c1871dfd073602881cc8087010c11f874901c139fe01f807a841b48f40b181571ddd051e106820905be0742082c105028d39ee88f82289cef3b3c2078ec69ceb073c2db82089b8b447c443428da3460a326d7d08f0dd5369e26b84fa8e8b00ec03d40dfa93606b4337855f09fe14042638daf03121c440d6855f0ab64ab40c180a123aa1b247fc8e7501be39dc6d340df8312060c06f836d12fe2bf45398dc5229e0e043bb9131062a208411b87449ceb06b42af855b255a39d26d7d49b031206b42af84c70e2214042ad92ad0cde36bc8ea86c91ceb39d40508e77a4da423273ac1890306037c0508091035a0db473d8e7f1cee01a4238838106ee39d437b826f033a206c8c89451069d369e73d8e7f081e369a733c2b106253716a4e90ef1ced36be0d6855f09ca156c29c8fce8e8b39d487781791b5e399c07f87449b5f516c6e28daea93f1dcc578549d835a1bfaa4dc1ad00a6157c27f90749c8702540498e428e8b066c3a254998336525c3a2c7450289525e0a88e2ea92b025413582352105524e1358294a92315ac2ee859ca91f073c13f8206a91b013c09a548b88f60ea41ff54899a8a0fb4a43c011290b005c5eb54838816121aa40c06500ce0b4aa3fc45b0a5d51f62a8852a94c304b491748ef94c218dc4774a6194c21a5aa3dc12f28f314dc983523f81ce48fc03e525d88de12220f8c05f03e139e673c86370c6a4972540ca77150151de35b8c50909f202442754758a6a1fdaa1dc5650ffe202ca1d858ea34f0ce48d3547380be4ff2a38c5050d4550d627494351f854a5e1369296a8df05e40128d40a097018c8254cbb8b7632eaa36c0ef052212243e78774a8d706a426a93faa8d311e490a546788e2135c90a546581ee157aa31c47507360faaa30c1171d2d517e1bc86c8989306a4624545d89720eeaa2dc15d02ae399aa2cd04f231d4e5e19e9396a8af039c03e54558cee126aa19c33d2865514e3d683bca8a30b1c182544f825e460aa26c2ab0625512e24984dea89301c40378f5f09b63d9aa23c15302a2378aa22c06f00da199432b82f6a8871acc15586eea883413c35982ab26321bbaa1fc4db107550f630587fb101e42f4a1dd1a903b6084412f5439853e18caa1bc07100d64b8aa1ac8290faa404aa19c07100de01b434892670cca0bea6b4c3371ad11cae39585a0a8172fe48ea836aa6230a0c88f921aa4fb171c9d0414b837a052c9464d33834634ca2fbc60b0bed46a630591a8a4f71814988514b8c16452a1f2c33724f5038607083e4a3731ab48dc52598d5a502a0fcc06703f1143e358850e8a17019428550e780ca439a68ac19d1a294886032927c9a23106c020807a9077055c910840f1fea20ec00a80051a212f265e482458d7a090c122925897931fdc40c879f20462f241ba5149a3760aac8a4543185124b2aa17c04f010d50b6097914ea0af415c812d025229d) (q (ReplayFast.packedGroup 6 0x388214bc3ed0b4a169c71482972741245e7979467122e38b2a33cd051c6603e4076846f20e63f8c71d801f29061f2c88594672a3b461c710491788de03b403480971cea245c71e819f2169245e48b951b83360664a8cce21243f43bc71149179cea01a404b846f01da1efc3e3891701da0a6471d491788de025c21c900b1c4e245c90f8e34922f321c2d285bb122d487e23787c7099a38cc20184869ceb09a4135826d1c5639d47144f2f880638cc029840120e905360de826d08e201a407780cd090a11fc71e8e37012e0534712819f243e1efc2d387c71c7e53342018d011c65053604b847100d253f40a687bb2216426488781fb035206941638f2e829b0e6c0a6951787da169c71f4c21a9fa01a471680ef007e01f437d90c5184238a413681bd03f60b1c242847f1c7a38dc88994c183520694797cf2f1c413086a7e8e2d01de00fc03e86fb217211b4a8b85a5090a11fc71e8e37012e518c26d8e21298243bc1748e231c62068c6105517986611fc71b551581ee43cc6d094fd007e5412a89d16d1c4154467158e271c5a098411a89b2a1630fdc06680869e03543c714826d01ee01a49118d011c7638cc1ca8e2f0bea3f947138039037a38e423880ef28ce42c43da87bb1c46446484c81fb058e0b2c7188f0106fa433c715550f850e16dc10480211fc954362f18208829b518c9118e3b09ae0532a85d50b029b0534710550b89ae542626d8e3b2a0f155471e4fb3803e0212526c39529fa11c490195030b1238b40778a4d0b4e38a4143950708fe38dc92e8fb324fd541e07b806b01b15416074807c949b29341f655039ae638baa80c5cd01ee0f7427295010876022aa80c0531fc953fe077848ca9fb103c20584031b42526e71d87b31c65512611a8290a7af0b747174a4d949a175a98bc47d075d49f616c8e2ea3ff10ac04651a580ce1c645eb830d002e11428a0c32304a2189c41e4dbf812a36fa84ece2b219e388a668c2351059151e293900687e738e42d2826d0b86480c039828b1832305c8e7847108e638d471e80710a46389407e8c8b1c62151c71083f30f6d170e001800f19a1148e2d2848100e2171c2da8e291c7e09b4901861d01b238e407b8da1084a16f471b85230f6d16f604b846f239d148e2da8e3f1c7203dc6d084250b8e38a42d28c19182e148c71883f31c42170c1658e332936427468c43f387e6480c2de85a500e24504163949b218a1bec03e8039230e046c8d5452381ee16d460c8c170db6155438784430a46170c66f82e585ca44e28b3c7b71c6d170e71085c71c5201c490194211c5a09b42de85c31832305c71c80ef234a38c40d39166a34b0a2436d945f06d20d9c15986690a46418a8b3ce310b8e38a495683a308fa306460b9167226e368421583f6a2cf31f42de80710746027c1e683c9228246ac08d8523095945068b692010232337a89bce2121f2459a66bccd71c62068c0d38e2328c2388266bc47d016202fc60c8c170db64fc4a2f83670be2181418584891c56335c3e44fa3a25e38aa7c0c4711c713cbe6868e229e0306fc11a91611daf1e34a264e198b664502704c429250135366a68e09081e3e8a6a6c403081238624b9c6af1a991d263a491a492af25149eb8972928b25144ab4ddb9e5e376c0ad8ed69d9b3ee456f4e6582b605840b18e64967304bc59c4d5d825e263a6adc127025e24da6a6c6b10d662c52610c26f2095144e0748c2124b9096614f8259274619ac14f83091d9a32cc2898d5b0f663296355846a8a27144c626806b194a3e048c38c7109ae13546a78d5d09023532289cca50a253b367428259053e30ac9d14e85835a157a6bec48324fa171c01a83fe98571aac475c4cd08d5144e337948c853311c4a4142598cd60a7c18488eb049e026412c8ca50cde0a6414f8c2b274e53ec68b918718e235f40a9803f1aae03a42898d5b194e454423880711a9d35f60a9803f08da355c0748ca70a26356a630cd7d1b25144e03185551aba11cc2898d5d0352040404a871b0f7e4fec62b827304e251246a78d4909064a1a615c55f0cde329447593a7053e19ac65994fb04b2355c766815d01ca318473f48eb8cd619bc150829f061223ac09994fa91d730ac0c494fc84b3096478088eb04b20a7c8ff931704b23c043368e85194a0a8414c829f046611ac074866b0cde44dc11c870d06124f54a7d87cf02a61224638846d19354c5e14f9316a9e3037489b53178cd60c246ab51ff8cd60c246154d538cd60c246a9512d89121f24617844c91d71004475846a9e030a7c7804259853e0964780c66b262d353633686c7054236448ff80991e013296652866f02653296012802b05420a6406c94ff29e20a7c33583090cda4a746698d5701d200cc00f866f194a0f6c3188d4d225a3582a7fd4f1053e19ac18494fb05420574a7ec1b919653296a78803f08da100465254fb8cd60c2462654f9825e2492a7bc1b90abd329e0748ca6a9e3007c150829f29e153d624183fea9e719ac1808bf2a9e33f8c9d15405a2a612229d1c66b06122fca5f4c05917d123ae336866f00be23aa91bd0a72442251e00a83ea928b25144a35233a74607aa764c6650c064a12706c60f07723b22654c11d02f1274e1a289d296832c3c569833f168126a64d489ec920f103c2018e0c91d70f6c1d1846691d3237431948e581f2) (ReplayFast.packedGroup 6 0xfb43da90c3110e0c2c9c2920f02da047c7114887817218ac2d2847f1c6e121471e84831c6a02cc13480ff006208c471582731c620dac8fa82c70b57348471040b9816609a4012802b0062036405c82311c5609cc71882090b5654c205cc02b04d200940598033003e00c460c8c17270a02e4227c20902db16fc94940b9806600ac012801f270a0c2c059826901fe00c408d84ab023e38848f48e231c6e02e42d285c71c6a02f40b68c291c7902f690b88a5066502e6107862f06be486c96f40b384d2009401580311c5209b41388e2d1c5602e40598d91045502ce71482711c5609d471880b3064e02e405e83199c7a0a7636d95330956154a05ece2904e238ac3028e370be209d471880b3064e388c18580c301fe14549078737061a113a059ce2904da38b401582690172549c6d082751c6200949438e2501b238e41388e2b018602cc01980311832305c1188887053a0d8c7dd82b70db6559c3118e3d023653d4710943f1c6902e671482711c5609b471682751c6202cc13480ff0062306460b956901720dac856836704620b1c15b8e2506da0dec30193ed05da526471040b988fe38dc2418e350736121471e80251c7209c4715826d1c5a09d471880c3017a02e407f8033003e00ac1859385064e0c647118515241e1cc439b910b061a114492985f11c6620f471381bd0dca00fc6d08d051e5e545aab4c47f1c6e121471e82711c5609d471880c3017e09a407f80310d96189c118830b064e388c28a920f0e6e1e6c2a455678db2180c334551983520694a8c5565806a53d2ab1c19f2a693e8e02091fa852f09cc7154015834e44ec03295492a4638ac37d90b9001a00543df827504de38a471682971b42558c8974297839e44bc2db8296906b069c032954902ae0024ab286fb227642e438d8145002a35f471a8471106a548c2d28fa2aacb552460c8c171a2238cc1d2807b0802103c2128e351c7e16ec1fd4009834e0024002803f028a389c3929123230a558e2d288351449487e0d38e210346487aab0c3ed22161f2c58342e1856e046c170448f88025524247527f890609f49019526a2cf09b407581bd03fa1d3c84c87ab24fe38f4239920d012e459a93fc483190e4ab41fb85b51c660e4c93f8e3eaabb552403385a71c7e10e42668e33242a100c71e88932a695096144806b01f20dec901942506d1546e072816300f552563ab90c5230a1bec1f6800900fd485690a83af8bea3894a8d955d1cea0a2c2d285f51c4a245c71b84712a9201a40358c19182e076ca4a955f1c56032c23e860527c60ebc36b911f045608c419b8266a92b11f404f84712a9201a406c8c8b050638c4715836f2929557e04a82352101488691083eaaabb402c713555b98f255661d483a108c9555e21787b6aaab056471d55538e0a1f3c583554981d203b4aa455518806324260ac401087210d471f8c151c65553e165928caa9b522c71b554b81d6039caa4ce250bea3682aa3c5bb0411551626d83eeaa87004471583f10b4a44baa88d48f012a38aaa87c2c7040d542e074904aaa07073c71581c71c4e00d401680271cfe322c71e84db1c6a54062e394f49cff09ac71685ab1cfd07fe20a85a703fd539ea478e2a852f03e413c82091fc638fc01c805100a6539c7198e3f1c72106407c808b2a0210bc71a8471072a0a5c3da87ab077954062e3843aa937103ca82522381f6326a780c46f072e1132526c021041117d67808e3f01ee540c5268e352a8a022c2fa842b29ce168ca884a4d9e0238fc52695011c7529367808e3f01ee022c2fa8e39085e389c5268e349e03551c71a8f01242b18c47164f01a44638ec7c080f71a0238cca878e291cea542c90a8f010f76388484c8171058e550a526ca4d2a02526aaa3c431256d551624180f700d6027495755439d4217d47135541861e05d2a9fc19b033a54f671082e91c6116ae04a85c71c6a01a406d80cd0196031c2d58da101ee549c71c8e251c5a11c413582352a3642022d5c5c71c6a16dc71f80db007e105403e86fb0e0616ac3b98e2d251f09aca2445ab9c7216ac2388a258b8e38d22d5c0fb1c4a38e406d871b217200fc2d280951832305c9478e35081e289441a9505002a1c043a3953d017e09cc71885bf0b8a54fc710815709b6051471e82c70b562fe2a9fc2e922da4fae08c93eaaa7b018c5e887bf1c4206640ce8e231c620ba4686528f9c72033401f85bb1c7e1094a8285a503b61bec3818705218a1fcc3e7953b1c5216ec71f84250bae4a3ca738d391c7554ee0df827103f939fe71c953d01b603e46d08e3901f63894a9d8e29019639fc71a953f041139fe07d8e2501f236840ab8e3901b6103c6518e7eaa7f00d406683feaa7b11bc2388e37291638d2a9dc09502ae066c1388cc117a249d416384731c5e38c471e916186f62fe25f6c1572a250a361358235051a2fb48b0553989b6544a3ccd0b924fa215c3cc8e350b4a16dc1f784151c7d54de14581ad2a5e03f2a9ac473216954ce36d86050a5e154aa98ce2f21a2389aa97c0f9086218caa96c5f1046154ae2d395298c6238faa93c06b01f20362a92c19d04de1efaa91c09504e6443aa90c0b5018211c423784731c6a38dc71e809f291650842918e2caa3f02d406090f301f611c423784731c5a38d471b8e3d0a46522a86fc3a521bd520e717946785ba)))) (q (q (ReplayFast.packedGroup 6 0x547c06c40b58c0602d4236803305d9180e039846d061a0b1c0b98e21004a1bec8628e3908e6548471e8d211c520b2c3018e311c5e458407e46038c02169418681731c4200941658dad1c6243ac7154601806653d22e4c3271c55148e0ab8e24861b120c019830d07ed143e65d8e3e861b0c3439287cf091e38e222fc45f00f9142ea2b845f800e07ea186c1731c420c340d08e23023a047c0198c19182e338a186c40102e6388405980ff006600940a283ff0b4a0c346d081571c4a38e4a90954908be171c714445f8b861be2186c5f5085e5554712421b8062086c716830d1c5209e42e38208863300c4a87430d890605cc71082cb043638b40d380b3004a00ac13e927f01b23684164c0fb1c4a055c850421b82e638840d3809500ca02cc019821b1c6e0b2471482cb09060c64887846f1c710b262418c1718320b24711811d023e1704287421b8592388c08f811d0066306460b847b04360c34714421b88f60b2471181731c42069c04a8065016603fc01981c105960c643ae8795221e086c1a885f10a8e295471e87530a863fd48fe4319a28630b490242c981fe05cc71081a7063205d4059809508be0b2471482cb0a1638f401983ff0b4a48143a9852323223474712445f890211ec71e85151c6d082e163820a863305cc71081a7012a01940598733103608bc714846d059300cc2e383fe845f1cc48a181c1059607ea0b9c033045e4f5c0b982871c520b241418e2b0db22952164c173050e38a403381171c460a2471882831c560c3c0e0827d1c5a552c16480d7012602cc07f80330e9e450c88c90c3221e086c0ba84750be20c62117c173050e38a41418e2b038209f4716954b051238c406b81171c46046c08c80b31832305c2d28cdf1c6a117c11781fc8a1f00cc1ff43198a1247a471b430d8b820ffa176c08108020fda164c1730196045c7118025005606940d18e3d191638c2100ce370b4a522a0b9c02b004a143c06c80db059238c42e48e2900ce045c71180930236046405980331832305c18682010be2180471b8c0505da4c4433486031d9238ac16381c114aa1d3c8a19119185e443c10d817318510bb6186850f182e306408b811902360b2471882010c0238dc015802501b2036c71180b301fe0bb43af836b06d20c2c1b6829b1c5a0a543b690c3241e0c62602cc171832045c08c811b059238c410086011c6e169466f8c651c69180630086050ebe19a2100c30d0056009428780d901b60b2471885c91c52046c08c8117016600cc60c8c1727e2169466f8e191c6a38fc6328e37287e502c71c82c708e210342448c050401319601580250a1e036406d85c91c52045c71180b308ea31940cc8e250bea43cca7e86e11b41319604986f90db30b1c89c430d8056009428780d901b60b2471885c91c52019c08b8e230126046c08c80b301fe00cc0188c19182e1b6436d86691c7a06945a38e3708ee444c28a881b0e2e1c643b5873321320c34907830b185208c47158a55058e0d8c1b6829b052a38b2614c5f10ae654025a3c601287d1d7e36c82ed2509143e2878625890638d2287c5c91c523eec2368067022e388c04980b3090a11fc71e8e37059b069428a8c64817311b407f80310906121423f8e351c7a38dc28a920f073602e2164c5c91c52019c08b8e230126046405980ff00620cf40d18fbb23ea1ccc164846d0906121423f87191c6a38f471b830d0a2a483c1cd830f18521142164d1f50e663eec08b8e2303460cf42e48e290126046c08c80b30062306460b82c90b4a337c71a845f1c56189416685f10c0a38f471b84790a2a469222fc1a3016603fc01981c1061e36fc6d6817508ea1d3c2848e37223247a42f8821a859b189430186050cd214bca8b42c9a3ea1ccc7dd81171c46068c19e85c91c52046407f803300624c44a4c82c91c6e4fb43128fed1c561424aa042c980665264a7a8e351f76045c71180930166068c2e48e2900ce046408d93110e320c3438b875f23ea4644399833d01fe00c460c8c1707364efc312862f1c561b2c36b81c1061e34cc5a3866908be05d416682c90ac2183428753bf80ce306460b85f108a21424a8b86690c064efaa8bc6d70aa552667dd81171c46024c05981a30b9238a403380330232046c9888719061a47d4399833d01fe00c471e94991c6e1454907830f1c5618942f8950188a20e6c9eb54999c464fb4a1fc52b23d14fb603385f10c0a4efe9df8e2aa7af53d471a5311a9ea4a4e7c08e34a3eb3eec08b8e230346172471480670126046c08c80b31832305c40d8e3908e211bc71a8e3719be522a856c4731c713eeeaa48e38985317c471586258462485c11545c9a7ae30a22e0c5c10b9219a205cc451061654b2059c269006202cc1038fbb1c6a02e405980c301fe306460b82c7056e42b42d285b70c4618940b68e3f023612ac71085531c7a312439291852a8a103471c50ad816609a47fbc03104113eee0598d2180665402614c031040d1ed69078e36852f30a40a440b9816609a407f80310172120c242847f1c7238d471e8e370f6a083c1638887052e388426d8c4918533fdca314297806202cc13487b5041e306460b811702360bbc1748e3126220a5a443c40f1e5e36823dac0b9090638d423f8e370736121471e8e390166030c07f8033003e00940158c19182e16942db8e3f081a) (ReplayFast.packedGroup 6 0x38c40588e3502e6388426b8e3b023e38a405c8e3d01660094015820b045e155464583191c7254acaae80fc853b02c471a81731c42135c71d811f1c52019405982cb041608bc887913b22860c642d383e71c7e4a3422f829d1c4d0c66059811f0df238a214ed00b1b41082e1058095050638aa105c11f1c5205cc71080650166443c8a1828314aa38aa08fc287016a388c08f811d0062306460b844e817300c405c8e2904160a14a8780b91c52082c14281731c4206a40588e3509b602d4711811f023a02cc07f80311832305c6248725230a3eec89a8095012e00447158e3707e20c9c2d292cf041e181c175866885031694104420b9c6202c471a80ff02e638841058c490e4a461487680b91c5206a426d806501663eec89a95232a85082e05c8e29058e00c43a740b9817238b40b98e21035202c471a84db016603fc13e8fbb045e44d410582cb1c4a325c718422f816a388c0198031012a025c715822f1c6d082e05c8e2d1f7605cc71081a9016238d426d80b301fe429c89a8157292e0b1c1658da1284a38c205cc1731c4206a40588e3509b6019405980ff003e552c05c8da10bea389410590a70e3205648c2827f9c76305483a420b8062025404b8e2b1c6e082c13dc6052571082e05a8e23016238d40b98e2101fe0c2c1938e31059631242248d1c8173552c0b98e21035202c471a84db016a388c0598033006202e42d38e3f0416025404b8e2b1c6e0a0c117c47f0c0a08c40bb91e8841705cc71080b3035238bc0588e3509b603fc853913502ae43e416382cb1c4a38c41be91b081733514a4383f0816b02c471a81731c4201940598093034202d4714827f1c5a08bcaa585a5017238f426d84790e324614a4283f0817302c471a8f81017238c436d802b04fe38b410580252a9609ec06c81731c4206840498065016603fc8bd90c305020b1c1b5830b02ea14243874281812602d471481731c42068413f8e2d2a9608bc2d280b30df102e613f8e2d016a38a40b98e21059602e213fc0b51c5205cc71081a1012602c471a80b301fe0094015827d1f7609ec06c952701f636847128e3902ae11c4717911521ce38f416382cb22c238c213dc1731c42068404980b11c6a0194059846d08fe121438c8e371c7a38e48c2827a845f05cc71081a1012602c471a8065016638b4aa5827f0e324614117847f090a38dc71e8e3904f70e6c26d888707d508be716954b02e638840d080b30126019413f87190f3602d4714822f1c5e0b2c71882c7041605ac019801f004a00ac1408e3d053a09ec0588e3502e6388426d81a10d96152a14ec0b11c6a05cc710816b1c5a082c11782c7016a38a41658e311c5e0a0471e84db0056009406c954b034202cc049806504fe1c643cd917b218603fc019829d0d96153428485151c6e18148f4429da7c60dac302830b0f690a06015802501b200cc00f86db24262fe41b58377270a0a747fe427f82e6388405a8e29045e0b2c71882c71c5a082c0b580b11c6a00cc00f8025005611b423c847501b238f471b86db2426181413dc36b270a4a12117c0b11c6a3e0471680b91c62552c05a8e2902e638840d0809302d602c471a8065016603fc012802b0e2e44d484c84db09ae38f471d84851916484c2aa829d1c7203f47158633242a481205cc20b2a9602d471481731c42068404980b11c6a01940598025005600c418c917b0e2e2124140827b218630bc1a584db09ae38ac1858e3d1c7602e411880d90be2181471b839b08a2142438786cb0aaa0d3c1b78e248417552c05a8e2902e638840d080b11c6a02cc07f803301ae0a241418e311c560b2c187822f050205d423c84750a1238f471b91e90c52154a05ac031016a082caa5925f1c59082e05a831900620fd413f828504f238ac7188e2d04160a021fac0b51fed0c660589292816b00c405a8285061b49f410342ed8db61c3a05ac0b50b6e38fa13dc0b11c6a05cc7108093034203fc059913509ae38ec26d8e3d00ca09ea140c0b11c6a05cc7108093034203fc059913509ae38ec26d8e3d00ca0c3c13dcd150437155471240b59c6202c471a8f8102e602c41438fbb0b7e169471081a1012638d403280b301fe00cc00f8025005600c460c8c170e2e1c6440d834b230a3fd418c8c491c7a121471c840d07da0e6c71b80b50d96154c25591ab040d02d669983511c560c2c30292ce81630fd46d086010b4a0c3416381731c4202cc019821b1c520b2c7188e2f016a02c40d4819b034204fc71e8e251c4612041be90cf1c5607040fe90c50df60bb205ac21b1c5200cc0b98e21061a0b2c71880b30c02169405a83f51b4209ec1638e2f050238b41bd83631c7255241b48dbf1c56433c711809317ae473c0de84011c4e45041fb428187ea368405a86010b4a02cc019954b09060fdc20085c3239d09ee13d82811c5a38acaa58dbe843702d418682c702e63884032803112c2523c1038e2d1c560a14aa58e31034e086c88e833f0ee6524a1fac30d058e05cc710803107ea1d4c71843f58ebe1804012802b07ea54bc5f8475f8066007c858475d819a0fda05ac75d016a38c23aec30d058e05cc71080310ea70b2c714874f850e081a05ac0b51b4211b4012802b17e21b66a97955b0c0738e42398e3c816b11b418682c702e63884012802b006202d40ab8e25193e38a41658e310512)) (q (ReplayFast.packedGroup 6 0xc362db830d1c6a07fc10483f123b10c362dd834e83ff07fc716427f808209fa117c22f1c4909fe20d851284a32fb471241e3837a00fca8281e30e961c0a0ffd52901763684015920303fe16941288e29061a448c7dd8e27007e09fc71a841500fa11fc24286fb1c6e38f485c94631c5e136ca33953884ff09e405d827f1b4109460ff92030b4e38d413e8c0883ff07fc45581ff00e201bc03685cd2532094434882f700da388405d8da107de2172128ce2f03fe0944069837b0c320da2128c0bb1b4201bc71480711c6a3eec71882751f02094213fc27f1c7107460e8820884a3105437041ffa40602ec6d0827d1c720364aa4842508da120c23f84851c6a38dc71e8c33012e1eec885918521321c141f68d2b007e389c8918e29222236b40ff8e311c56189c13b8251064e0c8c41e43eda40638e405d8da108fe38dc2418e351866461438287bb2132442c04b84851c7a11b4212954904fa18ac0ff8e290b8a0fb4a8243ef9ae6148a1f6c0bb1b4200ac60c8c17000a010401f8e331c4e1e240e390df058e0b9c2d541ff81763684015911103fe020471882c717da0da41bf8e24817701ac901844f07da02ec716827d0c36036205dce3907da113c2d280bb1c6a0fd471f920300d611c4206848f050e036423f83f31c6e1f2c1cd884487db0fb40598e2087db117c71483f51c7e03e47168e39017638d4206847101b6113c2d280690bea3894035802b033653fc3e587cd0f8e442c3b983ed08920fbc5788011073638cc71887bf1c6e014ca8193fc88bf02ec71a83f51c7e38e4206847101f238b406d844f0b4a17d4712826d0a99113e05d8e3507ea38fc2fa8e25089e38a42d3845f01b603e47168e3904da11c4206854d816649c4a44445f817638d41fa8e3f089e38a42d392030bea3894035848f1c5a09f422f8e3901b238dc238840d090a0e6cab08e3c891f38a405d920300d6123c06c814d1c71123e1fa8e3f017638d42d385f51c4a0a0c1448e2b1c62123c6d6454b80a63f8a227c5f51c4a0a1c693912f2742446ca9f8e2b0042389c7f18095017638d403480db01f238b471c826b046a11c484040bb8176113c241952f07f902ee1fa8e3f24fe38b471c954b240601ac01585a50b8e38a413680bb0ede1dd48a187cf03fa06ec0de8e2700a200dc210c3a1075238cc71b841924b902ee2a58e2b24fe38b42e38e2904da16942278e392a9617d471284210522388411995370a9a389c8b380bb1c751536028917c8a9749fc71685c71c5209b42d2844f2a9617d47128dad22861dbc2108e2103361b646df444fa4fe38b424192030bea389403580d904d20a1c14182891c5238ac71881c1089e16940fe848fa2861dbc578444f8bea38941448e31033a0a0c715809524fe38b41438e2900ce09a4aa58e3915e21dac3df846f2a990a7614e8178884317d4712802b15e238c48498e2e817702ec2fa8e25033609b403383f51c7e552c901806b084254d471e955b2a5e322c2478e31293e1f3205dc26d07ea38fc04b80bb001e38dc1d4847b089e38ec21094ff0f96450c61681fc889f025caab8e3687eb0fd471a84312ab24a021fac54b1c5a39d471c95490bea38940598e2103360194238844f1c7610e4a018e330806224c887910b07ea1124aae8e28889f11c40cd81590816135c2278011246d113e0ac840b089d152e9018e390bea389493f845f1c6a245c71b445f88fe09f4a93444f8336135c910444988e2100c60843f588e2022c2669075019638cc0108403072a08242d283ec87e711c479794fe829b38d471483f3029a389a1f9c26d00d2552423680cd005611fc2428e371c7a025c1cd88872a32522438b87bf221e169c84c86fb221638fc1f5953909a60b1c71d845f19d636820a6c26d051611fc71b84851c7a221c04b954908da035c0a68da1007e3084825819f1c490fc62428e3d00d2552423681c7039e389c715826b2abe53041d7c1a9035654f213fd1231c4e00fc13f847b1c6e0d3c71f84250a250d3eab2954684ff09fc8ec431989020ffc01a93a0861b09fc8f3429d8616347213fd29f01f6389471c822f9c5e0b1c16e82d905be0b5c71088351c61086e01584d71c420ba48b6420b84da552c015913b228602042858cc721f105ce136954b0b4a16f41f98e36823f38840d3913681ff15b42d040b9a21a388a05ac3a11c1102ce0159186816309e4186402b816238d47c08e39005603fc712402b841608bc05c8e3d1f7602d408f8e29016238d40b98e2100ca02cc012802b0bea5084a7e8da11c5a316410d87bb230a4264382850b027e020210dc0b11c6a047c71494fd0056009405c8e3d284238b42fa8da1252e16940b98e210166019405a820b1f7608bc62c946307d638dc00b8cd681ff082c1178fbb016a047c71480b11c6a05cc7108065016603fc00f819b1076429c8878da102b2442c13f420b9f7602d408f8e2902e6388405980ff05120a0c7188e2b034e0b2c37840b59f7602c471a81731c42135c71d80b91c7a02d40cd821a816b0a747188289045e05cc710811f1c52082c7178143058e0a7471880b11c6a135c71d80b91c7a0194059910f22760c6408f8e29016a388c0b98e2100ca02cc0188dbf17ae38ac0de8327219a433c713827704660db48418e2c86330b1c2d383e7010238fc8b08da11c720ebc716420b853a) (q (ReplayFast.packedGroup 6 0x389c0de811f01b6032c0ff81bb0df643140fd82c7001e1d641078e2d051a38ac0fe80b31c4208bc86781f90342388a007c0b31c42053471381bd03761bec86281fb1c5e07fc08f80db017636840318157027e38943df837d001d06ee0a68e270176368401f80b31c42047c06d80cd00f243e40ab8e2521e60c34a4d82011c6505360598e21023e032405d8da100560a440ab8e2521e60ebc37d830d1c6605343ab9143213246140dd8095012e38ac9ca8e36837702ec6d0811f016638840ab8e2521e60c3471990f901b6018c887920d052e38f49568e35081e314ca4d414d823e02cc71080bb1b420a440ab8e2521e60ebc37d830d1c66017c0dd87c703fe38bc1be90f901b607f40fd85a5058e04fc0a191b1029a38fc71a8421084e0fea0ddc0bb1b420c34719811f0192031c01581bb000e00dca4d83a11c690ebe0ff80bb1b4202cc71082911c5e055c712837d023e036c031802b218a003c3df813f034229541a7ce2305bf4434715400f812a024c0078e2b1c4639ac0fd4291823e036c1078e2d05be0db4a67811f01b602ec6d08079053a000c14842df83fe02cc710811f019608bc14881a10352388c71e829d0df643145fc86db058e0d9c52a85c8853b047c0598e210336389487981a91c7a036c05d8da11a22020471994fd084638d49568e3a8523083c71680b31c42047c06d80cd0176368403187bf221e435c4b886fb2286001c04081fd08020f9c2d283fd1c6908be0598e21023e036c05d8da1012a024c05b8e2b1c4639ac850420f83fe02cc710811f01b602ec6d080fb1c4a066c8508e2f058e0dec0b18095012642720b1c0b31c42047c07d8e25033638e406d80cd0176368403187bf21ae1bec020808102c638cc2078e3b040334e471a41ff8166388408f80db0176368471881a703fe38b407d8e2502ae083c93a8e2883ff047c06d80bb1b42018c0598e211c62069c100910f22861efc37d81ff019a08bc719820f1c520b2c93a86f90a1638e42d28075293630dc71a420f83fe02ec6d0820f007e389c128c1c7023e032c103420f83fe02cc7108e31034e02ec6d08063023e036c10087bf0df608bc71980cb0056435c5f68e2521e64a941078e26845f02ec6d08041023e036c05d8da100560c3403c90f304a108060ff80b31c4238c41008e2905962212100d51103ff38c40ff8e29045e0a447198e390056025471581cf012e38dc08f80c928e6389c0068003058e02cc71081a701b6033405d8da1040203f40a290f9041e1bec38d8d391c6a3124a83420f8176368408f80db019a01f4a8a820e828b051484f91a0852308bc0068003058e02cc71081a7023e036c05d8da1052238b407d8e391c4a106c0ab912700f50a4611780931c46003416380b31c42069c08f80bb1b4200ac14890f31c4a055c0a2872306960a72148c11f01b602ec6d0841b194602ec1868da0845f02cc71081a7023e036c05d8da100c61efc37d8e39045e0c34719422f816638840d380bb1b42018c08f80db0f7e1bec06680c9018e00ac60c8c17040203f471782d705be082c713803f2a2a412c107ce35084a143a105c1c721bd080608f80bb1b4203ec11741ff8166388471881a7023e036c05d8da124ea0b1c0598e211c62069c08f80db019a02ec6d090f902ae389487980fb1c5a07fc7198d391c6a103c1a78003001e32f4a2b41ff80820c3420d904b0df6003c86281fa82c7108c0b18080829b047c06d80bb1b42018c71c840f18b2000ca4d411f829a38d408f81ff0902546471e41ff823e02ec6d080b31c4206a40cd8e3d1c4a07fc2aa90f883ff053471a81ff041e38a408f80b31c42069c718807121d638ac136954b04021bec38190c50ee636b414894490b4a08cc713906b07fd080671c814d1c6a02ec6d081ff2a960c340408e33080231a208fce39023e053471a81ff041e38a413680bb1b42552c1058e330082106c82585c3012e0802105c3af1c56027408f814d1c6a01c40ff820f1c5209b405d8da12a96018c1d0820b221e025c71b847b255d082e0a68e3504160fdc0a68624875f38e408f814d1c6a07fc1078e2904da02ec6d0954b00c602546df910f0b4a44ec1868e3307420fec105c0bb1b4207fc1078e291c7244ec1868e33029a38d4200842704150c36020841b2a0905ce0cd8e24823f38e48568e3d03fe083c714826d2a9602ec6d080b302e6047c718814d1c6a01c42378e37013e322a0b9c603029a38d49568e331c7202ec6d080c1029a38d40ff820f1c5211bc20d8e3702e6522a09fc2c7005604fca89429780560504a8e414d9c720f740ff820f1c5209b405d8da12a9605342078471052e38ac04e828301b201b4710830d10aa0d3e03187bf221e412c62c86fb2286001c040814303f50c360d3834f1c610a5e10781ff07ba053401582971c620c34a8e834f8512306460b81a11c46026c06c886f0d910c361078e290382025423880bb1b42103c0ff826d2a96018c01587bf221e316437d9143010207ec0a1951c852f083c71481c1012a11c405d8da103fe09b4aa580630056487c887914303f60b2ca8e420f850e38e403781ff017636841868e3f2406109406c834f090638d41f8848508fe083c71e8e37058e0ebca4184db052e518c00291850e0a526a1a7ce3f144a169423680bb1b4210940ff847f1c6e30cc88587cb29fd) (ReplayFast.packedGroup 6 0x305e22b94d8982b0cdc7264c11812a52aa606c0e7010119fe356867e981314dc6bd4c0588ea4982422c64f10892fb62389550888f4304223474581ba1d1229dc29f0a752f6e01d945a97af0554a3544d389a651a24cbc693132d2f460488e42896b182c25a436186c24db253ec60b2359299633b8a7c832b14dc0ca44e18cfa138252ac60d22c9294630792a8848f183c1234a2582aa37824cbc67323c5262619c8eda92eb18944cb49718c164c8a4b0c2b526c917f62f885fc92b317549984957814a4baa1d5c3a10756133a0bfc17f27f525163db8466922f016c8214893826204cc02e9096820b068408242ef806645b417382ef0759221e2938fec90df0a0c3028d6490af196494a417382e63534209840b080a381a0b9c17310ae107420b8e0e90af3e642118e0282e705cc7cd4849a4ae3e22422c6570cca1974146483d8796118a41dd06f0cb2359a41ac5e90c651f361dc902a8f770a7c8c48eda8dc71a2491386e30f6b0a1c95241d9840a07623ccc50109951e562809187021e046c26547898d1e4c6c159835f26151dd629a816f27391db63db84628ebf0cfc733818125cd1d6602c920a8deb14dc09486f529dd1d5e83f93ee8ea714940a3474f8ac617442d6474b814e2cfa0b9c1731f5506ee19c81ba8e47177492247198cce0acc15a817928211be602f81f08de304bc29b81908dc30f6c02c84668db33be41d99341105251044134649856632a231ec60b0c1e2992315c68f27e918a61e5901a8c4f2e3427b89988c4b180c27693ce8c07180c27884f716a5180e4ba84e912ed1806a10863287e3131c1f845f580ba53822e4c1430521171e11381d88b87131c09945c18a0204ca142c2f505ee0a140e845bd9e463b8c0ab8dee8b7714047ef45ab82de399a1c5c38b0db9153633c89f089871f5426191ae8a37207c36187ff0f02146a291c60f03be1fec827851ba996163a289c0b30cc651fa0b3c06500c6059a287d1691f85142e32a860885973ce47a182cb1dbd131627888e6891f11c441d445f841615ec8109206889f158c34086488893128c22d94b7099d10862db8d2687eb0f2c2d143f38b9e19d4895438b871650841c44313a0aa212c3c586d30a360c4a10dc47d04350fc602e931307b50fbe05082371e750fb61d683f6875f032c0dc43a3806200d47e883da869f04bc0938988863314dc96a42e3987a1b7216fc33f06922cc2168c2752a150b2623b90f0853b206431e858c852f0ce4a544291824e05949d59182851b0eb41fd4281a7b62aaa132c60908c2099213bc579016509c6110833704c9094630b8c8e84970f54267422f836247da10dc3a323d1083629b820c841f19dc50a420d82523f12105c033004604c2100c09f08fa03620ffceed1d5a054c6fd41f9a83607e473481611b8d07e60ad81551b6107a632c866705e906ee14f838882e7353420d8e1082c71a2c0a6d0ef05e904fe037820a823f08346ed40fd855250a2061c537025e48a426240c18cc6406a05fc14309e20b4205dc2210c1102e601b8579044e02ce22d86088163199432b82f2807311cc0d587be805704cc37f4015822205ea007c94512ae0d141a48958801303b465b400580120b1c0608e2901663884002811f001e1e247138e7f29cd003e05d800f0171002605d800f023e03f40608e29000a02cc710811f001238c400a8e2b1cfe389c0e380b0802b002471880c11c5202cc71080bb1b42003c7128157023e036c01581cf221a388c5288039007e389c12581e88013047c71c80c11c5202cc71080bb1b42003c7128157000a030c05f80db001201e437d801524d1030671780b31c4202ec6d0800f1c4a055c08f80db0182389c8d087050f9e001471c826d1c5a030c3188e3f084a1232060c00504ea38c41368e2d06f609c4715811f1c7202cc71080bb1b42003c712815701b6032c13b824b03920c9c1158e230c62184c71f8369084a0b1c040909f17b5003e002811f01f638b41378e3104d638ac1368e29018602cc71080bb1b42003c71a80c10df61e6410d95088183047c07d8e2d001e38d4002826f1c6209b471495152a61003e002826f1c6209ac715826d1c5249f442b4005823e0324002800f2a4243ca007c0bb001e02e607e811e801f02e400280c10166388408f80db0176368407d8e391c4a11cc00781571c7a38a4717916124ea38c205cc005018202cc710811f01b602ec6d082c7017238a416480051c72047c06480bb2a4203f205cce39001f3e0471a84731c7a171c18c4005801e38a40ff80b31c4202ec6d0800502ae38bc71282d9181900160598e21000a05cc002829d0e061dcc37d90b9016638840d08e2303fe003c71480b902c638b4015813f05c60bac0a68e350376389c16f811f01b64a3a0ddc11f21e6032c06480c70056306460b81c7041638cc1408448829b02cc71081a91c7a06847118c19182e0c6429285c0827f047c002829d0df61d640598e210342388c0ff800f1c5202e40b18e2d01b6032c05d8da1005644347159531037e0a32002c1ff001e38a405c80b31c42047c06d80bb1b42018c86b8005007e439c71382c704a102e6015809501260d3a007c1ff0166388408f80db019602ec6d0802b029a389c0de81bb0df61d6486281fb058e38bc007820f1c5a0a34715813f06fa38945e88093017104fe05d8da1029a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4892441c6110bdd21f62ab855f167e03cc9058d9900463fb2435c60f0c1629c2431d34f16f92176751897a90ab27e48a48922902f13a4559469d8b9e27fa32acfa91f42145478e40b38cda195432c80b28cab004c22d856d0c12089ca3f84c5202e0c841eb83c527111726251901707860f5405c406f8d5a01bc50244c5802651fc0bb8fe108b60c9c2858c8b07ff0294233439d844233f405d431589d22da2059c013190215b4364901701660f5c113831d1c510b462a88a92828b296449a81b10b9102e6009947f02ee02e209ac501021904ae0098654821b15442ab40d59566513c5a9407189ca4104592406f8d5e184c500406d802602649d380371f6e0f0c264406b81ce0512013c3272119009634883fe80374fac8c3401390ba009c009801b0d3a4d849ef401b8036225c036889c8037009c03586a30cb2009400d8131099501b6035806f004e004c17e806d004a006c25784eb026a476c4418e6e80d7009c28293de8027004c0138fdf10d61312009c013004e1404282812b10c501862789454804f4f7c0358817004e01bc06a8ccb00c253ac44b406b90ba01b403593df00e207e427f810c80e322d49ef885d004e01bc1c38071021b018444b407180da01ac27f889d09e23732030c8b5095e476c44b885d0a6e49b2013c8b527be01bc43e943927be17a42e6807127be22d442a806f10fa0ce4030801b004e229c0f782d10a7619d49a08563042220a44178827209e1e2ca1e8809115e16b42d783e511121acc155831521f631dc377810d03c20e740a5487d90fa50dc45391c5296901c69ef88b50cf201c4414904f289e460c0918897115713fc859407180e201ac34b86990b9a2e6a448c67901f9126e096849a911b049c87148758cde508a435c01b00da01ac0fc802502611466231855b088a14e428c486788e63742095d2d10026239c038806d00d6009400d81351d9207e40968555025521669de8308898b17b49c84441a18a1beca2b43eb88e20faa064c09701263b52037c0131122032403785051169034e0d892e680df01bc009807100d60b440698619088223b2168c8ab0bc64f7a069c06f01a622e4037801305a223c49c888ed098a004c4468abd1e5250cc46240d380261ef416888ec80df21644338bd51172034c42c886717aa1a8c345836900262234038806f00da0b449c888c511ce0d140a18ee51dea169c77b4867819222d242cc0c9116a17b49ef43438552357a168c07100d61102064d16b0191047e1548d4c81934f7c03880c9023e219c27f82d11c4a38c2168c0c927be047c1e48866823f04bc25780c911e6009400d811f05a221ac09a84e91d5d0b4647980c910e9047e272947910e90326064806d00d6009400d811f095e04d40dc86fe825739a475584db1d61047e9ef8401111a01c4037806d00d6009400d88ff023e04d442c86ff035a07fc47a8fbd105220cc82787a306e60cf417888c72306050c1a1812b1dd6371c771847105a1047e08f93de91ff4f7c47988ff023f13fc064806d00d606e408f4ec980da01ac37f939091e7004c44888f300da01bc42b944525f24b842828fdc91e723cc9ef4e7b8d121a9a479c5ed0d52034c9288369111a4944038806f0026231447983451cf61a94344949d11d939fe24992829cf701bc0368ef29ceb19a41948e7a9c3b280c51785d11465241e4838e1d1f4e3eb2709c6650cb6198433393a50b95241e94889071c25216e1e9885a9ce717ac81e4e6b8d824b4a731c6571fad071e2b881c70b3939368a58e4ba0ee17da724d08b08c938fe71f8e729c87026c06c4e3f9c9606240c08e409c7b398c0c48f309c7708d4729475d874210ac3ae4e3982de2ca2008d2370022488271bc091012e39226f0cde120c938d619b832a984319dc6104e3388de121c8a980a29c6313fc2684e2f9f6e133a716c1c7274138ae24b8b349c531ae43348e27895612a401b4e25a796157a711c47f0175388609391549c231ab43598b229c132c9ca2a8b2e9c0f14dc097919a9bc305ec1994ddb813a4ac25f0c09317c1374601f91fa9b7f13540824325864a32a2562c40f252d2af67dc8fc1262929ae0148d9692ab1ab482f45c994d624d42e48a3e9297252c55e895509d2253255ec4eb09ee2b424a5c94b157a13c45624dad8a9e14b21e0c3c125b5369601e80e502ba01e26d0c63308ce03d46ccc46723ae118a547d3b7151e18345e24d7b8b3218ca6b9d3450bb6095c3194d678d1e154436e4d5d894e04c265dd4b10cc6400a1e8c33f07a232ea6a6c67921c535169a4914e9a67065c13780e121ea4382695c9d315fd34862ab855f0a7206b46494d1d82b2369268ac1271ab9344683d89ec8de305bc09786f099d705bc9d7914e862705bc29a831299c704bc54e4985824e04bc4c24cd78a6a064439e8739204640d48004cc7a04a06423d0c3730f3e1e84827864d1b3132f691484dc931b049c097898c99770cfc7334cb7824e14dc10686472071327e74694471db90a163328284992f32a48138178991f06c477d48379e1a3bf47848ed1106e3742632c3b901853166845940308d5314e4ed860b13bd1d5e3ab8fc28de340943784c49825e049c4ae4c3d815204c2619c27504e63d5a616d2cd04c130a60c093ee89bf125c29e84de984319e43398ad298334e1c814429981da0a62483c40d120d) (ReplayFast.packedGroup 6 0x4f6097813c905b268c37a8b9c902b268c2ea89808aff1acc24984e9222e15fc414479d8a7a498a3cac1e103be09bc91f413d8d324bf48ce88290b12191c09e457fa09e0aac87d857f235d161633b8d630b0a50d23c2c53519d51dee159835f05f643bc8c383330062486a3abc4f109d2261a3a9c53725e1156625791dd260d0f4627f90a8862743bc17d42cf8d5a1abc5e342b1821e0bda069c35512fd01c603889c101a60ac418984e507a20b3c6c8881520821ddc54643d19c52256a189cfc31052209c3c583130692399c40a816f14da1d4a189caf906260a5c5bc43139f8620a4337806f15ee472c5298339203a307457d42b192ea0ac2167c34915fa0c4a158c0d313820ac41a48f28856327040698fc31052413ca278af2830b0ce480e40d380c22812038c061028a1e543ab80d30eae19e403081450f3a139457381850aae14e4189877b1652212c038904f1519061615884e50cf201bc1e88b2b035a156429c8dab0ef6173c425884d0f161e141888e67059e061459391cb0c1620b21e8ce8507a2274c3a9479d9f8620a4413878b12f620547338a731c71034e0308aff1662034c2728e8506e60f443cf816f209e2dc454690408eaf018455d8a9b154e1d5c272879d1d0a4fba3cec79d1f7e2bf493147578eae06c44a4479590721e5455884e515ce2c942728e85165719e469a4ae79a422b9a593c7f710964c5257ec5390aad2ac641c8061062b0c545ae47958f2a20e641c8061028a3ca4069497b95ce4c744ad484796564c744bd40d39662034c4c0483980c2051455d8a9b154e20e44234a6d86923f0c414878b0a1e4d6463b81db156229b257ac60b28752ac6108853a94e742fc41cd1f90ead126e27b849a902b0d247df9131102a14e441c8e6693a7324c1e88539107305ac945481782de14d441c913110411e5640b8ab08ea705bc5b542df8a6e14d45aa4145828a2a9c0a282df15cd0516695833f13a62aea030c14500c21d4c2808fdd0f2a0e0c2af47958d6a31423a9c061028a29cc3108af5267a186430982b306be1a1c33786b50a023f743ca82fb0ea602f257ac0610d0e051428090f694e729cc03086b506763142539c14500c229ae09a874b23d9018603092030c3e186414d9368933f0ce482c46d986761b2228cc5630cea1b62030c923028a018429a8519133e21545b7499f828a19bc28c8d8f00c214d442a8b6b14da083c6c881df133d2156309855114d514660308535028a14645ba8b6f0c26128c2a88b7d259251f46cb855b088a0ebc64b8cf501f6133c31983b30b9a393228cc061028a184c28c8855164e2b9c27881271c11215629a885515ea2d7c45c833f0aa20cf499d8ab290ab06c436084f10cee45cc14586330c3217347108a7309460ecca13947c8a3336b47138af880c305143378b6100c2363c67e8b2f10aa2d9c09382c50efa1ddc3bf87ff206a1d0428c83b321fa184c5be4061828a01845978afd0362049c6ed8cc680c32d845b1860b0c262bec5b2812700c11fae3f5851e99fb33f45b1c06f0fee20a47de93410c322d8a5b0c1450cde01bc5958b751b5a2d840d886771f7a358c8b98829209e389c0938af9058a363c1208a6e9c5313c457a4ddb82d605bc6ed8b6e900b0ecc091937c8ff31fe440291a89c43388457b4e2796ea2d844bd86772855376e251947c9ba30484125803695ef14d457b4dc7819a06e26d6cb7512f613c45b04d9da632367a6c8cb6f12f213c45af4c9d83be26aa5bcca9b26b2294a539cef9193a2de242ac1df14e505160a28855065f0cd41ab832f1b0f3534a0f89769a9b0a8c4bb420d892608326a0c52502f60aec9c04145828a27da67ec61310d5004e0098e2e996f004c6ed4c978026390a645c0131c512fc60098e26922f004c48b471980261c621c5c0130715180600986008a17004c2854201802608021d1c0130745094600982509737004ca394b5780262fc25a9c01323552a4e009938894e3004c6ce4a4d802651424bfc013271d0d6e009835a92ef004c6c34935802650821aac01306a923fe00993e091eb004c9c248f380264a22478c01322a123b600990ea91cf004c94348c780263642462c0131a8122be0098c8a8537004c14d486380263faa06cc01301b100de009803690bb004c7db414593ca2174343866b10aa1ad44318551028a0acc3099209113b118c1d286e0828b215442e88630cd6363c099889d0d0e43dc27281450aaa22bc4bb81b1269522be0978537092612fc3e987dd206a1d0c3c085190df222bca278948915f06c40ef8e8090c7004c30f862110c5146623580a1032e06b40d8941d0a3225e244ec85516ae14dc4bd81b116c245346af87dd05521d0c55a8197267a02843098551167d218e2ad86131a8200a4233485d8a6e21744bf812f25da25da42ec53710ba01bc4ba8613196e182c43148578c1e215a42ecb7510ba14cc1688b6a90af077c7034855918a215c42a9163115d215e42a88c50c26004c343861f0cd61ad42a89163021a1b74a188619118e51f425484ab0ab622748c392870c663504350846b10ae29341ed48c782f212ac64b48c585a2215245cc1b1024e495245accf10a5922be00986870aa247cca2888a788fe33c46d6485593ee27544fd853310a91d2e00992030c261d2c6c3489d8d0e0b8a44bc781089d22263078533092a)) (q (ReplayFast.packedGroup 6 0x211a10ec3c9276a42a410e485380564af46b1867913a11ff601587fd1391073635681cc908f00ac4e1481580562732152c6210c6640bc152855b283a294a083c6770cf22b3206ac0d5020e17341e994dc81ab03549c9857f28f5180e29b812f15850d6e1ad93f0820f035434e40fd855252ea06ac0d50b9a041c30180fd01aa00ac349932f00e1180e2e680d5020e180a3ddc7bb2081180e2bf881501fa00ac03085cd0c062bfc4238b768c07180c0308ab515722aec2b28fc31052203c4ac481581aa00ac07e869325ba01c2301c86b14de18345b943d98aa20c9436e40fd81aa19bc01586932406173407e86191b1e2054411934524760f640ed885d060a263c30184c715e60d947bf89bf1651205607e8619131e175457c8a6d1a2216fc55e4603899613943018b288ecf30d44298e030832383a376d3e91bf610547c440fd8b9a03f408380d481fb18642bf86ed0ece19e407e8967157a20523b3c5d5005617345578adf0ce618cc4bd828b09ca240a376c57f01aa4b74484861914d91616336942281ab03549a281db0dda1d9c2c289f68ecf00ac4c346ed81aa1bb49a281db0c3200ac54d84f309d22c94559876716d12a6e06a934503b6208c1d9861900562a6c594d0d313a12a6e29b86731f862a6c414864724b5261e86989c28c0726fc794458589da281a06ac6190c0629b44c380d5131e2cac57c40d58baa27dc536802b18421a64414904f0baa00ac03780d50a6e16124c3cb29130e27f2595cabd1a21261e594802b1842261c4954b298baa21ac03789f713f214dc6ba4aff8baa2bfa593c679055204b427b919c95f300ac4e449878baa261c57c8a0b0552467a57fcaf913fa4d644d5490980561a4c03885d512122be451689b30692084c8198fc295f300ac4e085d5139128d61e2859a909b029c23343a18ad6489c1d09374805700ac90185cd0c42184c30f80d90c6603ec07a941d23c910ee31990a508d50dde1e9859a843b401c21d41cd8d5e28e20e3c3770d9100ae01585cd12ca00ac2e681c7258e18cc0e682a50bbe4f8c2b68628839b173401581cd038f17340e394390c660a8410e9203118d0876242821c838f00ac0e38af88b47332c2ad43d9803e0f6442685a2838f17341e98a350b36208c0e3484d8b9a505433692030b36198c32e865710992bf620a840d1b752596336863312ca2bf423f918d1ada095c80e4afd853e119c8308c9492cb18cc14f866d1046186c6b983c50d9225948f541c78ae24e842b686570cca071c17d863306f650048c64af98d26141c4bd4af7850608aa54dd05b097929c69f180aa946b173451a885a839b18a432b865d0cc60f2c65083f50bbe19b4a1c918d039a120c9714a35821e04c402d85a3a40617342d1859d07b229c24eec3d3215652c24c7c5cd2871071e17b82f5038e4fca4b2c6bb207525668ef8da08a1f3f0c41987a310521e2c1a0850f1eda457a3abc757297e2e12481d17323f23f3a24dc9031b4100ae90185cd093600ac99e86130c42187c2a88a5301b115fe272897a805700ac4b2857f125627b44ad85cd03622774339898e8aff00ac4ad89650b9e27bc49681b10afe13c44ac457f8ce617344c7449b805615fc495849b13b527762788a16893728ac33a869d12f613fc24d8a0a8aff00ac34e85cf13ba173c4bd84ff12b2283433b857e931f4d4c8b94381870218ca4adc95b146125962e686332872480c6d0847f053507a60f481d092b7173c51a49598b9e286234ec9590d3a25644fe490995362752475c29b0c651eee25194b68f2b0a8c31947538c3a0362015c02b0ddb480c2e692c70c660a8c30d80d88cc3182c4db464986721eea2dfc4ed142d111e31982a31b310ba633786b9094619a2139c14f088d00ae4ad802b0c3609ca173d2030b9a231c31942738c321e52102c35d01b104f617982f706ba326a05ec6ab087d00ae4ad861915ee184430e861b08021a4434985cd061204f41028d7d0b7e192429c897b09ca15547e78a1f005648e41b380bd1212198415b82e7238a1b24932827311d610fc9ea86fe84e7263c4d1857f12c902f66598d491a9e355c68b819d00d203b4238848d012a09cc376402ba406173405e82e90c66549c01587528c93184430e861b15f2194c33086670ab6192429591c50d922bee817825b23c92bde3398af695f3480c30d861d0d260c2434885cd0ab62be417a92230c652be690185cd15f2156a05ec2b3017904f630c861d0d260c2409e82b3056e0d9c9c5413d8d260c2430d861912b61a44179833d12f61394794813d13e92be647386328ea726643a9898e95ef19dc50f4af389da13e44934ae787424cb24adcd110d2625ec27283090c3229b43398f2906822b9c15382b32852256a573c61914da1394794833d1f9e14e430e861b0d22480c2e682f50c66488c2ad4ab19dda055c6fd490986120bd4484801a954f119c29480a517e1053615992a3017b053405e4603930e180a54dc5d513b529ce011907494db28142ea8a3094a718cc07a8b3e93a74d4c1b849878baa25fe2798a0a92f7480c2e685570c02157a4b3c96f0baa259a4adc95b0baa258a426c917099d20e627c8b688c4f189c27484f1131d04f62008795027a26645c6882d8a6e3a8a3cad2a707a2154a09ed11710621ca433b882d027a263c0d8812722e61e840b4879525f9) (q (ReplayFast.packedGroup 6 0x3b8a567d50b2096037472f4acd9262247c48e917712652afe7c58ec51bf92aee7af840f1ec52ae66f68f55081e3d4255ac1b712ed2ace7a2840f1e8d07c62cc81f095570a548d1807895372d645da8b9f09ce2df22dcc5b907d92a066f48deb0806379a4c9ce4b24f1241e01e803b000906d607281b48ecf1d9c48346ed8dda2a02424c849132649bc6fd4a8d951a37ec2058df8951b104c75a4a819c023e5c2078f8e94ff050c50e4a7b9386050c5034a6d8bba46da4c9d247080637da4becf8d1f29207e9f982f68c87207c3ff83b90b1a190c82e47f58fea1a5a0f2c1e50e55254e34e855a83cb46041e98f7708d6015c00981e5015603348f4901892a314d45ca494f8aae42ec231494d8aae157c2f186008f63157c38987b09297134495390631c49252629a8b3492071fec40785f7a2964e7c2fb488d8a6e14d45c748238a6e2e123d8cb3f0aad1d7ea048c29229d1d2e554874b27061a5409788290faa2aa4a778aaa8e972aa42748aaa8dd304bc53f429d8d2e20a432687fb05391566276875e83cf1cac1e981e503ce004a25bd08b1bdd12868458d0504cd0f3ea45843c87332cec48142e78d5e15942c693790ddd041e357933881ab294c43140198ab2006406a895309e22b3a06ac0190e9615644c589ef12fa03061e48a6c8033156434980191296041c00c80d50ab213944a684ed01822522083c01901aa25442ac84e5017a253433b860b0d5e43fc4f883b30a6a253a06ac0190ab21a4c4a585590032035427c84f109ca030455940d58ab2006405e84f909e2139455980d50a6a42a456440d585ce182c35789f1020e18646104047a082425c09183b325d1006633c80bd0d2e20a4827804700321abc2ac8693150218342a680d5096e460a06ac0470e962492023c559008e02f4272912903b632ea023c5590e9602f433c86971052413c2728693104613b406a80471b59035654690b281830f3c06084c8808f1abc27286930c1643fc4f883b30a6a425c6c884ed132100662ac80bd01aa19e434b8829209e1a4c894918303b600648ee89d112e9006633c86971052413c8c19129008e209c3c182a92902203c357860b0aca355487f81dd247a15348d781250a6a0e64374801909421ec427683ba81ab19e405e869710521fec27282a921c6048c26883b322960f4c82784e50d26264c27680d51b59208e33c86971052413c4c990ff07662a34268474b8cf202f4154888c8ab315644e68559125e02f433c869528b220a22c1c3c525b515662c1891d0b06156434983070e9602f434d88290d5e26943068a9307a611ac80c94df138a208c35587b71382272c1f388488e9702f44e494b5134915662c180bd0e96156433680bd0d3620a4827858314f5156654d86c10c1615645604a9b8d3620a43578a93a47a270a3a5c5830cde363c05e869b1052413c3a54a7b9b1e1d2e91589bc8b07160c05e86790d2a20a4827874b231e513c4924969825e049c4b4474ba09e4d6c3a5918293a317a41fa4583817a160c33c86951052413c8c7892a8b0702f433c86951052413c2c189d1231e24922c1c6790d2a20a43fd914b209e1abc2c1496fa31e25ba4e8c60b1f72209c3578679055227446b14a6f80c22d724a7d097129d29b68cb8463262e4a9a4c9d18f13250fa62b483e90b591d2e0ed81230e55160e86983b30b063672038c69300e11a762a8874a89bf1a7470e43a38cfa137a016c02d07450ec633183b0891f039424743d98cb60f621cec337073928d62f58e628adf15bc51a4a4b812638da516c4a52775287e19394bc82c70bf40b1414b80ce052a38cc2b70e311b8e2ee86e287df0a2c1f743a380420e8a0cfc0eb2a4900260cf800887630ec45a349f5a9da2a4a0f9c1f31b89159e3599174876f0edc2b3858c92bf049c4a8495d92ba13a427b895e92bb25742788b0093df13e4276899493a71edc04143d98cce0f64a3e49d18aca43fc25886ee862b0c5427684f3171926fe29a8b18931f14dc29a8abe930f48f45d049678a6e2c0a481ce2b16651dd624b853d0ee90b9e56584f112a10736154860281ab0f243c390b3094e30f423540bd839a0b9c06a85cd07924ed4235948b01790f46136923e839b0b9c0e680d50b9a0f44319825b0deb0f2423543d1805607342e694390c321bd41b282e707a21a4c1808d4b20b11bd60e683370d764164173c1cd0dea033417346f5920607342e689870dea1aec19b863304b21b2237ac6f5005630841e889668deb284c50f86f51265259e3498f290da225ac42887a312cd261e4c781cc92cf17344e94909805214b2481d20312ed10ee3298e12854b0f2c21d41cd854a073224dc6db1b0d0a9690185cd054a353431941078cea041a0e6c5cd039a126a429c3c9276a11aca458fcc908f173c4f7481580ae29c23fec7fd148e182c52547fd8c1a183c56d463d8c7a2d245a543d180560f444fa89e3067e2742330c05b006d15fe3068bc687a300ac4df40d3866a034a10ed3b314f618345cc41cd81aa177c06a81cd043a14dc4d684ff12f5087606a821d0afe14dc29a8a0b07a228822bfc97b09ca4d6210ec0d50b9a14dc42384ff043907360e6857f0cc226ca2bfc60d0c1e28b20e6c7fd102a19e430c81cd0afe358a40ac02b13491ff606a85cd0c32073442984e5043a1ff495a82a923ba40e23fec8150ffa) (ReplayFast.packedGroup 6 0x194c57f454d966e2aa42b18ff089e72b5c3af8aa089772cd4a278aac8953480c42642b5856a0e760be82df8c26006215ac2b50ce619e469a42b5856a131415a82df0d2e52d44148a4f209e463c4a142df82fa00649018b2f067617243bc88271f7e1f7c570861105be12ec51f42df873a13b416f439d94ba4c5452142df85be4c5452f8a63208e297216fca451492411c52142b585be0ad434b8829209e52d4541944f149d0ad62be869302fa00641ce86ad0ef2171c41491cb09520c0c09982b489531de4414817d0d5a15f43498019073a171c8e59301060207ac25493dd0aad12a621981331ab63aa42c58e8e873b184468842df82fa006416f861107390b7e0be80190afa01bc34b8829104e3efc25482df239628fc53a84bba62a2962254c45b202e366437080cb019a12a45bb8ceb09ca51ec537439d82fa00641ce86970b8e13cc41493010d5a12ec3ea91cb0c660a2c5db85390aae156c27281ad22e6296a279c9510d2e20a42a68b4709e6472c541454da96a51ec54144bb8afa111e34985ee873b1a4c2be8d1082fb05f42e6943902fa02f4309817d017a17542e6857d073a4b74038861110a50e760be80bd0afa0e74308895a873b05f4356839d02fa02f42e6845b088d0e7605e857d0c2230a45b98c34865f0f2495384ff232e38c42af9317110211920bec32f0cde05f41ce84bb06723fec6c794a70c161abc40289bf0a9a14d4107454d8aca31dc34b44bb865e05f42b286af097619e4154869721fe20a41d99240897705f490194b51a96290c33b85f11a2e21f42728695120620a2197c54d065e12ea2a6c6f11a3612ee1ce8a1302fa12ec30586af138614dc5c744bb8cf2182c357854d10ee12ec87f46f19782480c0be85650d5e345c37886790552295453c89ad172a325498746f18de229540ef82ab24f2338c9b946f1931e291451e882114821bc42728e84978305f41ce860b0d5e52d454180fd149d05f61ce8d4d1a56353c96e866f1ff62c847fd83391ff2529c0be816f1781353e695866f030a3532695cd4d06aa34aa68dcd1b156a254a426c45b109a0942198c35706610d563098e4f06724074329864f1702185c1aa836b234d35366a694b5136d35363098d4b873a34d49d691289a6b52d45274d2ba07e273433c91830f0220cc4c586949a2f2ad4a0e4af586720a7c57a439d873a1a4c420833d127f0c140dd45798f4a4122262c3c912950e762bc87791052413c48194b5127d02ee22d80bb073a198c2624355844235a471190d906a920865ca8a408af3208434983050af1208630886ad0ef220a441087f70d2615f429a8d111f9623ba688c45b08ce405c6d08d9901e62e7c2f74cfd894633ae9ee8fe09043183c34989a510424b7467548218ef220a43c591291042269a675d1d51ab60c140998c4c90430c44410821102d605bc2898fca929713fc4a545799c9e06ec9258615036e2d5a15cc2b90af12d4e4148833209e1e2c3d1875e900b4aec14e880503890f966b4904d07c9253609782c50b164aaa31ac57316a50a7614e86370c6a44ca320d1c9275a39e20e2c1c50c6a190487145c7a96a29e2059cc81016515e62bc85c68aeb480c4a643e98d020fa20ecc57503b12cbe337901c876311fc1d845778aee2cba51aca351ce5205e3598816998f28b46e848898d62222250fc321143d2a9e0638aa68fd714d43f5406d80aa01b2059c6b7016532868728e74982b03b4ab142458d820912562c47115890cc61108c150661327e15482ab137932562748e7e98ef43fc41488270766510261ec0cb06d60e3261ac5cf256a272a614c9b30b9e26d24a5d09712950e261828388983b0cd414d83550711266604d809f0a590c4e1598313065926060718e32907320e427884ed130120e641c899896671acc3578b0296032ccc41987a310521e2c8278b8d0ebe2c025e3c49728852eb65be82fa9743035c1b342858cc6197414242b59ab63aca0ecc2b503b10e2e1a993f686b30d64347838a973f10cc2af4b9d8866155a5cac12f0c724c1434a4b8f825e07125c2c55f170306dc1284265866e088413241e39e923d947c981e31bf92d1e5a384f300dd2df6897939a96f317346b680bc82ff06a40bf4b7788ce2dd6462855e8ff31fe493c41e5a02207925b9c5350a6e28225b8d40d17012dbe1f38b4096c32d842ab4b6ba30e0bd25b4c5011fb92d9e9168dca96cb00fca4d43a5874a36e2543c6c10c16183c7e48a86953f027c0638d988a172a7ca71445d806e11742854b638d2616fc6d64b618e1e53da5afc6770cea2eb25aec5630b5d254629b895094f314dc29a8a78953f198ca0b4215842a05d21e7c3cf08c524ee54e84e9153d24de49d84dd126d2d660d8819088930ecc2244b559cee370252dce0d14b521464289106969701749b1420d89d6083257fc36906552afe57f8abf1b812ba684383fb006a2ba25a4c0d706d12d062b185ad216e163a574c57727cd0516424814485032d04140834927b62ba25a3c6ad0d622e5259dc5370a6a2e4a4a4c53712912cc60d48f18965f1164304471588123d3a375c19903361bac8428714965709e49084b298a2a385a592cf37081e3cd257fcc9f02ba055c7384af988f211cc7074af380660f6a55fd4471b9d29fe4988a7f139d15c62b885a0951b2a3455f4abb957637ba56dcf6502b6)))) (q (q (ReplayFast.packedGroup 6 0x3d8c7b3847301b6002c79180f71bde018c5bd8be1171f43bc785455d9bde113601d8f6308e6122c8fd400b81223d8c7b384730916032c0d68b7b0f4a00240318001001637bc07c8f590aba3d844c0844d046608fc11b85f11e7235947ab455d80c637bc3db842f0ab92dee2458f6301b64122245cf63019a10042458f65082e102c7ae8c691ebd2dc674a8b6f96da3d82245cf63019a122c5b88f6908322dba5b8c48b080216d25b7cd391eb9122e7b18abb1ebe10347b480f91eb203c472b8f6316de1c343e7847101b6122a5b7c0e120163ce25b6c1831e16044474b4b6b9d2e3c2a5a7d4f101c208cc11b8f3910de3d5a5a5cdef1e462b963a288e58b7a05743ad47c183063c2a3add18b1d291cb68778ee28dcf062474a45119e4637bc2de815d0fda3a52273cc5f18ba1b22250d06b1a7a12b21e2c02b1b550c3e0ae8cc0859b1a243514273824e2492090cdc7075e325c64d8120845b2cfc9af91e483c7139c92641c18a5e48745f841a388aa119a0a7ca8d03c5019e32e92e500ce15bc2ce859b0796536c362814f010e2394065822d04c5053e35c86b7266a020c13990d10189019e0d180670b324ca2033c6bb0d6e068c967908f04061b1435c865d0b420f2c1e284a11b5e019c133927b029d019e35d86b7259e1c84033809d08c2029c12780830eb61d84397846f01de09b494088af0eaa0b343cb41a38d8a068c318825e8347166423580a7214a1664a0c865d0466118c2888ae50d721adc8039109088a36bc396872f0ec21f0486e872108e2070423f8b570dce0c3c0d18e6c95cb18a4845433f80322d3c572833f163d2d1e24a812f261911760bb845c966f09ac60a4b35866a45ba2c9c12d1cd6164a598d1dd00e22632592c5b71c592c660108cac95af2b5c58c8415081a377a58ccf33084a37721bcc3790ab50d4e8638605066a431c15982251ed60d4c30a829b071a2a4646284668aff4c7c51742cf859e36ac95d857f152125366b78c08836706cc73642658ada099407f47b58ad6177434487b526e917e682787d50bf118363ea904f247a14dc4a645f98582191c8a342138c1a084c2fc914e86270acc5be83128b9f0d042e78840961f00ac5704ab995722c06a598423081637a257fc0f71a011d7e3d187810f261d7a18acd15062a3aba579cf791eb63dec6fa8f73008209b4204923e95c70bfc3458308920f241c03d4ad7964a378a569c8f506652b1e19d923306652af60728080887727cc4f083411475051e143814702da16dc16b843a956f09b47504437886e500a556c68927892aa60158070954302f496c4a9d8c6617344814a8783be32622dac5b522012a0e18a941294eb11bc58949478806533223cc71b2172136c23c894718ad29be020807b298603947924a259b9a39945378a2502be370a537ce651a3a36a2532c55502f214aa531c01f15e5297629b8924914f229c4f64a5ba8ca022a52cce891bbe054c76c4a5587fa0fec0668eee949f1a2c3534a4987560fea522ce5d1b46103c72f42b1841604c447f82b092fb25f46ff4a438c0e09823cec6590f3929060158840947f18143174a3d9d5a3aa42018eaa937f178c2e5498f8d724c92197d2a7065e20142a941e5836e0f4c2358b8120fa07924b6c68b2541254622d94d6909f19f47e9884f2589252635686b117792506104939903a11bc637894ea927740fc388435986720d62453c9e70772279243bd3f520e22daa435c1df136d07a6345866b03d20bc2429c1df12350eae10583aa909b049c4a0416385660d4c0b19350908f082c516438b84c6099c0e4838a9043153c4534805819a11546cc47d189fe0e668598b4b07311d2e0ef874a8b930ee42e447bb8d1619ac3cec6630cce52e23c3c5d10c851d2e2e88b6e8de3180495345c789ce171a370c5330c87124c27391b28c6b174432145c987ce1a0480987d910121d3a2e3c4930d021f422d5cf4b1e9a103c540458b81b211fc6cc4587a43a13222acc2b306be35a22a6cb711799130e29a8928829b1a3c1af814c85030a0443544bb8d6e18d21f2c0a925d50e761d98e4c87331e1c6ae90b2856b0ad45988ed2856b06840d28ef085032a1c9d9417d806a4bea084c45b0f7501c60be80190c2605f400c86110502173c0be884700e204244e5407182fa0a0403888470b9e175490185cd00322dec55b806f07322db429a935305690e6622d80bb1b4101c60be80190c2201c215ac34518e6161c7ea407182fa0a042ea857d00e2006430982b5108e04264bd84c509ca042455e8d14856b0a040be85cf003218444e54281873a0a02138c27107ca02a447a42818732131415a817d003218449c68697104e3efc414878b0952171c8dc857d00e212ec261854d22520a0427684971b3e160429a880485030a042d58b0e8a9b2b4c57184f38ac62992261d3770502210225dd38d0d2e20cc3d188271f7e20a43c5904f02fa12ec08f84c3262a2eac2ac8b188987463c4b644bb89e62ab21ccc17d003218449c6817d00320ad430884a90b8e46e434b8829104e20cc827878b1f7e1e8c25d839909864c544f1942d1425130e34b88271f7e05f42618b01153a1e7456344c3898613a449d8b5315a5130e4c78b9487331a5c413882902fa25241cc87f70a9a1d2c894858b0b02130a25dc17d097613cc98a8a288b8f0cdc1108d8f0c2e) (ReplayFast.packedGroup 6 0x3a540058299004f061c785400b80161c2c06580cd118a395c07b8def0076036c051400b80123a5406580cd118a395c07b8def0006122c89d874502a6044c7714009800e00047b380151e16069400180090396032c06688c51cae024407b8def007603ec7ac8f6300023d9c239848b17b62b3c37e826f04d61c247ad8f57064608a411982388013032c06688c51cae03dc6f7803b01f63d6424580db1e722f6c11f8be50df9001e00080030cce14ac7b180011ece11cc001811d064a05e47ad8329056606ac7ab80071cae03c407a80f31bde3d647918c1106de1d1c28881b4800f000c1928f5b023a05e41948f5700023d9c0d58f6308e6036c0038f5901f603e47918def00c6009ca914007800604740bc83291eae0c947ad8c3300023d9c0d58237000e37bc07b8f230312002c74a40079ec600047b3847301b6018c8df40018336395c0048f2300023c2c0c08e9500aa40240014001800e3d7424580090002016c6f78a6f0df61e940018f63023a05ec74b82ec8337001c7ae848b0012000402d8def14de1bec3d28f2300063d8c0c1830d1e163d8408e817b0a12494a005c04f1881001e0058def000303c472b80f91eb2000c0048f230336122c7b180db03060c347858f61053232a4237898106160ca400080071cda3d5a0cdc19d03363d6c1728ee280170024791807300b607b438287cf00163d8418684611cad0c360c4855c80173d8c237800a8233060478541138232461a02dc0090006199432d8cf719f2006c2de40098006199432d8cf719f203dc6f780090036155456d400980123d7406380cd019623c47ac88c51cae03dc6f7848b0e8a1bf438480030cb6199c06580c719ee33e4a7880e1046608dc14c8f391eae3c2c0e5805f184a08a40c388f5078e4c4c74a4009818e033406588f11eb2231472b80f71bde000c32d86670916036c67b8cf900123c2c18694f1030e08cc11f8e951e72044c02d8917184a0e4c2be924e861b032c06688c51cae03dc6f780c711e23d6400186650cb633dc67c801b1dc6054c74a830d047e21ec79c430d891608e45c7870a8013032c06688c51cae031c4788f5901ee37bc001848b053253c42aa800885db142417640099eca002456d42998006199432d8667019633dc119823705310bb69298f60853332847ab41ed9bde122c55e400982c2343474a82b319e9000e0018e5703da03cc2af4003818e033406580031e4623c47ac82991bde122c7b182ed29e208cc11f82371e723d5c6b28605001211bc7b042ed853237bc0f68f6515b605843ad4003853237bc01d81ed1eca000c245951b0e0a1f3c2458f6301b606242438e9508de2dba14cc00309163d8c06d80f101ee395c79182991eba06240c18e951e162db400a8f610a1211bc2bc925285330a643ae8f5e85333d8c07b8f2303da3d9400182990f9230bc0788e5701ee3c8c0c48e95089a060c284827b802a3c2a0f6c0031ec6036c13d8f5f00d211c41868e5703da03dc79185b91eba175c7ad89470f9230bc226850905d9175e07b8f2301f23d64048848b1ec6036c137819d216916e60f680f91eb20c3472b8f6304f63d7c238848b01b616e479c940501c116e60f6843501f20c3472b827b1ebe000c24585b91af601822dcc0f71e463d8c238848b01b61c3c28484870f9230bc226455d96da3a520f6c30d04f63d7c00181ed0aaa3c8a0f6ce571bde3d8c23881ec889b06246028b70861b122c07880f501e637bc7ac830d181a3d8c13d8f5f08e2122c06d8ca2861b3c8c4728dee84f7000c2458f63019a33dc67c92ad1eba09ec7b4830d1cae03c407a8def1eb23464381827f0fe63d84a4585a50bae2aa42ec430d80064ab439f42c9a4ba3d8213dc42d0b72321a004c48b1ec6036c6518bda80073d9c0018f5f0012395c13d8f2301ee157213dc09100d23d8c2458c151ec611cc245830d1bde03e47ac826f04d63d6c7ab800b0f961f248858c2f0e1209ec7b0839b28c60b2422584db1e1614247718327211109ee0708f39039209ec19387c0861b3d8c23981ed8916036c924802780e606b4245913b15c900260018f5f1ece009c0788def1ec63d9c24581ed00123d720f6c4731f4500267b0809701e63c8c07a8f5900d23d8c2458009166e3d5a004c05901e23d8c0658009061a094c6b281ed0b324f92186cdef16ca3ce2013c02700131c143e7848b1ec611cc004402781e237bc1868f6280073d8c7b384730006009c7b0844d1cae03c407a8def1eb22dec3e5913b061b1184186444d9ece3d8c239848b089a1c2c386913b0f9e2dec7ac80fb01f23c8c6f787451696057474a444d9ece000c0138f610752031c2268def01f203dc7ac8f2304d63d5c302900701c2062479c8e95294607243304b8fa2762f6a5a5c07309162e3c3a240279ec611cc245800b0f961f2489d8c2f004e3d6407a80fb01f22d2c72b4b8fa31616f2013c48b1ec609bc1358f5b1eae2e3c72b80271eba2f6c3ae8dee804f494c2848515004e3c2a5c7c48b01e203cc6f78f23181a36943ad85bc861b0c347ae400b89163d8c004c0db090d000e7b18f6708e6002c72b80f101ea03cc7ac8b7b1bde018c7918f6308e6122c06d87c700062f845c785bc8007018c3e587c722760024001807a96f7122ca7f8f6280173d8c7b384730916036c048800b1dc601940d490b48017)) (q (ReplayFast.packedGroup 6 0x6043e38f0b08f24c24771407f80a206aa022c0111eba100420187b71ebd009e04f80011ec6009c7af847b01b23d8c0138f5f0c3a522a013c00300223d740138def29861c143e780e90022251c7ae40278336002474a8027001643bc77185551ece06a40048e950202019404880111eba012400180011ec6038c02284731ebe11ec3db8c97080210bc13490d500fd0116201847118ae136c39291851921004600580091d2a000c2308e5701023d7c7b180e30312061c7918f0b0f6637bc55d89070df643bc77184790aaa3d9a005c00b00223c2c0048e95000233dc67c81810089002e004800b1cae11842688f5d00023d8c05580091d2a3d9425c8049082e000c02680571bde3ce4a6186fd0f564f0c1df40118016395c04f800100223d9c012c5271d2e423400f8033023a02ac44388af1ad100460058e571ec6021c0268f6508e6027c0048e95000600042308f5d009212e420b8011090e1f2c88590ed0f5a1f942698bd707760efc27e8f5f1dc60e4c038847b1a12009447f813c80233d8c7b2800b1cae111404384611eba105c0048e9500921d34239816b000602bc05680ed01de3d64070824f214a3b8c7ab8f3909aa06fc0bf849d0fd5002e0048e950016002474a80270226021c7b38def1eca034c7af841301ba3d8ca30801081a7044c0438f670002080423e809f00120ea40c18f0b0a4e151c3e2817b211a007c08e822501a604820c1c009030e3a52089c1130e7e045600091fe8227044c2008f5f1eca002474a8f6301c6061c78580e100233b8c26b84710006000467b81151ece149c1008e97211a09a401980111fda069c80e831b1eb50456238847920910386a308556810f3d940048e951bde00f400181cb1ec5020621387b680f30024373406d8312395a028c4db0e590056000801523fe3d8c00a80510f6e3d846f780e900123a5401e80031fce1f2c89d807880a33d8c6f780e900123a5401e80030002100403d870524061f3c246846d0ea630da00ac0151eba3d8c00080510aaa3d9c23982b11bde016e217808a80a300547ae8f6300123a540018f2300a237bc20d94c3009e1c147b087cf03023c2c00e8b071ecd0146217876c809f530c6588a74803b1204a4585470a4e188c2a940159eba3d8c00180150eda10c44bd8f68802b37bca61804f0e0a110c3e78a751ec2178ca45400981c2002404083bd1ebd002600e8f5d072a3d9400080090802107413d4009802a3c2c02880091e45014600e8395000233dc67c80511ece3d8c8ad8def00b6395c83e8c6b196e4e9c2c3806c80a3005478583951eca000c00084d51b7e1c947fa87e90e0213ec257805100061d149d38e56802b00741ca8015212e04ca040c01d1eba0e547b28003080a020425784c9022a021c77184d71b4e1f8c85c871b08f2518c0828f6716d63d82043c081003a0e542648115230d02060408e57010e0c34771408780020e547b2801d1eba10141ee84d713f22f7c21e40818e7e00767b180811ebe0e547b280030002102c00e87cb2276021c7b084611cae1d14028401d81023d7c1ca8f65081611c400e8def01d2121a043c3951eca102c88581b528c5020602e80010102021c6f740819ec6020472b83bd00b7000c1ca8f6508461d1438287cf0dfa1c2406e848708e611bc7b38f611d2e027c5a78f0b1eb2060c02d8f2281030e547b280031ec610ac6f780e908460204192442b80ba0004043c42b010d0c967b183951eca03a42118324878f000c200842b1bde03a40408324877b33dc67c8ce6872b0e5409984ff098e1db21cac00117be0ca66f78f5f1ec62aec23880e9090e0a643e542b180060ac2192c46105910c8e2158c7c861b043c9d3407f9bde000c03f42ed890a0362172c0ed0006020604087ca8563530c38287cf16250a666f78003010344ec040427ba85e37ba114c5e7119e49442428a6d231907b696b818e809f000ca6187050f9e29d402741cb88e6329a0dac4d701c3462c771405197be37ba027c7b71ec100760008bde8007000c7b14017826604c408a84c88007005c0018f23000233dc67c801d1bde013c440920b1d2a007c0a981ec809f33e467b8001000601168908f22803b44843a64017808a007477180171eba37bc56d81530b863a52022c0171eba00042a5401da3163a5472b90ef004d005e00080170802106c0458dee802f005c0018f2319860e1467b8cf90d91005e00b8def1eb2395c00e870b0f8608e40708233046e3ce47ab81c910de0a0c1158f610be23c0200ecb8f1bdd005e72b8045036a007400f8051009e3ce474a81cb1ed2162408982291eb20384021870b002e514a114c04500063c8c02d822904f63d7c3d6842f077e12e47b2427b81c64922114c04500063c8c1ca83bd0f5224d485c8f6717da136c0f6d1871dc5072e000808b087210c47b291cd1ebd016e23989351ecd000e00080031bde016c771815117be3a520dac0011fc5016e877805b03573c2c0c08e9483371aac72b41138002022a02dc0031bde00044094009826201540c18e56800f4a2c099400380e606b44724001818e000c32d80091e46001c72b80f11bde00040ae85111d2a01541584001800e395c0788def00023d9c0048f231ec6122caa98abc800f016c74a80091e46001c0c1827a80b70024005c1891e45002606680cb118a03ec72b8f590012) (q (ReplayFast.packedGroup 6 0x38e04684671b3203cca0e8467011a026406e8d9901ea18cc05785b701c614a490e8aa681c7119c23180590132023406e8d9901ea18cc05785b7038205dc2f085b30bc6169405a80f301b60ecc3a686b90a72149407486c901c60cf4076857f0202416409b41018202362469f8d29197e3154683823519a2062c4dd85f3108504060808c011a76344c6798c4b195e2fbc23a840f02ba5254a9d4101820233bc67f8be7046a103c4d54101837a09b40fe91430ede0a549478cab17d6347c69181af021503b66728be3199e336c5628cc881d31b1c18f88f281c71b24329832a81bb116c285851304ee11741ff8250815f4f8c6cc409d8d8e194c7fe409981ba1b1c04c845b015e00a498b809d011a114c14186b90456447c36b92f681bb026422d80af00524c5ca3e86b920b2026422d808d015e1b24329802908a60cb44768c510a72027422b8445042203740db85170abe178c28340e18a6e2e5206ec653260600840188137065a0cf42e690a301a611ac3a6920b14e2157c2f184e501ba15fc6218cd919ca2f8c20d8b5a81bb0f1434d88290faa203c06e86c10d7e17ec4c340dd859e0a0432040d387b6178c9f140af8a4e00a204ec08d0132116c57b822303ae075401888a508a602740149317015e18cc28b8cb70c020a6c07a855f08d634e42e592670d120da48b68019060215fc16589ce815f1ae436d86d7065a1b1c334409988ce02346cc80990d721b24190852f0946196418e80f501e618cc2318b9f1139026623386510a5e05dc046866b013a366423180cb01ea03cc05286330132184411380af006d0266319866f045600d45cf83da811b1ae419b80990d920964046826704be029c65b408d811a0cdc35c86c922de0264069825308cd034e12c8653066e46641318e35014e22ba057c3c10bdd02b617581d0811b026419b86b90a4e114c05686c9066e194c12c92171ffa23b4053808c815b026422b84530a4e027c19b8031003e0aec4fa8ffd11da231c05382670d7245bc94e4099933202ec01486b9066e3f1c294408d866e098c133846b043e2e6a040c1db0ff101fe19a907880f713fc854832e80f310646da406d817a43fa02dc05526410146282897a809f15ac2cd8d390dc5013633a87f50b5d01269a992f4804b15bc3da401d8bce2ab200ac2fd0d1646d2008c3411481002e214906c8013154414486dc800726e451b89e10afe4ffa000c003000237bc008840100123a5401e8f6301d201ec38287cf00160b22008cf6300163d840088f5d000237bc001804e80232b9c0084001802204540008f651ec600440058f6100123a540018f5d00920e5c20b84b907761ea43d787a50fce3c042f8801508623da405e84fc802b002c72440018022000402d4011803a005467b8cf922721e7400484cb1eca0044791800b1d2a00040dc913921de4d448228f0b0a5e26345c5816f12b900760088f23002a002c7b080091d2a000c8c390ef003e046c2aa8f0b1ece14c47f28515157625e427f8984802b3d7c0088f231dc6005426d84d71ece15547b2401586523b8c0058f611ebe0074a3180150e3a30bc6028509004a3d9c28a8f0b00223c8c2008fb302f500967af800b1ec23b8c00e802528c5011624286db27e100960088f230aaa3d8c2058f64802b3d7c77180091d2a04040018c57020a53147b38f0b1eb6000400a401d80123a54080800300021ee47fa8c57020a53147b38f0b1eb6005604d88ae802300547ae8011004a2b9c00880791cae3d7c00e908b15750076005801d1ec100967b180ed00163d843e58fe6802b004403c8e571ec6002c7b08003009e12da008c0111ec603b40058f6108ee002474a8003080200547af80251eba01241cb804f090e37bc3e5842f0f5a51747b24025802a3d7c03c8e57078e3d8a00ac40100163d841cd80111ec603b423b84870f96005488583ea803b442ca3180158022002403f401180163d84008846f1ec500460088f67002a00747ad819d00223d947b3800b1ec2025c0048e95000200946f7803d01ca01b40284025803a3d6c7b38001004a0114026806d996e30ca022c0111eca3d9c0048e9500ca01a47718f5f06463d7425c8044809b3d9c242801d1eb606740058f61012e000438b877300f2395c04c804d015608cc06c827d05263d62028c06300a1005600a8f6280a34354a8d404580163d841cb80091d2a01241dd87a90f4a112c284818126123c2a012c0ed1ec500760008f6700f2395c04c88ae802b3d94200841708163d7463e8f5e80233d9c00a8011003a01e40128aba804f2bc40cf876a804b422c72b401d9ece3d8c00a8f5f0006002474a801d1bde00f4072807b0e0a1f3c0058f6108ea122200ec01d002200040464011802200760058462802310040058f61002a3d7c23a8069000210d47b180ed24060a644578f5b033a548c65b8f568017002474a80271e4601b47b180271e4600747b3847300223d7c076800b008a1edc243842f05ca37ba00ec0111ebe009c79180091d2a007408c4011804e3c8c7b180111eba0094785809303320144040809f000209a406c40878c0a085a028c40308e201a49dc40258002027c0128f6300223d742018471004e3c8c07680091d2a3d9c24381810f963c2c885805117d902067b180111eba100c23880271e4603b40048e95000611f42298f67090e) (ReplayFast.packedGroup 6 0x15e00c833f104a2c7a027c09f00ae156c2af804f12a6507404c85e70bd23a647488fec8133027c027941d0ab6480c02b80d4809f027c2af855b2406015c33680990bce4ef411486330ade4b1c242869f07ee18bc913949103ee013c86882d701c634f4a52813e8133027c2ad80570cda02cc9a28099294e1b2432e80670b42086c057409980ae027c0599345013203449f189d120fa1cac056409980ae02cc9a280d127c61b144e8809f0abe156c64392030cda08cc7fc8d8f04b6422c242862f115e0a1c75c85a101320c24058409986020262068c0b313a211ac1e9809f015902ce04f855b2406015c06880b308ce11ac59f847d0b32014c31980e305360cea059c0d100ae097405940d1813e156c02b866d294e1b2459f80670167429406e8632813f015c33680b3013e16642358bfd0d92161403380dc813f027c96386330aaa02cc33680e3205e168c85280d108d5038e12b806722dd027e059866d0aae1804319809f281e332c3648257280d0346857808308fe5292059c0b30bce41a431980fb0aaa19b4961865d0b4606e2067c67b0d022ee2059c0b322f202cc66180cf016603ec2a58385018a45ba067c0b3070a168432e916e8167015c3368835016606dc068808b019e038c5bc920323aa04040dd80ed0b1636640f285a108d6035c14381330cc6093490580b1003e2b348b68a6503f10406062945e81db02cc41a80d107a64d14836866d23aa480c0db808b00ae15f40dd858b042e1d64143850712ea39840a740d180ae19b41be8383294e45bc32e80830b42118423f8d2e819f4d1405980e3036e28cc02b80cf01a2035c1418c1d0a7628dc49889b913c215a4093821281a302cc02b934501c620d4317847f036e022c062934d015d033e06780d081c7480c55a40b3837203cc2359345016606e431980f30c3e20d402b859723ca400c16840b380ae4f8c0dc40578be232042b6862900ae02cc31986130b9a179c5c080e301da0f4c3ac859908ce1814082855729ee14e406d810b061204cc4c6810082172edc18481330629041605980ed0c6615b431483d325dd040674d8e9f04323a3a076c0570cda40742b685a117fa11aa071c0b30c66179c309856d0c2a18a4336901d0952154c2ab850707a6400c12e846a816702cc30980e28167015c35b866d1996185c817405780ae15b4336901d0166096c85280f50b420f5c05540b38c2e32040d180b301b1038e31889648167119c22d855b0c261c3a02bc56d00ae400c31486330bce02b6283855e80af18cc309855b0cda40742cc901708d6097402b870f015502661b2814515e502365198a1d07ce280a029c08d00a607ac059906b015a026444380288133023402986b903d602b48b7866d23aa02cc48485510a9e4c5c06e92330132463456390db17e903762cc85db102a11aa056cda10b32118a04cc1c915ed014e02980b300a61ae48b79345011a026418d80ad005214a432c86dd015d02b69a285270aa202ba04cc0530cda475404c8909015a4d1433691d50032242406e8a3313a2400c2d083b3139e28dc5018a110d5e15a415485370b8e287206ec66d23aa4b0c056cbf92535026602986b922de4d1404680990b0603741eb80e3015e154405640e380a603741eb858324061ae43369345011a114c0148887262e038c022851715a5038e159835f0d1e235456940dd80a6160c9019345011a118c2d0857108a600a444380dd01964f8c11594e481bb081494d40ad93324d0c2968529006e0c8490e409980a61ae49a2808d225e026405680dd267a02ba06ed3450cda149406e80cb1b31037635c81d10d1e02ba056c053268a023496f835f015d0266897866d1d2200a4443931725be0d7405640538d72026406e80e308ae00a44439317013a014c07682b325be0d740b680ac81db027401493170842349c31985c5165502964d281df1391014e04c80dd01c600a42a8808d0132037402980e30052115c443809d23aa029400c857f135214e42298a9f01a603b42f685e1020a04049f1850129ed04063568c93020104160d880e882031ff454989c1138a270c4e587e103c503b60148863110e02748ea93c9231a0ccc569929912ae1eda052c09901ba038c0148457110e02748ea808d13524c5c29c92df014a0cf41af846b01a60f142bf80ed0c660a2c1b892310da9034e9d68a3080a7026406e80e30052115c443808d153e040423580530c02157c2e18e3e80a70404046809901ba2a7c02980e30052115c44392df08d6114c102835f020a1bd44ab80d2820b1ae404c80dd01c6115c0148887262e0274029810108d603b41598e190bdd03b615986b90bda1a2c97c85e10af60084646845f0f31014e080809901ba038c0148457110e02748ea8445011a2a7c2358bf906662b4c15d83cd00ba014c07686011c7d03b6076810506023c1472981871d1d041605a85cd17f20414030916d15721a8416589cd13262722082c55515720412076cbf922da03b2080c09901ba038c0148457110e0294080809d23aa2fe49fc8332814b038c04c80dd0052115c443809d08a6023454f82b325be0d7c10293e3014a03d40ec8691191616c43194105938227946908a048203023404c80dd0e9a038c0148457110e02748ea8a9f17f22b4c0528055037203b617f82cb0dfe2472071c08d153e038a074c8531255))))) (q (q (q (ReplayFast.packedGroup 6 0x246c074860f0d861e040cd935d1239066e0b1819a829b1ab40ce8931009e24ac19c898f125206ac497860b0aca20640dc891d02c6247c0a689268373205c33f891f092a1aec82c892483570674498833928ed0676027892b00e200ac0ce89330d5a1de49808ae11052182c48d860d125e0ce45978924833b013c49580710c2624bc30586b5005631140e2891b133e53e20cdc567123d066628087bc8307186c69c40d5924e20ec0378611125a0f9c34081831256035443081ab0a0206645c2855716d2066a0c1c5e70ada0dda06ac83b0c22249c0c1806f125a1a04337857d0ac606e43be87770ffe0354307891b1b1e247ca218497033903562e885630afa1a0433793a924ee03a41d98d8f01aa247c5e3892883730b148a780e91b1e247a0dac007125106be9b98180835706ac8f68a5c835714e452e84c310761404029800700de25ec0848933109e24ba0cfc6cb0b4a0db40cf8a5d0a02155c0d1c19b0abd067e430819f07ce01bc076c5ed01d9067e1b686cb0d5a1a042d2819903364bcc2ab91ed00de139449287870c6a0ee4497860f2056246c29e819d895224a20cdc3af1b8e15542a994f716ee116c9f14199a77a157c2ad806f09ca140429c87cd1249060e41d806f18b229240918199030619ac496892b0d02158c0cd8d8f123e1acc155819d0f4e12443cc419d8ba2158c1f386810c7d066e41d8c5900de0f9c3aa9059033224ac2e8836d12360cec07481eb0c1e014c66e84c30a35060e0938921125a24ac17e83e70ba2060c3aa9325123603a4307936f26b906662f3885a8313272c0e68a0c8307049c48e41818c1e2a1a09ec657027905fe33b936682f7001c83240578bd6015a067c675019d05e68c081e682ef3f8c35b86b527c6432c83a416d8c160b9a0a7cd41211905363588774828b1a3c3bd413d8c9e0a1209cc2d716f9017e02f81f0817304bc24a816f0f0a4e5c76b406f92460534502813913ca01bc37989c080df053c4fb813d0a0204e44f281b1029a281433588950d161a8c0938efb13aa0acc0379091212e128c174820b076601742cb89fd0172363c64e8fb5140101be0a68a050272279409e812703623bec4ea82b313f219ac4fd85350a7a335c0b5806f1b1e26ac307814480df0534502813913ca049c0d88efb13aa01bc1d39371067a05b40cb414f829e27e20b6cbc902d9053e0948537027227940d8814d140a01bc8de820d0fba1e8c3a193ef06ea47041b98b59032e27544e0833d02d6090c0a7416da42e26aa09cc13d027227dc29b89f912460d0c8a489c102c6275209cc177027a41144e08923231e1ddc898877d0ffe013c3de89fd13fe158c0b68139193a25ec2c74139827a053450281390cd614ec108831123aa27520b6c04f13fa183c30589ab06aa280209cc14d027204f4502817f02da270417e892313ca049c0d88efb200a27520b6c04f13f205b40c089ff03b64d6c4fe89f702f225ec0bd4181827a05e43de417f809e07aa0b6ca050272076c0b685371382248c1a189f882db04bc162904f0f3e1dfc3a08537027a01bc17e892313ca06c45ac819706e64fbc703816b048a0cf44ea814fa43226aa09cc16d0272053a0b6c13d13ee25b409e89f713f205b42f089ff0b9a013c4fe81db138205e49ad817b8ac601bc3be87770ffe3fc42c884970766425c4fd417993ee05de280813c82db013c0f5813d02da281435294390d1627944e086f3124505b603085e724a104e629b812f027a076c3458139058a1a9c35289fd253a1df43bf84e50b9a1ffc3ed84bf09ba49e424889fb1402014c4a8414f9382076c09782a905861e0409e806f276227fc4fc8493089e051209ec13d14060534502816d1406053c501814d140a1de441489e500de2d4c4ea86bb066e013c4fe860d20b227da0b6c9ab009e27f45878070827b280c09e814f805601c40a2413d827a28140a6c04f00c104f609e8145809e27f209eca030ef220a4a5a89ab053e15f43198a9d0bde184450040258bba009209bc03f08822ada09ac02b0ef1048694e817a823b0bf41ac405780ae0fd208ccab31bc9045634485dd0742167a089cecf08363af2086cead0d423b2a02bc5e7054900262068e86800f1864a0e85510012528c089800700ae0b8c086865914c9015e00488550265001e2a88009267a33d400340098aa2015c99e91630d1e187c1ec8d670012231447381150226047468481790062046208ec551267a22d41ec8d670d1e044c35c947d07621944255801b061204649fa8877039e098436c41198612207a08ac057021a14148b181350cd61a3c35c804f12ee0f6407d80f30c6611ac3508c8d14c64fd401093a080af044c2a880570d0e014c171405780ae044c30980190aa20a241b1830310aa24244c690ef0231015e08986130032013c2a886dd022a1964325861f0c4214a4a3e8c97088a00a4a45816b01ee03cc9668303284618cc235833b0b9a2e74130806103b6457402b8993024e268208ac0fb0aa21b7432c827d0a5211fc08a411994fe39a208ad1630aa2325c5ab8b2d28f9044e8b18d16821702f451941059792065a080d0bf12c503b69de860125e5038e9b085ed15c61aa206ec5dd059903568e384a3203e016ca3f40d186120532059c35300e102c623586ab079d02be3428b46815b1d7c361409fa2e20c1204cc1511b91) (ReplayFast.packedGroup 6 0x13d48228c5926d636f464f860308363b2a0d5d19324ed068e1c38254805f0fec836802e827f500c8e884d082631aac60d826680ff3f7c2f6807f02621a9c32c806f01aa04fc27a84ef0992281a09fceaf23a2441203fce7b1fbe3f7482285ed00fe01bc8368a8c80ff341457f813f1a0201fc1c7413f9a0a2bfc1c841318d4e048c32c84cb025304bc1394109824e5352063c0c70672371c1d78a90818f04a419c86c51b8e03cc06380b1075e19bc89088c501f6140419b83390cde04c40848b6082631b145ea868708d60174098803127a634b452141298672371c07980c70162184c19c850121222d82079c3ab07ed031e0278339018e4adc18486ed00dd031e44180b1866e02c4063855501e6128c9ab8a65251600c4088901103dd031e05886c5067219bc0d181ab09a2132c32c8667094e155ca7b8b610252461c063813f036a1b6c6d941b58996129c8c3833905fe07e406a41ab8162013c41f41a38162410484b83d3107d02c619c83af1b8e0cdc05880f3228a4a2c4788555118a098482082310062224a0cccae31dfd03ce19c80f3045904a63d9819881e70ce438940b1992e51bc07d8c2c80db4f1c0038b90808f011c05881a2808f011c4f7806d0163030407940478c1603cc058804709ca02f49808ff3076613242528129129620e2094c61f23d2118a079c0b1008e02f45c5898b0d62013c3ab860b13e203cc33b84f7140d03ce4f8863b0cee52ec4c140b189ca03cc05e80b1000e04a2058c4e50d2625d4003862703561d5c1e585df016106ae3578047023904a627284a3212e42a4a5883b300da20e4a5085be81e7262c4f790a900db035427889f8808f011c5b9804700da14d427684f1018225e2036c04700da13e4094406d818227e2023c4e50d26001c07980471536425c5bf806d035613b41e98bae83570f4c4fe406d80e2139434980f3008e2a6c84b83b32082048c36080bd0ce604d441487fb0b1a1914871404781e613940d580470ce601b41d990970c49011e00384e5017a1a4c0238a82835703cc0d1c04f16c503ce27290a901e613a40038a1301e6068c27481ab09ca06d40278575172d06d636084e50ad2155c3ab8539107a111484a41ab809e2e620d1c0f309d201c45078135105202f448140f3800e1b0427280bd2152013c411807101e619cc09a8829101e068c25a806d0766118c2ba844523862e1a0d1c537171103ce29b8b8c806b128c80f84610a5d00ce01980350dae156a01ac0330d0e1a3c182864b1156100435a80350d92067436b8b9d08d62ff45988db11d5a3a3c4338eb0806b00cc32580070d6a1b2430f86330c264b1c1c28afa80671ad401a86530cca006c15388ab000e4d8430f920312ee032c4a080f30d3a068c0d591570abe30ac3098a530b9a10cc23180b9088a47a437f803306120c148f081b51416288465e89da836b48bc41481b5144626d44448a0c836b06d44c991d30afd06d643583f3146d03ce30f920312ee001c0794035800e00d4901861f12ee06d4079c55b0c2603ca0dad20312ee1b1c00386b50346157c3098a530866482423141ab8c3e480c4bb9361000e2634598834f23ba00ac33a81a322ae1a54309882923ca40fc07a8a9c83471a740038555033f184c43e40358d6a1b2430f9203000e25dc30980350ab603ce07991e4806b4d84901819f12ee22ac0038a53167e10cc231861f2406001c06580f30c26156c8f486db093600d401994fb061208249c58b30833f001c2af920312ee06dc30987b0833b1aac07b819b8a9611aa0ccc0f729ed053e1dc8592829b183c3a541098a02042208ac50123da1ef40d1402d80561a5a012c56b0bba18b439180250b3e04540168206802f005c26841298a6a264208ec60b154103f6094827281ab03540a7893281ab02e4027892b029a035441d8199125e01bc49685d10a02155c48185391fd102e605c8a5d023a1394498814f12663f0c41487fb104e19cc05c804f125613fc03785d501fa24bc2b2914b076651042618053123d03f60a780fd1265053e003814e823b24c405c86c1009e24ac08e892d1df20ecc0cd814d94ba02e208ec9310172013c495814d125e02f408e89330ce643fc1d98a5d033702e484b84c2823b013c4958931017a24bc08e8047029f130c05c411d823a02e20a6c0fd0c4624ca08ec9250a6606d207ec931009e24ac55480b9126203f44928cfd098503f605c84af14b902e607e80b91262013c4958071005652d448d811d123e1aec19b905929f204cca7d8d8e823b02e4498804f125601c401580fd0d660aac08e829d257640e41d984e502461344a7c411d9242013c495860b125e1844309892d0b9e24ca05cc0fd1242013c495866b017224cc356811d1b1e247c3af86c30c1624bc308892d033e249a08ec0b912661ab4027892b123603a430789550a36206448e85cd20461a2c77f94f9058902e600389290d0e19ac08e8d8f123e02e45358924823b013c0f580e9124e1a1c495861926c224b4880806f18b22c042e48ab90a02249207ec04f125621840ce8931029a24cc35a8687029e246c19c811d131e416448e8929124a03f405c860b123e0cc449740fd8d6203f20a7c19d1262053449986870336247c335823306ae0cd49bf862100a6184c0a78c188337013c49581df0c1e159a0a6c6ad033a24c4027892b029a)) (q (ReplayFast.packedGroup 6 0x45e047805b044e00dc82780f50cde0c84193811702da12ec0a38bac82db05141b680290d260c1a0a3c0290da61e2c015868f034652d443f4121810e413c1608123099e0f2405d8827024202540488e59028a0db48b580288243016c014808f0126025c04a84611a4a3c443048f71241615842b9812b1e4e22b41fd81170cea3dbc3a68ee70dde37c426c848e81eb199c15382c1024628b412588f48177051404388330f46413c02d808f044215dc138805b011e02ec07a81db057e0a9c0908ffe81eb09940ed82c5024605e2043c1471131016e0b68029017a021c02d8d54810f03d4414808681eb1b4c3c5816d005202f4049809701ea52d402988c3121e363c6a3866f11f905b60b6804f122905b601480bd02da016e408864d00b505b6014814506da00640b68193115a065431b8645005a20a4827878b0da6068c9a39344834705140498097012a24649ec88d700a624348188904832b025c04a85fe82db013c0b64193812e025480a416d8c3222b40438829101e025c04a9015122905160a2802902da0606027802900e222a20b6c135117600a401581450c26186402391d3115905160a2888e828f1cec0da4145828a20a419a86bb0e76024c048905902d9051644588290f164aca08ac78b2566222a07ad2b311b1021e01480bd00b7011c34d4029805206dc4474029805203d443f4029805206c442f4029916e024c04880290326063c29a85370246228c848889880531cf48118029110a463c42f4029809e00a40ef88a88053024c048804f005218440d181b1024e07b2014c0f503d622dc345866b0126025c048809500b6394472a8e41010e181450f802880b703d40f588b70d1606dc0498097028a0454783805b0e2653a442f411581ea1d3408a4145a6c222da08ac091012a118484380a510ca27f4093824681eb045407a81450a6a14dc47c4145916e03d428085570a72045433581451b1e14d44694145916e024c04b92b303021e4409187ef0f321244290814681eb22dc08a866b0126025c07a85011b1e155c29c81450fe214744698181028f049c4364145916e19ac6c781b70e861e4c0dc8093012206fa07ac093012e071439e8739204640d489881c1116e065408a866b037623e4959812f11a6460c19b88c906c21e2498d835f0ab24cf415981450a4a03d466f8146838b07140db80930122302446f41c5812602440c981b5036221a20e0cd470a3e125c47b4195832a06dc47181151222024c04b80911216125c3f581b110f1065608a88a3116e06ec0db8093012e06546288337038223843c887ef2061065629a8093012206543f88743037f064c0d880d4832b22dc04980971a8e40c428e853923da23da08ac007032a04540df88da832b22dc0ca9091024606020cac007022a024c0488901129a4aca08ac4a9116207140df86cb0d5a22dc0db809301224acc02788d70c16065408a88d0838b06fc04b80950f1e1e4440587411aaa405445681c5009e235a0e2c8b70d12024c0488c09038a23ec2f08efe838b22dc04980952922076c0e941c1836e06e20dfc337116e06ec62841bd9efa3cac1b78f7481eb1a2c18940f1811e03641638093012a2f4478788c501e203d416d82d9106d06e695988cc836f22dc0db81b88377423c10141b9916e00bc28081b910d222fc093818111a21aec99241b9805e14040498091012a08cc0db88690266049c002824703021d3447d88d11b5e2cd20dbc02f09ca06da0d1c873034621c20dbc537036a1cf481187d7025e4b020dac093012230220d1c091012a35543b18a5083031e34959416d981222620a1c071005652d2074ce9f1dd2054c6f940df96ce296206ed33f03dd02962d58a8108361c5203fc0fd01d1015e6268c4f0d9100be02b80d5034600bc277839900dd00be0d1802f067201fc82c865f0ed241bc8e8407f834641140c081a3005e0ce406a805700fe050c0db407f8346035402b81271cde050403f8a251d161aac00280df09a101fe03f9045034603540939041138e00bc119836d035a0df41c390571d6e3a94137834d23221dc4147402f8346035402b9045014a06040da812702da037451a89cb00de00bc76141b5a08a015c0d180a5030203540a181b4836f320c82c41b5824e39ba0c0d2010995029606a8057014a050c7428290814b41140d18b19103a32ec09189a51392029430782c50efa1ffc0da89131396060485e83b30b9a110c3ca8bde836b01fc822812301aa068c3f68b19103a32ec05282c50efa1ffc4d289c90c1e01bc8e893a91dc2272c1c186890d46173493c8b2f1399068e8228057034606dc09980d501fa316c99281b50a6e46f48a487dd137a1e0419a82c522de02920dac0d5028606d20dbc0d501fa04cc53d81b5a27239ba0d1c0d501fa04cc02b90450cd613bc275806f14f6270c2f291830d0a0aa450687770f060b4c81b833d0346284c1a491d513ad068e4e180d514f6001c9658a09092e1f7c34285392272138c61d85a91fe105b60f58e6f1d26050c052405780fe03540b68a0700ae13d44fc81a32779015e02b8a1702da04cc06a8a07025a316c99281eb135e077c749405782da04cc06a8a07025a015c0da416d82da20ec4fc416d836e285c82289c50f7a286434180d5024e460c3be87ff0eee0aa445085d102da2e1450d41b78bce27720dac0d500de) (q (ReplayFast.packedGroup 6 0x104c2838d9281572fa42314057a4060394325865300ae330c1c3837f03460bcc17a8279230e00c4a86405780ae027e337813301aa03f45e980f90d56066a02bc09f01aa19bc09986c70cd602ac61f805702ae0c1416e8c38815719b4335866f1662054c0ae81991965027e06a80730cde04cc055864b0ca619ac37f809f061102ae0728b9f0cd6461c07d801f0612096415180ab08d503ee65986c717e606dc0ae918b00ad039633580e522f206fc0de40e5837a03ec0728d6104a202f2072c1bd0cd60c140158cc5037219ac184837b1ad60c14163866d0d8e0b748c3918b1a1e007c94e84e704ea403c6768c1301ca0c3a0dccc89037203520dfcd610056068a0dec66b0cda19bc12c81eb0afe04cc4c68c4281f70a8c07d80f901aa06ee335830919664e8c0ae81b7231653ea0dbc1b718e106e6363815702a2304c80684e6834719b4363866b0cde04cc0d141b797e6055c65941a39662015a007c00f1a91066616e8c62822342640884179833216ea06cc127233502be3af885080db2d5457e817880c31a842da915c804f001c01481b9005600b4414804f004e184c030821d00da1fda030ca79296a2232013c1b9004e00ac0704029a406188430f8613000e00a406c40138c26004c90186d70345004e343868f037a1a34519804f036e001c5df8ba9037619c432580131b1e2cec0978061261a2734552860b227d018656e8bb1015e2eea009c6870d1a1a3c0dd8007037a2ea40278a33036e2efc3388a8f002601840df83b90ba2426c15489cd15a21b8456a41bf95ba2ec45dd82a90a66357c49840138d0e1a3c0de8007009e06ec3658401012214cc0098add17620d0c49840138d0e1a343478007037a2ea40278a33036e2efc00989cd176a203454a40138376001c3658401012214cc343868f037a2ea4027868d146606dc0df83b3002506fe23186b50c961b2419d86d70bf9004e305887d09ca29f425e85cd00261f620dec033003106ee027868714221a3c0388a0a837300cc16f41b78ac615a45e240b7816e1d9a026cf3b009a38ec72d41958d6251d206fc8b3005900ce02786130c3200cc0ca80de836b480c0d1cab50ab500de01b86ec832b18642234193a31e2a8a0c0d0fb21a62a8a04cc0d5013201ba0bccec11b6e1094763416d8ece01ba0a6c2a1298d052e8458988828f0a0c23f8a3e81ef09b407b4097800e025a064c1df019105163058e4681bf187c90188ea8133037c55f8ad7084a103404c8db6826b104c037406780ce4d32016c13500561a6c01686750cee1de40238611176504d601686750cee186450c40278c26011a002c005004d00e60028038825700140a54121800a42d208bc0051035045600287be8223001438b410f800a1b9207fc005210103de002908281eb1bfc49840f1915e156a064c60f0a3503063658091018224a42778a1481831b2c04884010c32025c7e580c1220215f40f580f101923d42078c0970afa1b2c07881eb1f96024420086190182440435080c91e8903c604b8fcb0d96024406085d10c3215f40f5840122023d4c064c3e71429030630c8a2281771a040a640b78d42212204bc61f0d3a184c01492032862036204ac501005d02460488a2881272854504892922922762048c04f00c2013c30c8613006700cc0608132811f01c451040878c2602f2035c12d0bf1016e302846480ab015411d823f1a2501566668237199d013679d83ef04763cfa01bc08b01ee422c8e88e3d1d6500a605391e48027202c4ac400d8162156a002c029000a20a40c0802d0cee227a002c087000a016c00680130c2222b2009c04f0052023c33a86970b9a174c37889fc801b016c0148071026a00b430986771215001608a80bb010e001400683d303d50036043904f000a076c1628123057e191c80f88a30da6024c04b8d8a800b021c02d80bb209e00141ea80ff2632004c22d86d30eca024c04b8091012a0032009d04f07aa4c6436987650126025c048809508d2015480f800d801a29446c588c0801b024c04b8d8b12190016043805b000a11641e18462800b023c827808701ea02ec02d80970122045c026800d0026001415e86051ca9004e047805b009a089c0098093012e051c2308e7d057a3c1a006c08f00b603d40268227006e0aa400680b70126025c0918111021e0b1407888810e9a32d40908f0301923754789815700d50486302805a81e3023c02d8227006e04443028a4a809b0aa4322805b011e04840b680f117a204440958037200601340a2416d80b6023c0498097012a3c443048111025503c602d808f08aa118407f8145009a00dc08880ab0666032c078414582da00a2090c2a90c8a00a4047872b024205142308013009a05b603888ca828b025c04a8f3d057a3a72090c091012a394415e8004809b00a4015805b057207640fa804d1159045e0148087104e3efc41788090da61e2c827805b011e0b04091872b022e217411382b903ea048401581d9115a19d45ae86130345048602d8145005201c446593150c26246208bc087209e051401482c102461cac05d836d0d26133c090811708c20c240b64147828e016a0b6c1450126025c78a920b064e47bc0de411780b6024c04881171c8a051e1908b2e822f023c02d8227006e413c0a280290582048c07a866f0d6e0db43498117198e292c30382e1060d) (ReplayFast.packedGroup 6 0x1a4c01c861301a100e600780711391003e163800f00e225bc163800f00e22cf482989e7003219e43c088330c26131434c84ed00dd003e00782c705bd003e1638071001e00ec2d2803d1052413c01c403d8cf2256c34b403b801e0b1c00c803b0c220b1c0388087178500ee16380190c260b1c33c80710d2e20a4827800f0073463c4d1403185164712007c345108217341a286790091000e001819d001e3164001400f8abe000c21c80aa800b105c0374003800600c4328800f0a5e001436d8fd8800b00e400780570cd61b1c1c68d5327460c240318d571a623524659846f000900e63288003001e14bc01884850aa61884548400f8076001c01d80650072193c325809f137e00c4007845b0089003e001805700ca00e4327864b013e26fc0a3809d0076111431985cd006219b4363865128fe003c2aa843d076611841e682632312012c4d98e4d136d003e04f806500ae192c32986c7071a21640dd82f3001d00ee0188fd9088a00c402b84850c661734001866d0ca61b1c335866f004e184c36d91e9065a05f493d825f145e28dc2bf8992800700c404d80030a4e3f64309932712ed000e23180030156015404f83b30006084403280390c9e192c4df80310cde1734242803d00ae019405a85cd013e00e420080310a7200ec69b8cff19b609b401f923f0466010201dc05700ca184c2f88031000632dc1418485016a53442198b7500ca100401880d300760e6c03e403b807600fc60f407d88ea01f437d87a50e1e142422840d3813e019420080571a76340c6708c3104da00fc11f923e816b000c04d803900ca10045ff8c0308ea0e6c05a85f104a2036c8968c06816b027c5f3803917fe0844032864f0c9626fc018866b0cde02d423183b3090a00f628b8027007901568bf8466807b19b43358a3712e228ba001c03100ca00e4327864b013e26fc33686530d8e19ac3288609008a0cac0018bff17ce02d406980310a72015c3638be304be0102001c6c700ca00e4327864b013e26fc0188609008a14e402b86330b9a038412f80030082333a001c6c70ca60cac01e800301c900f601e803f19ea310a001c26d00ae1b1c12f809f00ca18cc2e694d102d600e4327864b137e100401885390cda19ac337807d0df6431402080550005039604f8065080233ec677826f199200fc11a923e81c31b1c329832b0cda1944069d29d29ae378205ac5a70215027e01c8065080200c429c80570d8e18cc2e685e3164a349c897825f00822f8c6728ccf19b63d046668cd300c611c413582dd05b2319c66a81a702410106336866b0cde010201cc065006214e402b866d0d8e19ac3378039015617342f1809f164a44bc5f1825f008315fc0138040813f0194055842d0abe027c0188481016a0a24462846a816b019405585e30c96194c05a82fb05f253d205ac03900ae1b1c335838929e502ae02b8632813f019402b84290c6501065db80d28073019402b8633085210b42f1809f0cda03ec6be948b02fa015ca6880650802010403e87050f9e02ac2af81ad016a00e492e8d7080730194200805729a201f438287cf0df6431431985cd0cda19ac070925d1a0e339463f826d07a2553c09b815b007208cc6c1857e816b31ec0ad80d4815701942008d9324ba363204fc0570c660be407d4065813e02ac03780650826108c6bc409f815601bc03280570c6602d4a644065815601bc02b8633180e102c20b8bff016a2fea01cc0e7155500c602b809f29a2018c072840100ca19ac2ad803118e231b463f8c85061211cc1be848d18ea1f1c1378038806319bc02b86330bc6100433691392316461c1638031253a4e8406a80fd00ae310c6258137188d027e02b863301ca10040328fef17de301c6078bd91816027c239842d17fe01a48778bf317ba44f424681a517ee1f1c137811481cb3fbc055c0570c6619ac33785b5015601bc335866f0a0e3182070c0571a7e2fbc13f8d3a80cb3fbc02b86330b9a019433580e480cb015c319866d01c205f407d81eb04662c940328d95181e350c6c08d0b04da103c238946c80cb01940d484db01f103ee2418c6e81f3015c6bc8d3719fe027c239826d01fd03867f780f90276015c31985cd0cda19ac07085ef080203ec0a98a330d02158c0ab8613146e240c4038b5d0b5a0fa426d8d951a8633a413681df28d9055e335813b01c228cc02b86330cda17bc3638a3b02ae366c67484330afe118c0a3825e82af1ab4340866f0cd6284424980570c66173426d853d174e289c155805313c1054e02b86330b9a04ec07080fb0cde009c4cb8695105e20240a98a0d1426158c7e784db0b59054e02b86330b9a19bc013813b01c2265c34a88290faa46f406a40fb8cda19ac3378a2f141628ac5af80270d2a28c4414882f1f9e202426d85ad01aa191453040e180ae18cc2e6866d0cd619bc30886190bc616dc03780fb145e038450540fb8cd619bc07d8a11146e14dc32140fb8c96194c337807105f60cf47948a1302fe28e207cc66b1fde015c31985cd01cb19bc50e80e1140d027e02b94d101de2fba02ac027225207ec6bb90510385012e02b8055184e307c11a8c22808301045fd804b17c5015e02b809e8157141c605405780ae03943db80ab1289039602b806f01ca35e421286311b09039602b806f0cd619bc20780e48083010401f8cd881cb)))) (q (q (ReplayFast.packedGroup 6 0x2ac35080010a0a01bc2808097185600942f08c86804b07ac099811900fe457200ec0ab0a0204cc000850500de30ac00e92ad025201b200ec133025201e2000c0ab00021a1c282806f0a02025c02684cd003a1be41f881b5278a0bfc2da806100fe046200ec6870dba1ad400e837922dd007605585010d0e000400e804d0a0a41b4266806f0d6a4f1417f859700ae04a48ae401d81561404282802500390136055850500de013435085b510924adc2ad404d80021a1c36e92511d7e4f12000c6870dba02ac282806f016a0134350800111d202da000c687015600043328505267a140435a804f14c601740bd80590762119a026c001286202ac28080070d0e1ad492885b1027a024c8c5805f0b2e013202fc0010cca02ac28085050d0e0bdc315918b14c60132000c0ab0a0a1a1c36e80b5267a50c42808097000e1ad404e805700c6024492882c700de133402f8631295a25f408c809305ee000487480d5056a07fc074847301de09b40888ab6812716dc04940918d420b5401a80910942167453140638d6a1a1c05585050a02015c36e80b500de001c05b80bd009a0b5401a9075003e12b2026c0ab0a0a01bc34386dd016a02dc8458097267a140435a9251147a402c8398063009a356a031c82b0f76018a05ec0ab0a0a01bc34386dd016a29cc05b40b58d0e1ad42da932d24a20b54022405780de4c4c02b932d27aa523405b40ab812e001c0cf40a39ba61454702409f82e610f4037409d8d0e1ad400d4079813a432403c8dba813b044c6e0409b83be06ba001c0030f39024e00189408123000c1d2408f80062272043c003051901f600194a68037000c00d407b8006508a03bc00305dd01d60018e1880c7000c0f9405d8006323202bc00327a5015600189608093000c7fc404580060eb2020c0030d9100d600186688067000c80e4019804e00b4419869312ba25ac3af8626801f00cc00c800f155d006601980190c2600cc0078033006a00640378adf148e010456584ed222e209c3ef80530012411c3088ad880832a8c031850e806b00cc037800f15be00d45518b5300c63f0a01ac003066e407400c403380de00d4038897f00660114414904f23ba51e4024403580e201bc2df803500e200cc02b4035800600d4004807100aa3f0c4148827209e1e2c3ef805d26b601d48ea804109c214f40804041950a01045844075806a3f0c4148073832a0022032c00323a901768278071000647544af9332808b3f0c766403580e2014c0228829209e4ccc091807100a60114414904f00e600cc01a895f0692017201ac053008a20a4038806500ea05ac01a404580e201bc2df80331842011434a4075a09e1e2ca2680738326035201ac4a3099614ac01a85550ded019600184a3099601c4029806f0b7e1ae401980650a5600d42aa81c70e910196610816b0d3220a4827878b0302513415e8b1b01aa2a8c05f8b0880c713b4565405795be22444d1405580e200cc02a80bd00ae2b7c154867921c6017609389a280af015405e8057007a047a02bc00300aa0ce4a5380091ff2012c03880bd154605bc6d793d103b6052a02ac003030901268c18ac0808b1a4c05e8611009e137a021c84900dd010611e8310807f0ee4037400981aa00fc00480910d9601bc41684c5141100fe004806f008200fc071404180060024048803f168a06c40938efb162e363c0278bbb0012024436586ad00de2a2c03d8857172500260048a27024e083c27c8041008a06c497e87a122e61a64448942b285209bc414882710620ab4157873b0fbe1ca40b3816902ca010c03a8077034e063c0ba87310e6a1ccc876810f0696045c0a483df06a2150c9354045807e013c5a14041800613e41078127007e01c42ea802d1a8a20a441887fb0e76413c29192730e520494a5781e1002e06c45758d8f14bd005e0b3816902ca01dc00b810f076e1b040cb81910146068410a8706802f1c2c3988239031e06840ba4009808a005c3cc84a7009e461c01f801708020114004813f144a371c2ab80490aa5005e00b8a290182013c51040178d96013c02081b1024e3bec4ec803f008a05e42e681270012005c02e894e802f288400b83b3009616544d84045809e282451084f5029e31947e5804b13b1002601f8009036227aa004ca150a021394004806300ea01dc093803f13d601145b98a09061646ec6af806b0c72124c3e987dd0c8a0ab415787270f3e1f843a1816516b205040ba87310e6e1ccc087879b07be0ed41cf944b08ee152408b834706e50026001803f0a0204cc09380550d3e1a84272840102d21c9c82782c1054e00243888da91b8e0fb4036400988024adc8338e8d00123a2202ac4011d06371c02a8db10f6602147ce8a3c80ab1004039910318d24572024c0c1144101064f5803f80820124513803f006628a402789b1161e2882020c0410097000c6c740418096019c0248a27006628a401f802b162201048ac404b80060ce480e804b0a7201245138033145219cc01f802d10520a7c2ab8a9d09ca2c54a15899c809700fc0248a27005600cc5db8a28809300fc017850102c601165b98092807f013c047803e8083049c4cd403f944e00bc280803b00de139401f8ac917060aa4027860307722e9201fc0d5008200fc4e34041805e1404504403f8a6e0d0a01ec12701a900ee282802e8073) (q (ReplayFast.packedGroup 6 0x44e41828c59151a21242fa80bd22ba02c43ac818d1489001e29a800900fa15f402d87d1001a305c25192c907ee01340378c59000e0cec18480b1151a1264424818b0bea4572003c05b0fa2316425186b9000e015406e800d182e4b241fb914500de012405a829b014a18cc1ea871900e9013630880078052003402d87d100de001c05b86c1019e013c0078079009a017c05d8052809b02dc02685390fa201bc2e886cf10961fec481805924ed013625187d100de17446cb928b1fc2111467a8019073a133a006c5350099001e0258079016e001c02d80cf0fa22084254800d0156006403780b7009e003c8c686310e9e2a74403400d89520064410800700b602dc027807d001e463400686310a722a747f4405b8a6e009202cc449003100a6014800100560004027800f0c26006402c803183be182c7da935507661df423587ff0a7e028493c8031049101660008041824e02e2009c29f1c9e004c02480412182029c05480f106fa0214062404180921adc19c807d0066469c041847f1a5e024c09986cd0e2100ce0098041052e002419c829f06da08cc82c803310ea040c847805b07163f6484580c50a821e5c89e837d05b2401c57c805880b7020c23f884723d50106009829f00ce24fc31982890bde1864032836a8027004c00c80411c9e0942020c0130032019c86c80a701b6016a009c067001e0ce414f86330b9a004c86c80810299004e00984850ab6004c14f847f01be0df419c81310081037e041804881b70f3432440138fa2036c2f88e4f01be0a0c28b82ed0026293206fc06701b6393c2f8835b0a7605f48f580488103084404040db8bc650e2069c7d1004903461a088b901710306027800f801e28ba05fc00f109902f600780f4811b003c04640b7801e28ca05ac00f0afd02ce007843a8157003c2a6409d801e2a3a04bc00f1c21024e007898c8123003c59c4089801e2f3a03fc00f15a101ee0078b0c80e3003c577406d801e28ea031c00f14cd017e0078a9880bb003c5a84057801e2c8a029c00f1771011e0078ba2807b003c5824039801e278201bc00f151100b60078a1c8057003c4dc4027801e27ca012c00f142100762e8806e8033003c51b401789460022008c6bb056600d2007c04f001e004400b801900ca276a00cc02d1052413c0088018802f0044007802d1052413c00b89db0033453c093892a802f00444f6800f005a20a439d804b0072014c4d98009129214d402b892a801f0044349804f001e27243e88a0b164e02e2008c05d00960044038802d1052203c01587fb0bed004600e8071005a20a435f8011004e01c40168829209e005c8a7812300ba00ac3fd878b0022007436080370d72209c7df8519004a1a3c3488bcb00c601245a64017806e0174038802b005a20a43fd904f0022007436088ef03ba078435c801900de20c4394873b0466259c092804716160124576801709e62c7200bc5090d22009409180d50362005a00ec03d003a0044038802d1052413c585914f024e265201ec071005a041c414401d80e200b441487d5003201bc7e480370d7200448278833005601742be806d00be4c0408e803d003a048c8a78c52807b2c0c3af804913cd0076008806d00be047400c806f09da00dc038802d1052413c015805d203e0ecca69803d229e035414b801d15d901b6038802d10521f5400c806f1f9213b401b80110ff600ac35e9259166624f434781230049017e01b801100e200b4414805f0fee182c0038b2080bf01c40168829028a00dc0038011147100de008801900de01c40168829209e209c0048973006e43ec03c806d00be16049bd406d80f200dc038802d1052413c8a78127002205144ca4037802225cc03c89df0c16037c038401180fe00dc00c806f00ba01c42be86930266012c308807b18b20044318910100d900de349807f06120064038802b0afa211c03d808900de18c401b40898c220fea03fc01900ba15f4349829f00f7220c31940278c1a283a00cc07b0d6e1f44038802d10521f54827805d009612a40248009003200448a784dd13ad004601389691a2a0044624407b8fa201c401688290ff620bc015805d0d260f94025807f061202248a58a9d0766403c03d8041818a0102044d04f207e453c4ef407f87ca1f440998049053e2bd40bb893a80f711ac12d8a9c80bb050c02e40798a6a002202ec07900ba01c40168829209e01ec43590fb24e6295c96e86e880f70174038802d1052413c05989a7007a453a03cc071005a20a42b2860b101e2a7431889588007197c00140738a520022031d40924c605ac29c850d00c34a2c004405f8cee2f1a012c4a3228a407c516824b076623fc012858c80bb0174038802d10660cec02f807b0c16183c2be80330c7a2a5c3af8a5680bf017419d8071005a20a403e807280bb15f401c805300be01740048071005a20a40ca87d1279a01c401680631286018449c40638d8200b4414812724e600744f4806114d1007601688330f4620a439d802b003901864138fbf26ed017e0298071005a20a4307807280bb01c401688290056014c291800900e200b441987a310521f54827873b005629dc6ad8a7909ba24dc4f382c5003b08bc0d8801d06e9016638f86eb0e5e1c8404480eb01ed015e0d88127020901360298008804b1584174401d86de34ca000c04f003a) (ReplayFast.packedGroup 6 0x57c7768041a3163ab201dc007007600e4281804101d204cc75640418d56462c8778104807700e48e890751d5a007c8c380e88073001c95b80378a0a001c7c98a4f006e3ab43f68eed02b2056c6fd915b1e5900de0af816102aa3cb46fd81711dd900c618b8006805b013c51880d5002a001c45e802d277a371c1d788f104a900b60178a13007e0204016402f800e1404006402d81860c644f1804b2759003600380150aae157c3de94f7005e0032000c0070002284c00a89e7005a1bcc06a402d938600544f3802914261ab4027802d0252035464789d70096282c01c93c3233500be00380151b8e0ebc000806500b22dda016c0d5009e0054003812713ce06c429a805500021a2c5058a13113603b477d89d70566012c04789ad00b200c45074027809e282a00ac007005e0054350802d006d00560138129000e00ec00380150082009c099802b005e139401180f11b62011c75580f700ce062200ac007004e04cc0159245002a008c6d88ead008e00ca00ac015000d011e0058ea9017a3ab2020c0270082281a011d403011641d47548ead019a008c07083f91d5501060158a19000e00ec06a8027025204cc015804f00823ab44d78a1701ea026a020c027026604a46278048807326b43078a0a806f03bc62840339b620304755402d804e1aec02a8133005a36bc388816f189100b6003802f005a10d4652402d800e1b1435a86bb248a00cc0138133005900ce46e808b256e30f2016c02702521c42015d3b1000d009e04a8006804b1b7c3a880a50ec1006600c8025004e00ac04181011bad00ae7cf85151e35009e05d80a50145009601280bb014a382a012ce1b01063e9200cc0eb0caa02f408340178bc2001a009c7bd000d003e2f68007809e001c009804b001e009400b8847061202e401287d10032416409380c70abe156c63c8eab1f12131c235908b022100664e98d50801f004c02640078026001c01287d1002e00a405c80270112027400c800f00c600dc05f87f726e201d481c87e116b249ac1d18060801f009c04e8029011202e4003800f03be036200cc029004e006405c800f00be049c0184027817200943e880170052004c40280f300560174029805f00ea06c401386b11afe32e42aa804680571ab401380370d5a009c0098063017202fc0d88007004a1f4400b800f0cfa184405b84df0ac600ac40385ac80571cec36981970142119c22292ff00b1009e308800f03be183c00380250fa2137c28d40178052005c01287d10d5a022430880aa802f009c00b80250fa2001c00780c9006e019c05b8611013a02d428d4027802e00943e884df0b9a001c0078da10c2211148f88018802f00a4009804b002e02cc014806d0b9a00b433e80130c660a2c97a8026802f012c01287d1000e01a4019802b00f6019c0718017016d00ae01480330082012c04b8007001e015c01c875f00561b0a02bc013004a1f4405b8067015e27a2020c02900d900e600980268067004c014804b0165005e014804b00ae01ec119800f002e00ac99540178052015c012807b0cfa004c0388097001e00cc0238017003211143059337257e127c7ea83a703ba15140d940338052015c03d867d001e14e424f802b8c1603f2009c041002600cc00c8039005500ce30880328073013c01c404780b2005a019c04f0065005e00b807280670094257803301a6137a019c047004a00cc0874047808e009401987d1016e003c2b180b50b1e200c3c081eb0bde02dc8808f5300ce4d6c03f4047804a00cc0f580b5016e003c2b1808d06a6011c2f784df15d23d4c05c8067006e049c3079194811b0094019809d016a02dc01480cf001e011c26f808d1681011e3e88024807300c400740258072004c014806d0d5a00940278041016a03ea01ec2af025500e601c8025007a018c0258071012203e201ec039046600a402e86ad004a001c048804f016a466a01cc039009e02d40038093004a042c8cd4039800e00a4012804b012e00e402380ad007900e60258025007204bc07c402580520094027810e804b012c01c8013009e003c30580190d7a184405b802500a6044c0234025804a03444f44025809e003c35e802502270aac2498897285901860b5853900c104460888df701823e0a088c0e1017a37e2087c00f0c1e00aa085c0290d5a01b2083cf1f1f6214547d740b19b763b3c0588ec0820b397c78b81871d59040e7768f9302b605646fd91251e59040670a85151c3503fe03c8df881b73e146fd80db1f1103f63088018813704b404d40e781ce3e4207dc007233503e6003913e81e303c475940f79b62036c75540f581c202f47558a551b6103c60788ea920da3aac06f8eac81e3029475640ef805e1a841c04041808204a2075ce1f16523762020c095008103a677681511e59039e7ca85151e2d039604a817880df0f8403740e387c601ba070c40300dd037e206806e81bb102c03740db881201ba060c40f00dd02f620d806e8177109403740b1882a01ba054c41d00dd029e208806e814b10640374085880e01ba041c41f00dd020627a806e80fb10140374079884601ba03ac4ef00dd019e1f3806e80cb14242a940098a56002202dc52d0011016622d800880ab1ae4004404d805240ea006c02927c5001e0608535001201f42be805b0fa2003460b84a325920fdc026806f000e))) (q (ReplayFast.packedGroup 5 0x49dc40087db003e191c260402389ca0164040401b81aa0054014802d00360174096867b0ac6007401f808124861f643e987ff10123efc2c885ad0b5e07840378ac3007a1b4200fc03f0982007c5614021809a323c4ed4001805e000200fc6c1096612c40d582c080370b1c00740038272000a00cc04100050056029800e800f005c0034005887e0012003c013000e060c009805100c2001c3db92b70aaa009400c8cf100c2017c15980452659001e0288061000e4adc0998129002300e400880df017636da008cdc101823b1a007c03700050026001802901aa00240948233026601d4027805d03d6000401680810d5a14dc0d8800f05160044120823f1fb500460018e93008218ca007c53703620dd4035879e8013002406a400b801e000a004c0030252012c11980370a6e0194040804f00c601cc96940058006027c020816c800700a400280550056007c00180430016000c00280550056007c02783f10011002e00580710251000e00280550056007c06283fd07f62114008807700050046005800500aa00ac00f80c500a60ff401080868007002c02980030022005400d82f08007000c00540218566002c06b801500d9007e0058053011641d40658021003e08248c3804927e9006600c805a801700ac002803b0252001401d813300aa008c002803b0266002c753802900aa01a41fe80088017001401d813300aa00a400580f1004636c40238029000a00ec005813300aa008c004c0330011002e68a8109068a019a002c03114b6004c02b8009000a01ec00580ff1f15001603e800500f237da03ecf87017a37f203dc0dd018237f2024c2f105660122007c00f00ea0182003c0e5000d005600a8ba080eb00545714073802a229a038c96d000d01b60f4800680d300545a44067802a25a2032d3c1000d018e00a89a880c351c4003405f800e00549e2405da6c2001a02cd02d000d015e7ef800680ab141400340538d16001a028c689000d013600a89ec809700544f34049802a0d9a020c6a1000d00ee28080068073001c01c85ed000e3b3c0288039800e00e4767810d007601047608135086e36ea020c03b20da001c01c85e11d9d00ee003800900723b3c08686a11d7602a403e8dbb1d82422c3de908708c900e601c85cd1d8202c405380851d96133475d403995ce3aec04190671b7500de00a82fe806b00a4016400981aa001c01b8009007207fc2e081028013001c01c8dfb21de462c8c391391d5a046c0b08f930a02001c3458d59056e00d401d8f2d006e00e491a85550012039c3db80db0b2e298a01dc0391bf605740208ab0806f00dc003403980723cb401d8f9302b2) (q (ReplayFast.packedGroup 2 0x23740998003000a298c8c3809880074ab43b64001801200042d2800f006a013c02680151392014c06a8023025a008429b81b1066e0acc001806b0e4e1e7c0b28f2106e50056027804d262a212c827944e801300bc000804f001226ca007c02f004e000600080d5002a003c096802300361b04032801d007e) (ReplayFast.packedGroup 1 0xb009e000c00080190019000601780010c66440446e834f02660042001c02f000e005c00986330ab6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35810 : (runProg 6 (evenMask 217) (s35810,get4 s35810 0) p35810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h64 h76 h78 h79 h84 h90 h102 h104 h107 h112 h119 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u55 := (R u119 Z2825 119)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u112 (R u102 Z2388 102) 112) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s35810 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3782,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z942 u20 20),(R (R Z5134 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1818,Z6004,Z1818,Z1818⟩,⟨(R u119 Z2757 119),(R Z6846 u28 28),(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4124 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1169 71),Z5275,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),(R Z6216 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3032 57),Z7068,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4587,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5542 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u112 Z2280 112),Z6424,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3355,Z7298,Z3355,Z3355⟩⟩,⟨⟨(R u14 Z653 14),(R Z4848 u76 76),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1643,Z5707,Z1643,Z1643⟩,⟨Z2567,Z6642,Z2567,Z2567⟩,⟨Z3570,(R Z7739 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3840,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1058,(R (R Z5166 u20 20) u84 84),Z1058,Z1058⟩,⟨Z1835,Z6052,Z1835,Z1835⟩,⟨(R u120 (R u119 Z2860 119) 120),Z6884,(R u120 (R u119 Z2860 119) 120),(R u120 (R u119 Z2860 119) 120)⟩⟩,⟨⟨Z247,(R (R (R Z4156 u20 20) u84 84) u107 107),Z247,Z247⟩,⟨(R u120 Z1224 120),Z5423,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2105,(R Z6276 u104 104),Z2105,Z2105⟩,⟨Z3117,Z7121,Z3117,Z3117⟩⟩,⟨⟨Z436,(R (R (R Z4755 u20 20) u76 76) u84 84),Z436,Z436⟩,⟨Z1481,Z5583,Z1481,Z1481⟩,⟨Z2321,Z6468,Z2321,Z2321⟩,⟨Z3427,Z7407,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),(R Z4892 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),Z5785,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2611 u118 118),Z6713,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3616,Z7806,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1089,Z5212,Z1089,Z1089⟩,⟨(R Z1869 u104 104),Z6112,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z2944 57),Z6918,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4223,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5467,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2160 u58 58),(R Z6332 u104 104),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u62 Z3191 62),(R Z7153 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z500,(R Z4782 u76 76),Z500,Z500⟩,⟨Z1557,(R Z5624 u107 107),Z1557,Z1557⟩,⟨Z2417,(R Z6516 u104 104),Z2417,Z2417⟩,⟨Z3456,(R Z7517 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5090 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1739 102),Z5834,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2655,Z6746,Z2655,Z2655⟩,Z3663⟩⟩,⟨⟨⟨Z88,(R (R (R Z3980 u20 20) u76 76) u84 84),Z88,Z88⟩,⟨(R Z1125 u118 118),Z5241,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u102 Z1957 102),Z6172,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2960 121),(R Z6997 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4435 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1377,Z5501,Z1377,Z1377⟩,⟨Z2212,Z6378,Z2212,Z2212⟩,⟨Z3318,Z7211,Z3318,Z3318⟩⟩,⟨⟨Z561,(R Z4818 u76 76),Z561,Z561⟩,⟨Z1594,(R Z5674 u107 107),Z1594,Z1594⟩,⟨Z2507,(R Z6562 u28 28),Z2507,Z2507⟩,⟨Z3525,(R Z7591 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z5113 u20 20) u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1768,Z5972,Z1768,Z1768⟩,⟨(R u120 Z2697 120),Z6789,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R (R Z5149 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1822,(R Z6012 u104 104),Z1822,Z1822⟩,⟨(R Z2770 u118 118),Z6859,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4134 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5283 u107 107),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6226,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z3046 121),(R Z7077 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4618 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5553 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2295,(R Z6432 u104 104),Z2295,Z2295⟩,⟨Z3373,Z7320,Z3373,Z3373⟩⟩,⟨⟨(R u14 Z663 14),(R Z4863 u76 76),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R Z1654 u128 128),(R Z5757 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2576,(R Z6654 u104 104),Z2576,Z2576⟩,⟨Z3589,(R (R Z7749 u28 28) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1070,(R (R Z5171 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1847,Z6060,Z1847,Z1847⟩,⟨(R u119 Z2866 119),Z6888,(R u119 Z2866 119),(R u119 Z2866 119)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4167 u20 20) u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5433,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 Z2126 121),Z6300,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3123 u128 128),(R Z7129 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u14 Z453 14),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1490,Z5590,Z1490,Z1490⟩,⟨(R Z2342 u110 110),(R Z6474 u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3437,(R Z7446 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5060 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R Z5794 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2629,Z6733,Z2629,Z2629⟩,⟨Z3632,Z7815,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1102 u30 30),Z5217,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1888,Z6124,Z1888,Z1888⟩,⟨(R (R u57 Z2948 57) u58 58),Z6926,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),Z4339,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1352,(R Z5473 u107 107),Z1352,Z1352⟩,⟨(R Z2183 u110 110),Z6350,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R Z7158 u104 104),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨Z519,(R Z4801 u76 76),Z519,Z519⟩,⟨Z1566,Z5638,Z1566,Z1566⟩,⟨(R Z2425 u48 48),(R Z6534 u28 28),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3491,(R Z7527 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5096 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1749 102),Z5864,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2659,Z6757,Z2659,Z2659⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4011 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,Z5246,Z1129,Z1129⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6184,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u121 Z2964 121),(R Z7043 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4482,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1384,(R Z5512 u107 107),Z1384,Z1384⟩,⟨Z2245,Z6390,Z2245,Z2245⟩,⟨Z3323,(R Z7238 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z572 u28 28),(R Z4828 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1604 u79 79),(R Z5679 u107 107),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u57 Z2518 57),Z6592,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3531,(R Z7595 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5118 u20 20) u84 84) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1782,Z5980,Z1782,Z1782⟩,⟨(R u120 Z2704 120),Z6799,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3805,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R (R Z5155 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1826,Z6020,Z1826,Z1826⟩,⟨(R u120 (R u119 Z2852 119) 120),Z6865,(R u120 (R u119 Z2852 119) 120),(R u120 (R u119 Z2852 119) 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4142 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5302,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2083,Z6244,Z2083,Z2083⟩,⟨(R u121 Z3059 121),(R Z7090 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4647,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),Z5560,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2306,Z6444,Z2306,Z2306⟩,⟨Z3384,Z7337,Z3384,Z3384⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R (R Z4868 u76 76) u107 107),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R Z1658 u128 128),Z5764,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2584 u58 58),Z6668,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3595,(R (R Z7754 u28 28) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1075,(R (R Z5182 u20 20) u84 84),Z1075,Z1075⟩,⟨Z1854,Z6078,Z1854,Z1854⟩,⟨(R u120 (R u119 Z2911 119) 120),Z6892,(R u120 (R u119 Z2911 119) 120),(R u120 (R u119 Z2911 119) 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4175 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),Z5444,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2141,Z6308,Z2141,Z2141⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7134 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z4766 u20 20) u76 76) u84 84),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1498,Z5597,Z1498,Z1498⟩,⟨Z2347,(R Z6494 u28 28),Z2347,Z2347⟩,⟨Z3445,(R Z7451 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u14 Z770 14),(R (R Z5065 u20 20) u84 84),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u65 Z1704 65),(R Z5805 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u119 Z2640 119),(R Z6738 u28 28),(R u119 Z2640 119),(R u119 Z2640 119)⟩,⟨Z3641,(R Z7846 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,Z5222,Z1107,Z1107⟩,⟨Z1897,Z6144,Z1897,Z1897⟩,⟨(R u121 Z2952 121),Z6947,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4383,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1364 u28 28),(R Z5479 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2188 u110 110),Z6360,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R Z3233 u55 55) u64 64),Z7176,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨Z547,(R Z4807 u76 76),Z547,Z547⟩,⟨Z1579,Z5652,Z1579,Z1579⟩,⟨(R u112 Z2430 112),(R Z6544 u28 28),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3501,Z7548,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5101 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1753,Z5956,Z1753,Z1753⟩,⟨Z2669,Z6767,Z2669,Z2669⟩,Z3703⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4027 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),Z5254,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),(R Z6194 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,Z7051,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z361 71),Z4506,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1388,Z5520,Z1388,Z1388⟩,⟨Z2252,Z6404,Z2252,Z2252⟩,⟨Z3328,(R Z7254 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z612,(R Z4836 u76 76),Z612,Z612⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5686,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z6610 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3548,(R Z7673 u104 104),Z3548,Z3548⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5123 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1791,Z5988,Z1791,Z1791⟩,⟨Z2719,Z6823,Z2719,Z2719⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1046,Z1046⟩,⟨Z1830,Z6032,Z1830,Z1830⟩,⟨(R u120 (R u119 Z2856 119) 120),(R Z6874 u104 104),(R u120 (R u119 Z2856 119) 120),(R u120 (R u119 Z2856 119) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4151 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1212 120),Z5312,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2097 57),Z6260,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7102 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4691,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1475,Z5565,Z1475,Z1475⟩,⟨Z2316,(R Z6456 u28 28),Z2316,Z2316⟩,⟨Z3390,(R Z7359 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4875 u76 76) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1668 1),Z5775,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2602,(R Z6684 u104 104),Z2602,Z2602⟩,⟨Z3611,(R Z7798 u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨Z1080,(R (R Z5189 u20 20) u84 84),Z1080,Z1080⟩,⟨Z1864,Z6102,Z1864,Z1864⟩,⟨(R u57 Z2940 57),(R Z6896 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4186 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1279 121),Z5450,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,Z6323,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7145,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z4775 u76 76) u107 107),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u126 Z1541 126),Z5615,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,Z6508,Z2401,Z2401⟩,⟨Z3451,(R Z7491 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u79 79),(R (R Z5071 u20 20) u84 84),(R (R (R Z805 u76 76) u78 78) u79 79),(R (R (R Z805 u76 76) u78 78) u79 79)⟩,⟨Z1726,(R Z5816 u107 107),Z1726,Z1726⟩,⟨Z2647,Z6742,Z2647,Z2647⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3935,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,Z5235,Z1114,Z1114⟩,⟨(R u102 Z1903 102),(R Z6152 u104 104),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2956 121),(R Z6972 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4407,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1372,Z5494,Z1372,Z1372⟩,⟨Z2204,Z6370,Z2204,Z2204⟩,⟨(R u119 Z3255 119),(R Z7197 u104 104),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z553,(R Z4813 u76 76),Z553,Z553⟩,⟨Z1586,Z5668,Z1586,Z1586⟩,⟨(R (R u112 (R Z2503 u110 110) 112) u128 128),(R (R Z6552 u28 28) u104 104),(R (R u112 (R Z2503 u110 110) 112) u128 128),(R (R u112 (R Z2503 u110 110) 112) u128 128)⟩,⟨Z3517,(R Z7578 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z859,(R (R Z5107 u20 20) u84 84),Z859,Z859⟩,⟨Z1758,Z5962,Z1758,Z1758⟩,⟨(R (R Z2691 u20 20) u56 56),Z6777,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3712⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4047 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1161 71),Z5269,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),Z6208,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),Z7059,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4559,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1392,Z5526,Z1392,Z1392⟩,⟨Z2262,(R Z6412 u28 28),Z2262,Z2262⟩,⟨Z3341,(R Z7267 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4841 u76 76),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1635,Z5698,Z1635,Z1635⟩,⟨(R u121 Z2551 121),(R Z6634 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3564,(R Z7733 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z935,(R (R (R Z5129 u20 20) u84 84) u107 107),Z935,Z935⟩,⟨Z1814,Z5996,Z1814,Z1814⟩,⟨(R Z2741 u55 55),(R Z6841 u28 28),(R Z2741 u55 55),(R Z2741 u55 55)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3783,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,(R (R Z5136 u20 20) u84 84),Z943,Z943⟩,⟨Z1819,Z6006,Z1819,Z1819⟩,⟨(R u119 Z2758 119),Z6856,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4130 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5276,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6220,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u57 Z3033 57),(R Z7072 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4590 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5547,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2282,Z6426,Z2282,Z2282⟩,⟨Z3357,Z7301,Z3357,Z3357⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4859 u76 76) u107 107),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1644,(R Z5753 u107 107),Z1644,Z1644⟩,⟨Z2570,Z6644,Z2570,Z2570⟩,⟨Z3572,(R Z7741 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3841,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1060,(R (R Z5167 u20 20) u84 84),Z1060,Z1060⟩,⟨Z1836,Z6054,Z1836,Z1836⟩,⟨(R u119 Z2862 119),Z6885,(R u119 Z2862 119),(R u119 Z2862 119)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4159 u20 20) u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u120 Z1228 120),Z5425,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2115 121),Z6284,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3118 u128 128),(R Z7123 u104 104),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z440,(R (R (R Z4756 u20 20) u76 76) u84 84),Z440,Z440⟩,⟨Z1484,Z5586,Z1484,Z1484⟩,⟨Z2332,Z6470,Z2332,Z2332⟩,⟨Z3428,(R Z7413 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z719 7),(R Z4893 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z5788,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2612 u118 118),(R Z6721 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3619,(R Z7808 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1092,(R Z5213 u107 107),Z1092,Z1092⟩,⟨(R Z1870 u104 104),Z6114,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z2945 57),Z6920,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4239,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5468,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2161 u58 58),Z6340,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7154,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z503,(R Z4783 u76 76),Z503,Z503⟩,⟨Z1559,Z5626,Z1559,Z1559⟩,⟨Z2418,Z6522,Z2418,Z2418⟩,⟨Z3458,(R Z7522 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5092 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1743 102),Z5856,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u119 Z2656 119),Z6749,(R u119 Z2656 119),(R u119 Z2656 119)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4002 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u118 118),Z5242,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z6174,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2961 121),(R Z6999 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4467,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1378,Z5502,Z1378,Z1378⟩,⟨Z2215,Z6380,Z2215,Z2215⟩,⟨Z3319,(R Z7217 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z564,(R Z4820 u76 76),Z564,Z564⟩,⟨(R Z1600 u79 79),(R Z5675 u107 107),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u57 Z2509 57),Z6576,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3527,(R (R Z7592 u28 28) u104 104),Z3527,Z3527⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5114 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1770,Z5974,Z1770,Z1770⟩,⟨(R u120 Z2698 120),Z6791,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3799,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z967 u84 84),(R (R Z5151 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1823,Z6014,Z1823,Z1823⟩,⟨(R u62 Z2777 62),Z6860,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4135 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1182,Z5290,Z1182,Z1182⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),Z6228,(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,⟨(R u121 Z3048 121),Z7078,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4619 u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1447,(R Z5555 u107 107),Z1447,Z1447⟩,⟨Z2297,Z6438,Z2297,Z2297⟩,⟨Z3375,(R Z7322 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u14 Z665 14),(R Z4864 u76 76),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R Z1655 u128 128),(R Z5759 u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2579,(R Z6656 u104 104),Z2579,Z2579⟩,⟨Z3591,(R Z7750 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1072,(R (R Z5178 u20 20) u84 84),Z1072,Z1072⟩,⟨Z1848,(R Z6062 u28 28),Z1848,Z1848⟩,⟨(R u119 Z2868 119),Z6889,(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4170 u20 20) u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5434 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 Z2128 121),Z6302,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3124,(R Z7130 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u26 Z454 26),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨Z1495,Z5592,Z1495,Z1495⟩,⟨(R Z2344 u110 110),(R Z6476 u104 104),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3439,(R Z7447 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5061 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),(R Z5795 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2633,Z6734,Z2633,Z2633⟩,⟨Z3633,(R Z7823 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,Z5218,Z1103,Z1103⟩,⟨(R Z1893 u38 38),Z6126,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2949 121),Z6932,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4347,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,(R Z5475 u107 107),Z1358,Z1358⟩,⟨(R Z2185 u110 110),Z6352,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3211,(R Z7163 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4803 u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1568,Z5639,Z1568,Z1568⟩,⟨(R Z2426 u48 48),(R Z6536 u28 28),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3495,Z7539,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5097 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1750 102),Z5865,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2663,(R Z6759 u104 104),Z2663,Z2663⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4014 u76 76) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5249 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z6188,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7046,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4490,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1385,Z5513,Z1385,Z1385⟩,⟨Z2246,Z6392,Z2246,Z2246⟩,⟨Z3325,(R Z7250 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z599,(R (R Z4829 u76 76) u107 107),Z599,Z599⟩,⟨(R Z1605 u79 79),Z5681,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u121 Z2535 121),Z6594,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3545,(R Z7633 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5119 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1787,Z5982,Z1787,Z1787⟩,⟨Z2706,(R Z6801 u104 104),Z2706,Z2706⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,(R (R Z5156 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1827,Z6022,Z1827,Z1827⟩,⟨(R u120 (R u119 Z2853 119) 120),Z6867,(R u120 (R u119 Z2853 119) 120),(R u120 (R u119 Z2853 119) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4143 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1206 u56 56),Z5303,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2086 57),Z6248,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,Z7091,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),Z4648,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u30 30),Z5561,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2308,Z6450,Z2308,Z2308⟩,⟨Z3385,Z7347,Z3385,Z3385⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R Z4870 u76 76) u107 107),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1659,Z5766,Z1659,Z1659⟩,⟨(R Z2585 u58 58),(R Z6674 u104 104),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3596,(R (R Z7759 u28 28) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R (R Z5185 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1858,Z6080,Z1858,Z1858⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z6893,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4176 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1274 121),(R Z5445 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2143,(R Z6310 u28 28),Z2143,Z2143⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7135 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z4767 u20 20) u76 76) u84 84),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1499,(R Z5608 u107 107),Z1499,Z1499⟩,⟨(R u62 Z2354 62),Z6500,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3446,(R Z7469 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u14 Z772 14),(R (R Z5067 u20 20) u84 84),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1712,(R Z5810 u107 107),Z1712,Z1712⟩,⟨(R u119 Z2644 119),Z6739,(R u119 Z2644 119),(R u119 Z2644 119)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3895 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,Z5223,Z1108,Z1108⟩,⟨(R u102 Z1899 102),Z6148,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2953 121),(R Z6949 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4391,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1365 u28 28),(R Z5480 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2194,(R Z6362 u28 28),Z2194,Z2194⟩,⟨(R Z3234 u64 64),(R Z7178 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z548,(R Z4809 u76 76),Z548,Z548⟩,⟨Z1580,(R Z5663 u107 107),Z1580,Z1580⟩,⟨(R (R Z2453 u79 79) u107 107),(R Z6546 u28 28),(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3503,Z7550,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5102 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1755 102),Z5958,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2674,Z6771,Z2674,Z2674⟩,Z3707⟩⟩,⟨⟨⟨Z141,(R Z4035 u76 76),Z141,Z141⟩,⟨(R u7 Z1143 7),Z5256,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),(R Z6196 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),Z7054,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4510,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1389,Z5522,Z1389,Z1389⟩,⟨Z2256,Z6406,Z2256,Z2256⟩,⟨Z3333,(R Z7255 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z615,(R Z4837 u76 76),Z615,Z615⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5694,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),(R Z6612 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3550,(R Z7688 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5125 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1794,(R Z5990 u28 28),Z1794,Z1794⟩,⟨Z2729,(R Z6829 u28 28),Z2729,Z2729⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3835,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1049,(R (R (R Z5161 u20 20) u84 84) u107 107),Z1049,Z1049⟩,⟨Z1831,Z6040,Z1831,Z1831⟩,⟨(R u120 (R u119 Z2857 119) 120),(R Z6875 u104 104),(R u120 (R u119 Z2857 119) 120),(R u120 (R u119 Z2857 119) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4152 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1217 120),Z5419,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2099 57),Z6264,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7108 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1476,Z5576,Z1476,Z1476⟩,⟨Z2318,Z6460,Z2318,Z2318⟩,⟨Z3422,(R Z7372 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),(R Z4877 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),Z5777,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2607 u118 118),Z6690,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3613,Z7799,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R (R Z5192 u20 20) u84 84),Z1082,Z1082⟩,⟨(R Z1865 u104 104),Z6103,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z2941 57),Z6897,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4187 u20 20) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1280 121),Z5453,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2154,Z6324,Z2154,Z2154⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7147 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z493,(R Z4776 u76 76),Z493,Z493⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5617 u107 107),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2412,Z6510,Z2412,Z2412⟩,⟨Z3452,(R Z7502 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z811,(R (R Z5072 u20 20) u84 84),Z811,Z811⟩,⟨(R Z1734 u38 38),Z5826,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2649,(R Z6743 u104 104),Z2649,Z2649⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3939 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1116,Z5237,Z1116,Z1116⟩,⟨(R u102 Z1905 102),Z6156,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2957 121),(R Z6982 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z334,Z4419,Z334,Z334⟩,⟨Z1373,Z5495,Z1373,Z1373⟩,⟨Z2207,Z6374,Z2207,Z2207⟩,⟨(R u119 Z3257 119),Z7198,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z555,(R Z4814 u76 76),Z555,Z555⟩,⟨Z1588,Z5670,Z1588,Z1588⟩,⟨(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128),(R Z6554 u28 28),(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128)⟩,⟨Z3519,(R Z7588 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z864,(R (R Z5109 u20 20) u84 84),Z864,Z864⟩,⟨Z1762,Z5964,Z1762,Z1762⟩,⟨(R u120 Z2693 120),(R Z6783 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3713⟩⟩,⟨⟨⟨Z163,(R (R Z4121 u20 20) u84 84),Z163,Z163⟩,⟨(R u71 Z1163 71),Z5271,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),Z6210,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3029 57),Z7061,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4567,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1393,Z5528,Z1393,Z1393⟩,⟨(R Z2264 u48 48),Z6414,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3351,Z7293,Z3351,Z3351⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4843 u76 76),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1637,Z5701,Z1637,Z1637⟩,⟨Z2556,(R Z6636 u104 104),Z2556,Z2556⟩,⟨Z3566,(R Z7734 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5130 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1815 u107 107),Z5998,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2743 u55 55),(R (R Z6843 u28 28) u104 104),(R Z2743 u55 55),(R Z2743 u55 55)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,(R (R Z5137 u20 20) u84 84),Z958,Z958⟩,⟨Z1820,Z6008,Z1820,Z1820⟩,⟨(R u119 Z2761 119),Z6857,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4131 u20 20) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1172 71),(R Z5279 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z6222,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u57 Z3034 57),Z7073,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4599 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5549,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u112 Z2285 112),Z6428,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3359,(R Z7310 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u14 Z656 14),(R Z4860 u76 76),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1646,(R Z5755 u107 107),Z1646,Z1646⟩,⟨Z2572,Z6646,Z2572,Z2572⟩,⟨Z3575,(R (R Z7743 u28 28) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1064,(R (R Z5168 u20 20) u84 84),Z1064,Z1064⟩,⟨Z1837,Z6056,Z1837,Z1837⟩,⟨(R u119 Z2863 119),Z6886,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4160 u20 20) u84 84),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1229 u84 84),Z5429,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2117 121),Z6288,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3119 u128 128),Z7124,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1485,Z5588,Z1485,Z1485⟩,⟨Z2334,Z6471,Z2334,Z2334⟩,⟨Z3430,(R Z7418 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5058 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R Z5790 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z6731,Z2613,Z2613⟩,⟨Z3620,(R Z7809 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,Z5214,Z1095,Z1095⟩,⟨Z1871,Z6115,Z1871,Z1871⟩,⟨(R u57 Z2946 57),(R Z6922 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4322,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5471,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2162 u58 58),Z6342,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 Z3199 126),Z7155,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z514,(R Z4799 u76 76),Z514,Z514⟩,⟨Z1560,Z5630,Z1560,Z1560⟩,⟨Z2420,Z6524,Z2420,Z2420⟩,⟨Z3471,(R Z7524 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1744 102),Z5858,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u119 Z2657 119),Z6753,(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4003 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u118 118),Z5243,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6176,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2962 121),Z7038,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4474,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1379,Z5504,Z1379,Z1379⟩,⟨Z2242,(R Z6382 u104 104),Z2242,Z2242⟩,⟨Z3321,Z7218,Z3321,Z3321⟩⟩,⟨⟨(R Z569 u28 28),(R Z4825 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1602 u79 79),(R Z5676 u107 107),(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R u57 Z2512 57),Z6580,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3528,(R Z7593 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z897,(R (R Z5115 u20 20) u84 84),Z897,Z897⟩,⟨Z1771,Z5976,Z1771,Z1771⟩,⟨Z2700,(R Z6796 u28 28),Z2700,Z2700⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3801,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z968 u84 84),(R (R Z5152 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1824,Z6016,Z1824,Z1824⟩,⟨(R u62 Z2781 62),Z6861,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4138 u20 20) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1203 u20 20),Z5298,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6236,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z3055 121),Z7080,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4627,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1458,(R Z5557 u107 107),Z1458,Z1458⟩,⟨Z2299,Z6440,Z2299,Z2299⟩,⟨Z3380,Z7332,Z3380,Z3380⟩⟩,⟨⟨(R u14 Z670 14),(R Z4866 u76 76),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R Z1656 u128 128),(R Z5760 u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2581 u58 58),Z6658,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3593,(R Z7751 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1073,(R (R Z5179 u20 20) u84 84),Z1073,Z1073⟩,⟨Z1852,Z6068,Z1852,Z1852⟩,⟨(R u119 Z2869 119),Z6890,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4171 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5435,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2131 u107 107),Z6304,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7132 u28 28) u104 104),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1496,Z5594,Z1496,Z1496⟩,⟨(R Z2345 u110 110),Z6484,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3441,(R (R Z7448 u28 28) u104 104),Z3441,Z3441⟩⟩,⟨⟨Z758,(R (R Z5063 u20 20) u84 84),Z758,Z758⟩,⟨(R u65 Z1701 65),(R Z5802 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2634 u55 55),Z6735,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3635,(R Z7825 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1104,Z5220,Z1104,Z1104⟩,⟨(R Z1894 u38 38),(R Z6130 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2950 121),(R Z6936 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4371,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1359,(R Z5476 u107 107),Z1359,Z1359⟩,⟨Z2186,Z6354,Z2186,Z2186⟩,⟨Z3230,(R Z7164 u104 104),Z3230,Z3230⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z4804 u76 76) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1574,Z5643,Z1574,Z1574⟩,⟨Z2427,(R Z6538 u28 28),Z2427,Z2427⟩,⟨Z3498,(R Z7541 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5098 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1751 102),Z5868,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2666,Z6760,Z2666,Z2666⟩,Z3694⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4019 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),Z5250,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,Z6190,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7048 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4494,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1386,Z5517,Z1386,Z1386⟩,⟨Z2250,Z6394,Z2250,Z2250⟩,⟨Z3326,(R (R Z7252 u28 28) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u14 Z603 14),(R Z4830 u76 76),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1606,Z5682,Z1606,Z1606⟩,⟨(R u121 Z2538 121),Z6596,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3546,(R Z7648 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5121 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1788,Z5984,Z1788,Z1788⟩,⟨(R u120 Z2709 120),Z6802,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1038,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1038,Z1038⟩,⟨Z1828,Z6024,Z1828,Z1828⟩,⟨(R u120 (R u119 Z2854 119) 120),(R Z6869 u104 104),(R u120 (R u119 Z2854 119) 120),(R u120 (R u119 Z2854 119) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4144 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5308,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u57 Z2089 57),Z6252,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7097 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4679,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),Z5562,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2310,Z6452,Z2310,Z2310⟩,⟨Z3386,(R Z7356 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z4872 u76 76) u107 107),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u1 Z1663 1),Z5767,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2586 u58 58),(R Z6678 u104 104),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3609,(R (R Z7760 u28 28) u104 104),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,(R (R Z5186 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1859,(R Z6084 u104 104),Z1859,Z1859⟩,⟨(R u57 Z2938 57),Z6894,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4182 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1276 121),Z5448,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2147,(R Z6312 u28 28),Z2147,Z2147⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7140 u104 104),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4772 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 Z1530 126),Z5609,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6502,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3447,Z7472,Z3447,Z3447⟩⟩,⟨⟨(R Z783 u48 48),(R (R Z5068 u20 20) u84 84),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1714,(R Z5812 u107 107),Z1714,Z1714⟩,⟨(R u119 Z2645 119),Z6740,(R u119 Z2645 119),(R u119 Z2645 119)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3903 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1110,Z5227,Z1110,Z1110⟩,⟨(R u102 Z1900 102),(R Z6150 u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2954 121),Z6953,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4392,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1368,Z5486,Z1368,Z1368⟩,⟨Z2196,Z6366,Z2196,Z2196⟩,⟨(R (R Z3235 u55 55) u64 64),Z7182,(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨Z550,(R Z4811 u76 76),Z550,Z550⟩,⟨Z1581,Z5664,Z1581,Z1581⟩,⟨(R u112 Z2487 112),(R Z6548 u28 28),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3505,(R Z7557 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5103 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1756 102),Z5959,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2680,Z6773,Z2680,Z2680⟩,Z3708⟩⟩,⟨⟨⟨Z156,(R Z4042 u76 76),Z156,Z156⟩,⟨(R u7 Z1146 7),Z5257,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),Z6198,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),Z7057,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4554 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1390,(R Z5523 u107 107),Z1390,Z1390⟩,⟨Z2257,Z6408,Z2257,Z2257⟩,⟨Z3337,Z7258,Z3337,Z3337⟩⟩,⟨⟨Z625,(R Z4839 u76 76),Z625,Z625⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5696,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6620,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3551,(R Z7691 u28 28),Z3551,Z3551⟩⟩,⟨⟨Z917,(R (R Z5126 u20 20) u84 84),Z917,Z917⟩,⟨Z1797,(R Z5992 u28 28),Z1797,Z1797⟩,⟨Z2738,(R Z6839 u28 28),Z2738,Z2738⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1051,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1051,Z1051⟩,⟨Z1833,Z6044,Z1833,Z1833⟩,⟨(R u120 (R u119 Z2858 119) 120),(R Z6876 u104 104),(R u120 (R u119 Z2858 119) 120),(R u120 (R u119 Z2858 119) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1222,Z5421,Z1222,Z1222⟩,⟨(R u57 Z2100 57),Z6268,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3106,Z7112,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1478,Z5577,Z1478,Z1478⟩,⟨Z2319,Z6464,Z2319,Z2319⟩,⟨Z3424,Z7375,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z713 7),(R Z4879 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1674 1),Z5778,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2608 u118 118),Z6692,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3614,Z7801,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1083,Z5208,Z1083,Z1083⟩,⟨(R Z1866 u104 104),Z6108,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2942 57),Z6898,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4188 u20 20) u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u26 Z1296 26),(R Z5464 u107 107),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2157 u58 58),Z6328,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u62 Z3181 62),Z7150,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z496,(R Z4778 u76 76),Z496,Z496⟩,⟨Z1553,(R Z5619 u107 107),Z1553,Z1553⟩,⟨Z2413,Z6512,Z2413,Z2413⟩,⟨Z3454,Z7506,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5088 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1735 u38 38),Z5827,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u119 Z2651 119),Z6744,(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1119,(R Z5238 u107 107),Z1119,Z1119⟩,⟨Z1914,Z6162,Z1914,Z1914⟩,⟨(R u121 Z2958 121),(R Z6994 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4422,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1375,Z5497,Z1375,Z1375⟩,⟨Z2209,Z6375,Z2209,Z2209⟩,⟨(R Z3260 u128 128),Z7200,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z557,(R Z4816 u76 76),Z557,Z557⟩,⟨Z1590,Z5671,Z1590,Z1590⟩,⟨(R (R u112 (R Z2505 u104 104) 112) u128 128),(R Z6558 u28 28),(R (R u112 (R Z2505 u104 104) 112) u128 128),(R (R u112 (R Z2505 u104 104) 112) u128 128)⟩,⟨Z3521,(R Z7589 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z5110 u20 20) u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1765,Z5966,Z1765,Z1765⟩,⟨Z2694,Z6786,Z2694,Z2694⟩,Z3715⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4122 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5272,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u71 Z2018 71),Z6212,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3030 57),Z7062,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z386 u104 104),Z4575,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1427,Z5530,Z1427,Z1427⟩,⟨(R Z2268 u48 48),Z6416,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3352,Z7295,Z3352,Z3352⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4845 u76 76),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1638,Z5703,Z1638,Z1638⟩,⟨Z2560,Z6638,Z2560,Z2560⟩,⟨Z3568,(R Z7735 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5132 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1816 u107 107),Z6000,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2744,(R Z6844 u28 28),Z2744,Z2744⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5148 u20 20) u84 84) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1821,(R Z6010 u104 104),Z1821,Z1821⟩,⟨Z2764,(R Z6858 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4133 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5281 u107 107),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R (R Z2052 u38 38) u48 48),Z6224,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u121 Z3045 121),Z7075,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4614 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5551 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6430 u104 104),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3372,Z7314,Z3372,Z3372⟩⟩,⟨⟨(R u14 Z657 14),(R Z4862 u76 76),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1649,(R Z5756 u107 107),Z1649,Z1649⟩,⟨Z2573,Z6648,Z2573,Z2573⟩,⟨Z3579,(R Z7744 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1067,(R (R Z5170 u20 20) u84 84),Z1067,Z1067⟩,⟨Z1846,Z6058,Z1846,Z1846⟩,⟨(R u119 Z2865 119),Z6887,(R u119 Z2865 119),(R u119 Z2865 119)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4166 u20 20) u84 84),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1235,Z5431,Z1235,Z1235⟩,⟨(R u121 Z2119 121),Z6296,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3120 u128 128),(R Z7128 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1487,(R Z5589 u107 107),Z1487,Z1487⟩,⟨Z2336,Z6472,Z2336,Z2336⟩,⟨Z3433,Z7428,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5059 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R Z5792 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,Z6732,Z2623,Z2623⟩,⟨Z3621,(R Z7810 u104 104),Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1101 u30 30),Z5216,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1885,Z6118,Z1885,Z1885⟩,⟨(R u57 Z2947 57),Z6923,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4330,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,Z5472,Z1341,Z1341⟩,⟨Z2177,Z6344,Z2177,Z2177⟩,⟨(R u126 Z3206 126),Z7156,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z515,(R Z4800 u76 76),Z515,Z515⟩,⟨Z1562,Z5631,Z1562,Z1562⟩,⟨(R Z2423 u48 48),Z6528,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3472,(R (R Z7526 u28 28) u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5094 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,Z5859,Z1746,Z1746⟩,⟨(R u119 Z2658 119),(R Z6754 u28 28),(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4010 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u118 118),Z5245,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z6178,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2963 121),Z7042,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4478 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1381,Z5509,Z1381,Z1381⟩,⟨Z2244,(R Z6384 u104 104),Z2244,Z2244⟩,⟨Z3322,Z7232,Z3322,Z3322⟩⟩,⟨⟨(R Z571 u28 28),(R Z4826 u76 76),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1603 u79 79),(R Z5678 u107 107),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R u57 Z2515 57),(R Z6584 u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3530,(R Z7594 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z909,(R (R Z5117 u20 20) u84 84),Z909,Z909⟩,⟨Z1773,Z5978,Z1773,Z1773⟩,⟨(R u120 Z2703 120),Z6798,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z969,(R (R Z5153 u20 20) u84 84),Z969,Z969⟩,⟨Z1825,Z6018,Z1825,Z1825⟩,⟨(R u62 Z2790 62),(R Z6864 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z194,(R (R Z4139 u20 20) u84 84),Z194,Z194⟩,⟨(R (R Z1204 u20 20) u56 56),Z5301,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),Z6240,(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,⟨(R u121 Z3057 121),(R Z7085 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4635,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R Z5558 u107 107),Z1461,Z1461⟩,⟨Z2304,Z6442,Z2304,Z2304⟩,⟨Z3382,(R Z7333 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),(R Z4867 u76 76),(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨(R Z1657 u128 128),Z5762,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2582 u58 58),Z6664,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3594,(R Z7752 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1074,(R (R Z5181 u20 20) u84 84),Z1074,Z1074⟩,⟨Z1853,Z6076,Z1853,Z1853⟩,⟨(R u119 Z2877 119),(R Z6891 u28 28),(R u119 Z2877 119),(R u119 Z2877 119)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4174 u20 20) u84 84),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5437,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2136,Z6306,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7133 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1497,Z5596,Z1497,Z1497⟩,⟨(R Z2346 u110 110),Z6488,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3443,(R Z7449 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u14 Z761 14),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u65 Z1703 65),(R Z5803 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2635 u55 55),Z6737,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3637,(R Z7835 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,Z5221,Z1105,Z1105⟩,⟨(R Z1895 u38 38),(R Z6132 u28 28),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2951 121),Z6937,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4374,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1363 u28 28),(R Z5477 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2187 u110 110),Z6358,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z3232 u55 55) u64 64),(R Z7165 u104 104),(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z4805 u76 76),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1578,Z5648,Z1578,Z1578⟩,⟨(R u112 Z2429 112),(R Z6542 u28 28),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3500,(R Z7547 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5100 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1752,Z5871,Z1752,Z1752⟩,⟨Z2668,Z6762,Z2668,Z2668⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4026 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),Z5252,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),Z6192,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7049,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4498,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1387,Z5519,Z1387,Z1387⟩,⟨Z2251,Z6402,Z2251,Z2251⟩,⟨Z3327,(R Z7253 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u14 Z609 14),(R Z4832 u76 76),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1614,Z5685,Z1614,Z1614⟩,⟨(R u121 Z2541 121),Z6604,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3547,Z7667,Z3547,Z3547⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5122 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1790,Z5986,Z1790,Z1790⟩,⟨(R Z2716 u84 84),(R Z6808 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1044,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1044,Z1044⟩,⟨Z1829,Z6030,Z1829,Z1829⟩,⟨(R u120 (R u119 Z2855 119) 120),Z6872,(R u120 (R u119 Z2855 119) 120),(R u120 (R u119 Z2855 119) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4150 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5309,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u57 Z2095 57),(R Z6256 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7100,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4686,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1474,Z5564,Z1474,Z1474⟩,⟨Z2313,(R Z6454 u28 28),Z2313,Z2313⟩,⟨Z3388,(R (R Z7357 u28 28) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R (R Z4874 u76 76) u107 107),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R u1 Z1666 1),Z5774,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2589,(R Z6680 u104 104),Z2589,Z2589⟩,⟨Z3610,(R (R Z7761 u28 28) u104 104),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R (R Z5188 u20 20) u84 84),Z1079,Z1079⟩,⟨Z1860,Z6092,Z1860,Z1860⟩,⟨(R u57 Z2939 57),Z6895,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4183 u20 20) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1277 121),Z5449,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2149,Z6316,Z2149,Z2149⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7141,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4774 u76 76),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u126 Z1535 126),Z5612,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6506,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3449,(R Z7481 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R u112 Z804 112),(R (R Z5069 u20 20) u84 84),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1715,(R Z5813 u107 107),Z1715,Z1715⟩,⟨(R u119 Z2646 119),Z6741,(R u119 Z2646 119),(R u119 Z2646 119)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3918,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1113,Z5231,Z1113,Z1113⟩,⟨(R u102 Z1902 102),(R Z6151 u104 104),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2955 121),(R Z6961 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4399,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1369,Z5487,Z1369,Z1369⟩,⟨Z2198,Z6368,Z2198,Z2198⟩,⟨(R u119 Z3254 119),(R Z7192 u28 28),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z551,(R Z4812 u76 76),Z551,Z551⟩,⟨Z1583,Z5666,Z1583,Z1583⟩,⟨(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128),(R (R Z6550 u28 28) u104 104),(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128)⟩,⟨Z3506,(R Z7568 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5105 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1757 102),Z5960,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6774 u104 104),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3710⟩⟩,⟨⟨⟨Z159,(R Z4046 u76 76),Z159,Z159⟩,⟨(R u71 Z1158 71),(R Z5268 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),Z6200,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),(R Z7058 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4555 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1391,Z5524,Z1391,Z1391⟩,⟨Z2258,(R Z6410 u28 28),Z2258,Z2258⟩,⟨Z3339,Z7263,Z3339,Z3339⟩⟩,⟨⟨Z644,(R (R Z4840 u76 76) u107 107),Z644,Z644⟩,⟨Z1633,Z5697,Z1633,Z1633⟩,⟨(R u121 Z2550 121),Z6632,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3563,(R Z7693 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z932,(R (R Z5128 u20 20) u84 84),Z932,Z932⟩,⟨(R Z1813 u107 107),Z5994,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2740 u55 55),(R Z6840 u28 28),(R Z2740 u55 55),(R Z2740 u55 55)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3839,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1054,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1054,Z1054⟩,⟨Z1834,Z6046,Z1834,Z1834⟩,⟨(R u120 (R u119 Z2859 119) 120),Z6881,(R u120 (R u119 Z2859 119) 120),(R u120 (R u119 Z2859 119) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4155 u20 20) u84 84) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1223 120),(R Z5422 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2102 57),Z6272,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3107,(R Z7118 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1479,Z5582,Z1479,Z1479⟩,⟨Z2320,Z6466,Z2320,Z2320⟩,⟨Z3425,(R Z7390 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z714 7),(R Z4890 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1680,Z5784,Z1680,Z1680⟩,⟨Z2610,Z6704,Z2610,Z2610⟩,⟨Z3615,(R Z7803 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,Z5210,Z1088,Z1088⟩,⟨(R Z1867 u104 104),Z6110,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z2943 57),Z6899,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4215,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5465,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2159 u58 58),(R Z6330 u104 104),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u62 Z3182 62),Z7152,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z499,(R Z4780 u76 76),Z499,Z499⟩,⟨Z1554,(R Z5623 u107 107),Z1554,Z1554⟩,⟨Z2415,(R Z6514 u104 104),Z2415,Z2415⟩,⟨Z3455,(R Z7512 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5089 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1738 u38 38),Z5833,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u119 Z2652 119),Z6745,(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z3979 u20 20) u76 76) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1124 u118 118),Z5239,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1923,Z6164,Z1923,Z1923⟩,⟨(R u121 Z2959 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4431,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1376,Z5498,Z1376,Z1376⟩,⟨Z2210,Z6376,Z2210,Z2210⟩,⟨Z3317,(R Z7205 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z559,(R (R Z4817 u76 76) u107 107),Z559,Z559⟩,⟨Z1592,(R Z5672 u107 107),Z1592,Z1592⟩,⟨(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128),(R Z6560 u28 28),(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128)⟩,⟨Z3524,(R Z7590 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z5111 u20 20) u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1767,Z5968,Z1767,Z1767⟩,⟨Z2695,(R Z6788 u104 104),Z2695,Z2695⟩,Z3716⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4123 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u71 Z1167 71),Z5273,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z6214 u104 104),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u57 Z3031 57),(R Z7063 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z387,Z4582,Z387,Z387⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5531,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u112 Z2279 112),Z6422,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3353,(R Z7297 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z651 u79 79),(R Z4847 u76 76),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1640,Z5704,Z1640,Z1640⟩,⟨Z2564,Z6639,Z2564,Z2564⟩,⟨Z3569,(R Z7737 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z5133 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1817 u107 107),Z6002,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2745 u55 55),(R Z6845 u28 28),(R Z2745 u55 55),(R Z2745 u55 55)⟩,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35810 ok35810)
