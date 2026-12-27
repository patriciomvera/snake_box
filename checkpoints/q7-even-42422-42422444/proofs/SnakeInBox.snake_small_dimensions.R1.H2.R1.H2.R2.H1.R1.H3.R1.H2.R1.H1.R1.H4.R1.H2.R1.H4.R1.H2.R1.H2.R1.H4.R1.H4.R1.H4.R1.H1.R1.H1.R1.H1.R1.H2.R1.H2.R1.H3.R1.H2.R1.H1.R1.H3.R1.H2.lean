import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s27431 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353386082356) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 7822239236948668891180) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453701) (lf 134705744871444) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007253) (lf 8191246172719034187814) (lf 2007253) (lf 2007253))) (node (node (lf 7379382255801213173892) (lf 1117009265149542484) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449600047) (lf 116556688949300) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 16443572312) (lf 6375989319) (lf 6375989319)) (node (lf 3293453) (lf 1044949476047454278) (lf 3293453) (lf 3293453))) (node (node (lf 14027202705) (lf 7822284261949826400280) (lf 14027202705) (lf 14027202705)) (node (lf 136902151184537) (lf 8412670162993851039802) (lf 136902151184537) (lf 136902151184537)) (node (lf 1818826) (lf 828743704692031500) (lf 1818826) (lf 1818826)) (lf 3522881)) (node (node (lf 1269907) (lf 136351656640566) (lf 1269907) (lf 1269907)) (node (lf 12953559217) (lf 1117004865827848268) (lf 12953559217) (lf 12953559217)) (node (lf 131407277777095) (lf 936830092259754004) (lf 131407277777095) (lf 131407277777095)) (lf 3416479))) (node (node (node (lf 1597573) (lf 1116992772475125814) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 8265096202707324796972) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 1103478676869480486) (lf 128106595147913) (lf 128106595147913)) (node (lf 206716307161176) (lf 855785096081817648) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 81000834017446539126980612) (lf 136347898544139) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215908654132681342992) (lf 8264979114614571089974) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510223433) (lf 828744803935240200) (lf 6510223433) (lf 6510223433)) (lf 3277079)) (node (node (lf 46732801155093) (lf 8265096191712208519192) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911211163) (lf 7822338327135587500096) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826975) (lf 7453178237092054122508) (lf 1826975) (lf 1826975)) (lf 3195211)) (node (node (lf 4228112407) (lf 125357211287616) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 9150612004428334268512) (lf 15235375299) (lf 15235375299)) (node (lf 1117020816129425608) (lf 855766398478565398) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 954846692946640920))) (node (node (node (lf 4630585349) (lf 954868679756480523) (lf 4630585349) (lf 4630585349)) (node (lf 837765199746654346) (lf 954863182198259764) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 927853687049044106) (lf 1103490772168654896) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 140753864851644) (lf 999895880608448560) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 81605370723245044590002182) (lf 7084324427007554584600) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 918834386655871030) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 828759097586614280) (lf 1744981) (lf 1744981)) (lf 3309863)) (node (node (lf 10256632915856673923078) (lf 100067101294636) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 69823350956087) (lf 1116998269160849472) (lf 69823350956087) (lf 69823350956087)) (node (lf 6778806307) (lf 7453277316283856453644) (lf 6778806307) (lf 6778806307)) (lf 3440993)) (node (node (lf 15101075615) (lf 126457528238156) (lf 15101075615) (lf 15101075615)) (node (lf 125907840311491) (lf 1103458883646619656) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449960551) (lf 7305658340891777351716) (lf 7449960551) (lf 7449960551)) (lf 13690830859))) (node (node (node (lf 13221798021) (lf 954875276826345483) (lf 13221798021) (lf 13221798021)) (node (lf 6936768500368374268044) (lf 954873077803057204) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 1103490773510832196) (lf 114912724033677) (lf 114912724033677)) (node (lf 3326211) (lf 1044943977952362558) (lf 3326211) (lf 3326211))) (node (node (lf 1187857) (lf 83571339853848) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 1035927978309894198) (lf 101717107859607) (lf 101717107859607)) (node (lf 16510599318) (lf 7453376393276635529224) (lf 16510599318) (lf 16510599318)) (lf 3473717)) (node (node (lf 84122774184073) (lf 13690830900) (lf 84122774184073) (lf 84122774184073)) (node (lf 864796144030826654) (lf 1035937872572366920) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 125909316706469) (lf 1044917586854330388) (lf 125909316706469) (lf 125909316706469)) (lf 3457393)) (node (node (lf 11208532131) (lf 15301689444) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 1103463281961631756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 24696717360) (lf 936838888352776228) (lf 24696717360) (lf 24696717360)) (lf 837764092583575563)))) (node (node (node (node (lf 155655) (lf 136348502523956) (lf 155655) (lf 155655)) (node (lf 1026915284114751620) (lf 8264979109117012951084) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 134702523695130) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121147447) (lf 127554489614374) (lf 8121147447) (lf 8121147447))) (node (node (lf 1138699) (lf 1026943869671735392) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 1117015860944044084) (lf 16040468655) (lf 16040468655)) (node (lf 14027448519) (lf 5460866824533992112136) (lf 14027448519) (lf 14027448519)) (node (lf 3244303) (lf 1071984267951456326) (lf 3244303) (lf 3244303))) (node (node (lf 5570207763) (lf 864774699795087384) (lf 5570207763) (lf 5570207763)) (node (lf 136351858475160) (lf 8412724206189379584058) (lf 136351858475160) (lf 136351858475160)) (node (lf 14899822746) (lf 7453151215494289850380) (lf 14899822746) (lf 14899822746)) (lf 3227973)) (node (node (lf 1269901) (lf 112162668904506) (lf 1269901) (lf 1269901)) (node (lf 17248559281) (lf 1008922871877861460) (lf 17248559281) (lf 17248559281)) (node (lf 131407143526567) (lf 6493992586751244533782) (lf 131407143526567) (lf 131407143526567)) (lf 3441023))) (node (node (node (lf 1597575) (lf 918836587893719098) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 9150539918246993887276) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035209) (lf 1103492970520854566) (lf 128107132035209) (lf 128107132035209)) (node (lf 141303956185273) (lf 127555698294832) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13758472325) (lf 102264782405656) (lf 13758472325) (lf 13758472325)) (node (lf 105564995961004) (lf 7822284278442500816950) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085573321) (lf 675614716802023432) (lf 123709085573321) (lf 123709085573321)) (lf 3522841)) (node (node (lf 117108257235091) (lf 9150539907251877609496) (lf 117108257235091) (lf 117108257235091)) (node (lf 846779546229620890) (lf 8412670166292385923136) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690018385) (lf 7010501415318493364236) (lf 53332690018385) (lf 53332690018385)) (lf 3211601)) (node (node (lf 1302679) (lf 12885934144) (lf 1302679) (lf 1302679)) (node (lf 46734412161093) (lf 1117015860944126048) (lf 46734412161093) (lf 46734412161093)) (node (lf 136355080077512) (lf 1044943975268007958) (lf 136355080077512) (lf 136355080077512)) (lf 83571944275992))) (node (node (node (lf 2483200005) (lf 1035933476472012864) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 100064014286900) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 134705745100848) (lf 44535388921869) (lf 44535388921869)) (node (lf 1720444884563509310) (lf 104465953390654) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1433745) (lf 8412490000317058220056) (lf 1433745) (lf 1433745)) (node (lf 169328347856916) (lf 954863183674900534) (lf 169328347856916) (lf 169328347856916)) (node (lf 48933972254741) (lf 792708307113869320) (lf 48933972254741) (lf 48933972254741)) (lf 3244331)) (node (node (lf 12282175639) (lf 112161729380396) (lf 12282175639) (lf 12282175639)) (node (lf 96114251527134608588390430) (lf 9150503904843137646664) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15369789603) (lf 855760900920426508) (lf 15369789603) (lf 15369789603)) (lf 3424613)) (node (node (lf 1581201) (lf 123159530176596) (lf 1581201) (lf 1581201)) (node (lf 112713432342661) (lf 1103473177297993736) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523735119) (lf 828759099465662500) (lf 8523735119) (lf 8523735119)) (lf 15301959780))) (node (node (node (lf 319495) (lf 1117004866834595916) (lf 319495) (lf 319495)) (node (lf 8707709974640019669132) (lf 109959619084340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 936861435992506508) (lf 1103512763743715396) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3547567) (lf 7674737355146901635140) (lf 3547567) (lf 3547567))) (node (node (lf 3288473609) (lf 7822239225953552613400) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841239) (lf 7379562422871689527354) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769429) (lf 1044943974328483848) (lf 66526963769429) (lf 66526963769429)) (lf 3522871)) (node (node (lf 101715094462601) (lf 15435874356) (lf 101715094462601) (lf 101715094462601)) (node (lf 21475369022) (lf 1117002667207360584) (lf 21475369022) (lf 21475369022)) (node (lf 9003074085041039229124) (lf 1044928581970771988) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359091)) (node (node (lf 11476983971) (lf 136354877866086) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 134702523580428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 855785095410728998) (lf 811059) (lf 811059)) (lf 1008900883859898412)))) (node (node (node (node (lf 286739) (lf 837769595309211702) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 7822320301741961707564) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 134702523777060) (lf 48933166948361) (lf 48933166948361)) (node (lf 2040055) (lf 101166478983210) (lf 2040055) (lf 2040055))) (node (node (lf 614411) (lf 123154363039840) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 1117018059967332404) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 7305541231908302716936) (lf 14966972619) (lf 14966972619)) (node (lf 3178773) (lf 127557308186704) (lf 3178773) (lf 3178773))) (node (node (lf 12013707411) (lf 8412616101106624823320) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115755) (lf 1026922978078392378) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826911) (lf 1044916486805815308) (lf 1826911) (lf 1826911)) (lf 3227975)) (node (node (lf 1220749) (lf 126456320278586) (lf 1220749) (lf 1220749)) (node (lf 5033730115) (lf 9150611997831264501844) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394310) (lf 828759098526138390) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 1105931))) (node (node (node (lf 1335443) (lf 1116994971229945914) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 9150593961442522431532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044949476249747592) (lf 1103512761730449446) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1121531563521933496) (lf 882802289893998640) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 253969) (lf 116558433779736) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 7822320307239519846454) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 6493992579054663139336) (lf 123709085524113) (lf 123709085524113)) (lf 3277083)) (node (node (lf 117108257235077) (lf 1008889887871205400) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548475) (lf 954868682575216704) (lf 1548475) (lf 1548475)) (node (lf 15101321425) (lf 7305658327697637818380) (lf 15101321425) (lf 15101321425)) (lf 3391829)) (node (node (lf 12819095707) (lf 125357748158536) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021381) (lf 1035953267077333092) (lf 55531042021381) (lf 55531042021381)) (node (lf 1630363545429098538) (lf 999881586957287446) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 11543863340))) (node (node (node (lf 10000343173) (lf 918844284206678088) (lf 10000343173) (lf 10000343173)) (node (lf 1351106279510458404) (lf 1026922976333217844) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388872717) (lf 134703463465030) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248821441) (lf 108863999901766) (lf 17248821441) (lf 17248821441))) (node (node (lf 1695883) (lf 774702707247513624) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 8486511180285328752694) (lf 34638307581975) (lf 34638307581975)) (node (lf 16376307860) (lf 936849886690279432) (lf 16376307860) (lf 16376307860)) (lf 3522861)) (node (node (lf 1253401) (lf 126455380754476) (lf 1253401) (lf 1253401)) (node (lf 106115691372719) (lf 9150539933640156676168) (lf 106115691372719) (lf 106115691372719)) (node (lf 1876069) (lf 8191246158425383026700) (lf 1876069) (lf 1876069)) (lf 3391851)) (node (node (lf 15101075609) (lf 136353669906516) (lf 15101075609) (lf 15101075609)) (node (lf 125908377247941) (lf 1103489669972656136) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040902830) (lf 7674638258362913259556) (lf 16040902830) (lf 16040902830)) (lf 868363))) (node (node (node (lf 1368199) (lf 1026937272333533268) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 112157300195380) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 134705745281094) (lf 1695823) (lf 1695823)) (node (lf 3227913) (lf 909834882774548548) (lf 3227913) (lf 3227913))) (node (node (lf 1187981) (lf 819738703521300504) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651925158) (lf 8412580091001303466042) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865689) (lf 8781587002582412951560) (lf 66526426865689) (lf 66526426865689)) (lf 3473723)) (node (node (lf 12416393353) (lf 102266795671606) (lf 12416393353) (lf 12416393353)) (node (lf 12953575613) (lf 954875279644983372) (lf 12953575613) (lf 12953575613)) (node (lf 9003074085041038983332) (lf 101165002588180) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408249)) (node (node (lf 15235113123) (lf 16644030584) (lf 15235113123) (lf 15235113123)) (node (lf 13490512067) (lf 1103512759985618956) (lf 13490512067) (lf 13490512067)) (node (lf 2007267) (lf 936849888703545382) (lf 2007267) (lf 2007267)) (lf 94566456066059)))) (node (node (node (node (lf 1106053) (lf 1008906381418037302) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109417990) (lf 7822338316140471222316) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128106595147973) (lf 134701180977188) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023607) (lf 7674737340853250474026) (lf 2023607) (lf 2023607))) (node (node (lf 1663115) (lf 136348502524010) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 136347898544180) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 7305577260705321746440) (lf 16040845519) (lf 16040845519)) (lf 3326229)) (node (node (lf 801725406134829203) (lf 7822338305145354944536) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1414164371814563866) (lf 8412616123096857378880) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101321423) (lf 6125012663782550487052) (lf 15101321423) (lf 15101321423)) (lf 3408201)) (node (node (lf 1302559) (lf 109964048269376) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 1117009263874359380) (lf 13624713411) (lf 13624713411)) (node (lf 136904835916005) (lf 936849887629803542) (lf 136904835916005) (lf 136904835916005)) (lf 819738704125280280))) (node (node (node (lf 1089541) (lf 900825483422728199) (lf 1089541) (lf 1089541)) (node (lf 102815948431523) (lf 1035922480751755308) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175328513094859710474) (lf 134701583630378) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 2105533) (lf 8191246178216592326704) (lf 2105533) (lf 2105533))) (node (node (lf 647179) (lf 10201415704) (lf 647179) (lf 647179)) (node (lf 3959873587) (lf 9150485880549023481910) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322190992) (lf 747672310840082440) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162407)) (node (node (lf 30238650343447) (lf 1116976278525526040) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564735) (lf 1008911878103760960) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 1044928581433901068) (lf 1859683) (lf 1859683)) (lf 3211615)) (node (node (lf 14966841503) (lf 13422805064) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342723) (lf 1117019159479009382) (lf 112713432342723) (lf 112713432342723)) (node (lf 15906676909) (lf 855768597501820954) (lf 15906676909) (lf 15906676909)) (lf 12885426187))) (node (node (node (lf 11074117765) (lf 1026930675263766600) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577771) (lf 954868679756480564) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871749) (lf 134706147819630) (lf 130305886871749) (lf 130305886871749)) (node (lf 3227907) (lf 15570763864) (lf 3227907) (lf 3227907))) (node (node (lf 1433759) (lf 918817891967991832) (lf 1433759) (lf 1433759)) (node (lf 101717107957927) (lf 1026920777712959542) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577716375) (lf 855758701897170952) (lf 16577716375) (lf 16577716375)) (lf 3309873)) (node (node (lf 48929945329673) (lf 12214255668) (lf 48929945329673) (lf 48929945329673)) (node (lf 7084410014100092207262) (lf 9150593976835685220424) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 195719848296484) (lf 8781559983183671934988) (lf 195719848296484) (lf 195719848296484)) (lf 3309935)) (node (node (lf 2617548835) (lf 15033253984) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 134699301928968) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449747505) (lf 127555698196516) (lf 7449747505) (lf 7449747505)) (lf 1106046))) (node (node (node (lf 9740205138888510980100) (lf 116557293109332) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243499) (lf 1026937269984591924) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 1103512764146368586) (lf 7449747535) (lf 7449747535)) (node (lf 3178765) (lf 1071964470836396100) (lf 3178765) (lf 3178765))) (node (node (lf 11879456905) (lf 8412553050711841521688) (lf 11879456905) (lf 11879456905)) (node (lf 9076653868811560468630) (lf 8265060181606887161914) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426767385) (lf 6051198665889813790732) (lf 66526426767385) (lf 66526426767385)) (lf 3375425)) (node (node (lf 1270031589404983306) (lf 116560447045686) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 141300197744817) (lf 1008918475173527628) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777123) (lf 891794095985967124) (lf 131407277777123) (lf 131407277777123)) (lf 3506553)) (node (node (lf 29140078338053) (lf 1035922479140732972) (lf 29140078338053) (lf 29140078338053)) (node (lf 15503777987) (lf 134702523645972) (lf 15503777987) (lf 15503777987)) (node (lf 1859763) (lf 1071957877524906022) (lf 1859763) (lf 1859763)) (lf 109960223064116))))) (node (node (node (node (node (lf 155653) (lf 126452897726516) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 8264961094718503436332) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964805) (lf 1103512760522489876) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023543) (lf 1044943976341749798) (lf 2023543) (lf 2023543))) (node (node (lf 900799099506311300) (lf 116557293273172) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 1026943867054456884) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 134706147213400) (lf 7449731143) (lf 7449731143)) (node (lf 3326221) (lf 999907975236354118) (lf 3326221) (lf 3326221))) (node (node (lf 1204243) (lf 8265006119719660945432) (lf 1204243) (lf 1204243)) (node (lf 105565532897432) (lf 954865382698156090) (lf 105565532897432) (lf 105565532897432)) (node (lf 1818778) (lf 7010429357724455305228) (lf 1818778) (lf 1818778)) (lf 3547567)) (node (node (lf 1532059) (lf 12214845494) (lf 1532059) (lf 1532059)) (node (lf 12953526449) (lf 112158642618444) (lf 12953526449) (lf 12953526449)) (node (lf 131407277777063) (lf 1044949472692011028) (lf 131407277777063) (lf 131407277777063)) (lf 3359103))) (node (node (node (lf 1138823) (lf 100064618856502) (lf 1138823) (lf 1138823)) (node (lf 819750800901554310) (lf 8412670155297269645356) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107132035269) (lf 134702523793446) (lf 128107132035269) (lf 128107132035269)) (node (lf 25233924184) (lf 882806693846089776) (lf 25233924184) (lf 25233924184))) (node (node (lf 11611021453) (lf 94568200896536) (lf 11611021453) (lf 11611021453)) (node (lf 106114751783085) (lf 8412553067204515938358) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553310987325458780586000) (lf 7010438362724686807048) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3293463)) (node (node (lf 10182981044251920580612) (lf 8412670144302153367576) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 855787295844221098) (lf 8265060184905422045248) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1843297) (lf 693631314334793740) (lf 1843297) (lf 1843297)) (lf 3244363)) (node (node (lf 6375596055) (lf 126456722931776) (lf 6375596055) (lf 6375596055)) (node (lf 1017924579749298371) (lf 1026943868799320160) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 136355080093924) (lf 7674737329858134196246) (lf 136355080093924) (lf 136355080093924)) (lf 1008889888743620632))) (node (node (node (lf 1409392645) (lf 954868683447631936) (lf 1409392645) (lf 1409392645)) (node (lf 837764100167843978) (lf 1008906378532012084) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1679437) (lf 1103492971191943216) (lf 1679437) (lf 1679437)) (node (lf 69826438225983) (lf 127555160703024) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187979) (lf 7379472332187444281368) (lf 1187979) (lf 1187979)) (node (lf 12550824083) (lf 8265096208204882935862) (lf 12550824083) (lf 12550824083)) (node (lf 5704933445) (lf 7231916385199915925512) (lf 5704933445) (lf 5704933445)) (lf 3326247)) (node (node (lf 10256632915856606773254) (lf 102266124582956) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823216705591) (lf 7822338331533634011208) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181492323) (lf 1044931879968833548) (lf 7181492323) (lf 7181492323)) (lf 3490145)) (node (node (lf 1253521) (lf 13691076684) (lf 1253521) (lf 1253521)) (node (lf 125908377182403) (lf 1103463281693196296) (lf 125908377182403) (lf 125908377182403)) (node (lf 8523735147) (lf 7010528450110397169700) (lf 8523735147) (lf 8523735147)) (lf 15033171975))) (node (node (node (lf 1105927) (lf 1026932871938015243) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486564) (lf 1008916274136809524) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 1103496271069052996) (lf 130306155323533) (lf 130306155323533)) (node (lf 3449251) (lf 1044946176975650878) (lf 3449251) (lf 3449251))) (node (node (lf 1140957193) (lf 7084369463003828371480) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 1116992771199942710) (lf 135802102669479) (lf 135802102669479)) (node (lf 16510402710) (lf 7674737322161552801800) (lf 16510402710) (lf 16510402710)) (lf 3506485)) (node (node (lf 101715094462613) (lf 14227767348) (lf 101715094462613) (lf 101715094462613)) (node (lf 860289795624386718) (lf 1035937873914544200) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 130307766132933) (lf 1044919785877618708) (lf 130307766132933) (lf 130307766132933)) (lf 3482023)) (node (node (lf 11476967587) (lf 136354743648356) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 1103472078054785036) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 974947) (lf 127554355396644) (lf 974947) (lf 974947)) (lf 864785690750451723)))) (node (node (node (node (lf 155659) (lf 136347495333899) (lf 155659) (lf 155659)) (node (lf 125355399856260) (lf 837764095804915756) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166964745) (lf 1103473179177041956) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523800679) (lf 7010555475006696325162) (lf 8523800679) (lf 8523800679))) (node (node (lf 106507) (lf 1117015861950873696) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 123153758814260) (lf 11745452199) (lf 11745452199)) (node (lf 14966989007) (lf 6051162634893771505672) (lf 14966989007) (lf 14966989007)) (node (lf 3260687) (lf 1044949476315889738) (lf 3260687) (lf 3260687))) (node (node (lf 1812127763) (lf 7527172385566955733016) (lf 1812127763) (lf 1812127763)) (node (lf 1116998273120780440) (lf 1008908578226700346) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 794709) (lf 7674512144379207122956) (lf 794709) (lf 794709)) (lf 3342661)) (node (node (lf 1548443) (lf 116560715481146) (lf 1548443) (lf 1548443)) (node (lf 9445602264933595545776) (lf 9150593983432754987092) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 127008828350631) (lf 7305649325995941199894) (lf 127008828350631) (lf 127008828350631)) (lf 3473791))) (node (node (node (lf 1204363) (lf 954865381221548043) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 954857687458938924) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 936859236700815496) (lf 1103496269055787046) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1153058410315284712) (lf 1071957878195994672) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 13758734477) (lf 105563317338136) (lf 13758734477) (lf 13758734477)) (node (lf 97318457409680) (lf 8265006136212335362102) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085556937) (lf 7305604282303086018568) (lf 123709085556937) (lf 123709085556937)) (lf 3162395)) (node (node (lf 14295408787) (lf 954846692342661144) (lf 14295408787) (lf 14295408787)) (node (lf 855786745484361882) (lf 8486457142587358347328) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510288977) (lf 7674584201973245181964) (lf 6510288977) (lf 6510288977)) (lf 3244369)) (node (node (lf 1564831) (lf 112163608428616) (lf 1564831) (lf 1564831)) (node (lf 55530505183301) (lf 123153758896224) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076801067) (lf 1044946174291296278) (lf 61030076801067) (lf 61030076801067)) (lf 83572212711448))) (node (node (node (lf 4630683653) (lf 1116998269764829248) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 864793387331960884) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167996997) (lf 1103512762401538096) (lf 5167996997) (lf 5167996997)) (node (lf 1720444884026638398) (lf 127556101013566) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1695889) (lf 8486276976612030644248) (lf 1695889) (lf 1695889)) (node (lf 1387137825643986964) (lf 9150539923744552026166) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5704818709) (lf 1044931879700398088) (lf 5704818709) (lf 5704818709)) (lf 3309867)) (node (node (lf 12282159251) (lf 116559775957036) (lf 12282159251) (lf 12282159251)) (node (lf 106115691405495) (lf 918844283602698312) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504007363) (lf 7453376395475658784780) (lf 15504007363) (lf 15504007363)) (lf 3457381)) (node (node (lf 1843345) (lf 125358553464916) (lf 1843345) (lf 1843345)) (node (lf 125908377215173) (lf 1103478674856214536) (lf 125908377215173) (lf 125908377215173)) (node (lf 69826438324327) (lf 7010555471708161441828) (lf 69826438324327) (lf 69826438324327)) (lf 15436144742))) (node (node (node (lf 581639) (lf 1117004865827602443) (lf 581639) (lf 581639)) (node (lf 8707709976289488437388) (lf 954875276826345524) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027697804) (lf 1103496271203270726) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3383707) (lf 891820484265033796) (lf 3383707) (lf 3383707))) (node (node (lf 5435957257) (lf 8264961083723387158552) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 7527136375461634375738) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332377) (lf 909801897425715208) (lf 53332287332377) (lf 53332287332377)) (lf 3359035)) (node (node (lf 10268876937) (lf 868404) (lf 10268876937) (lf 10268876937)) (node (lf 175926223028272) (lf 8412670172889455689804) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074085041039229092) (lf 792714904183635988) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391859)) (node (node (lf 12013854883) (lf 15436071014) (lf 12013854883) (lf 12013854883)) (node (lf 12027736542807803314182) (lf 1103490769752735756) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 679987) (lf 882806693175001126) (lf 679987) (lf 679987)) (lf 94565113888779)))) (node (node (node (node (lf 548883) (lf 900819990092513334) (lf 548883) (lf 548883)) (node (lf 10846928735012479320070) (lf 8265042159511796252716) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852041) (lf 1103489671851704356) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712130743) (lf 127555698245674) (lf 16712130743) (lf 16712130743))) (node (node (lf 1155211) (lf 1117018061242564708) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 125352782102580) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 630578720528236552) (lf 16040714443) (lf 16040714443)) (node (lf 3195157) (lf 1071971067906162768) (lf 3195157) (lf 3195157))) (node (node (lf 10403111059) (lf 900803495471939608) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 1116994970625966138) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576312652513787934) (lf 8781316788803793485836) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3260743)) (node (node (lf 1548437) (lf 12483117114) (lf 1548437) (lf 1548437)) (node (lf 5570601027) (lf 1026937271729553492) (lf 5570601027) (lf 5570601027)) (node (lf 9076870068535266394278) (lf 792716003695263766) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 100064618266635))) (node (node (node (lf 1597587) (lf 1116994970222805003) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 1008900882987483180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 1103478677137915946) (lf 1663051) (lf 1663051)) (node (lf 1153058410180968632) (lf 8781532981377116962864) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 647185) (lf 123155503644696) (lf 647185) (lf 647185)) (node (lf 3691421747) (lf 8265042165009354391606) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322191048) (lf 828753600028393480) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3293467)) (node (node (lf 14295408773) (lf 1026904285038542872) (lf 14295408773) (lf 14295408773)) (node (lf 12953559213) (lf 8412724209487914467392) (lf 12953559213) (lf 12953559213)) (node (lf 17248821471) (lf 7453232280287582666764) (lf 17248821471) (lf 17248821471)) (lf 3277145)) (node (node (lf 14966579355) (lf 126457259802696) (lf 14966579355) (lf 14966579355)) (node (lf 97926090784102505085681668) (lf 1117018059967381604) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1630363545428901930) (lf 127553415872534) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 425995))) (node (node (node (lf 11074084997) (lf 918844280247222283) (lf 11074084997) (lf 11074084997)) (node (lf 1351106279510458380) (lf 1035930175722176564) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724082885) (lf 134704134553680) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303889002688) (lf 127556637884486) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1302663) (lf 819738698689445912) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578662) (lf 1008906379203444790) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 134154714382484) (lf 101164197281800) (lf 134154714382484) (lf 134154714382484)) (lf 3178801)) (node (node (lf 13745439023113) (lf 11543593004) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691372703) (lf 954873080621727816) (lf 106115691372703) (lf 106115691372703)) (node (lf 195719848542276) (lf 1044943974596919308) (lf 195719848542276) (lf 195719848542276)) (lf 3441003)) (node (node (lf 15101075601) (lf 14228111444) (lf 15101075601) (lf 15101075601)) (node (lf 117111747289221) (lf 1103490769484300296) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040706222) (lf 792723700276658212) (lf 16040706222) (lf 16040706222)) (lf 1138794))) (node (node (node (lf 1630343) (lf 1026937269984591883) (lf 1630343) (lf 1630343)) (node (lf 4228259887) (lf 1117004865827602484) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 1103512763877933126) (lf 5436465227) (lf 5436465227)) (node (lf 3260681) (lf 936856480538820676) (lf 3260681) (lf 3260681))) (node (node (lf 11879456909) (lf 7084387477402337886232) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 9150449853951027707962) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 127552476348424) (lf 66526963769417) (lf 66526963769417)) (lf 3522875)) (node (node (lf 828746454143238280) (lf 105565330604086) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115691389105) (lf 8412724216084984234060) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 855765298966937620) (lf 1892455) (lf 1892455)) (lf 3424633)) (node (node (lf 8338730055520019054755) (lf 837764092583641132) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007083520195) (lf 1103472078591655956) (lf 127007083520195) (lf 127007083520195)) (node (lf 2007219) (lf 101166210547750) (lf 2007219) (lf 2007219)) (lf 100064618266676)))) (node (node (node (node (lf 1138821) (lf 1026920779659116598) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 8265060173910305767468) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 134705745002532) (lf 110514274869385) (lf 110514274869385)) (node (lf 2039929) (lf 1044943976610185258) (lf 2039929) (lf 2039929))) (node (node (lf 1155085) (lf 136347495776267) (lf 1155085) (lf 1155085)) (node (lf 4362477615) (lf 7379535399074901999670) (lf 4362477615) (lf 4362477615)) (node (lf 1712209) (lf 7674512142180183867400) (lf 1712209) (lf 1712209)) (lf 3162391)) (node (node (lf 1220629) (lf 8265060162915189489688) (lf 1220629) (lf 1220629)) (node (lf 1414162721943142426) (lf 900825485704495168) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321423) (lf 6272586616372495335436) (lf 15101321423) (lf 15101321423)) (lf 3490121)) (node (node (lf 2080595991) (lf 112163071557696) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 116556689129556) (lf 15235326147) (lf 15235326147)) (node (lf 128108608659657) (lf 101165136805910) (lf 128108608659657) (lf 128108608659657)) (lf 864774700399067160))) (node (node (node (lf 872488965) (lf 900825483422728203) (lf 872488965) (lf 872488965)) (node (lf 102816082649251) (lf 94566456573996) (lf 102816082649251) (lf 102816082649251)) (node (lf 12175328513094792527882) (lf 134705745051690) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007277) (lf 1044943977012838448) (lf 2007277) (lf 2007277))) (node (node (lf 385031) (lf 136349643374616) (lf 385031) (lf 385031)) (node (lf 12550856883) (lf 900819989488533558) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322158224) (lf 6494019600652427411464) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3211559)) (node (node (lf 84022336846697872777953286) (lf 83571340296216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244535) (lf 8486529200181396406336) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913040483) (lf 828759097855049740) (lf 6913040483) (lf 6913040483)) (lf 3277151)) (node (node (lf 1302681) (lf 116561923440716) (lf 1302681) (lf 1302681)) (node (lf 117111478853827) (lf 126452293779558) (lf 117111478853827) (lf 117111478853827)) (node (lf 15906480301) (lf 1044943975536443418) (lf 15906480301) (lf 15906480301)) (lf 13422878792))) (node (node (node (lf 13221601413) (lf 1035937874518523976) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 1026926274868150324) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 1103490773108179006) (lf 112713566560397) (lf 112713566560397)) (node (lf 3252619) (lf 130854232637528) (lf 3252619) (lf 3252619))) (node (node (lf 1695903) (lf 954846689523826712) (lf 1695903) (lf 1695903)) (node (lf 101717107957911) (lf 9150611981338590085174) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577519767) (lf 7305793433487435923464) (lf 16577519767) (lf 16577519767)) (lf 3375413)) (node (node (lf 1261056275853262856) (lf 12482723892) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 864796144299327662) (lf 1008916276150272072) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 128108474425541) (lf 127552744783884) (lf 128108474425541) (lf 128108474425541)) (lf 3375473)) (node (node (lf 2885984291) (lf 136354475212896) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 1103503963624030216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 24696963152) (lf 7305793448880598712356) (lf 24696963152) (lf 24696963152)) (lf 1032203))) (node (node (node (lf 9740205143286557491204) (lf 116555346771979) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449468971) (lf 1035944469373550644) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 134704133767248) (lf 5302214727) (lf 5302214727)) (node (lf 3195149) (lf 1044946177512521798) (lf 3195149) (lf 3195149))) (node (node (lf 14026940553) (lf 837753100688637976) (lf 14026940553) (lf 14026940553)) (node (lf 106115288719513) (lf 918836585679126586) (lf 106115288719513) (lf 106115288719513)) (node (lf 12691792317210304249880) (lf 6124985642184786214924) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3408193)) (node (node (lf 10404224882845061103626) (lf 123157516910646) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 17248559295) (lf 1026932872340865100) (lf 17248559295) (lf 17248559295)) (node (lf 128108608643271) (lf 8191246162823429537812) (lf 128108608643271) (lf 128108608643271)) (lf 3539321)) (node (node (lf 55528894341157) (lf 1116987273641361452) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503843527) (lf 1103490770289606676) (lf 15503843527) (lf 15503843527)) (node (lf 135256306630834) (lf 882796792335859750) (lf 135256306630834) (lf 135256306630834)) (lf 116557292929076))))) (node (node (node (node (node (lf 286725) (lf 9060565044) (lf 286725) (lf 286725)) (node (lf 94569074278532) (lf 819749697295401004) (lf 94569074278532) (lf 94569074278532)) (node (lf 40136939708425) (lf 1103496267982045206) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523817079) (lf 909818390100131878) (lf 8523817079) (lf 8523817079))) (node (node (lf 900803497552822404) (lf 116556688949259) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879702695) (lf 1035951066443415604) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 134705745477726) (lf 7449862223) (lf 7449862223)) (node (lf 3162383) (lf 127556637098054) (lf 3162383) (lf 3162383))) (node (node (lf 1543675923) (lf 8412580072309605793816) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 9150539925943575281722) (lf 136352328261814) (lf 136352328261814)) (node (lf 14899822746) (lf 7231790286609372577804) (lf 14899822746) (lf 14899822746)) (lf 3178821)) (node (node (lf 12550627475) (lf 105565599039546) (lf 12550627475) (lf 12550627475)) (node (lf 141300197695665) (lf 1117004866230616140) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805324288199) (lf 999880487445659668) (lf 135805324288199) (lf 135805324288199)) (lf 3383707))) (node (node (node (lf 1204359) (lf 864793387331960843) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 8486457131592242069548) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455598217) (lf 1103489671985922086) (lf 114912455598217) (lf 114912455598217)) (node (lf 141303956300009) (lf 891813893100847152) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 13758505101) (lf 10200973336) (lf 13758505101) (lf 13758505101)) (node (lf 106114751766673) (lf 9150422830154240180278) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912858317001) (lf 7305586267904576503816) (lf 114912858317001) (lf 114912858317001)) (lf 3326231)) (node (node (lf 10182981059645284720644) (lf 8486457120597125791768) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 855787295844221082) (lf 918839884214009920) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510338137) (lf 1044919785340747788) (lf 6510338137) (lf 6510338137)) (lf 3293515)) (node (node (lf 6375858207) (lf 12885770304) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 1035951066711900256) (lf 1613893) (lf 1613893)) (node (lf 128108541542600) (lf 891795195497594902) (lf 128108541542600) (lf 128108541542600)) (lf 1026904286984699928))) (node (node (node (lf 2483134469) (lf 1008911878976176192) (lf 2483134469) (lf 2483134469)) (node (lf 837765199679471754) (lf 1026920777309929524) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388921925) (lf 1103496269726875696) (lf 44535388921925) (lf 44535388921925)) (node (lf 1720444884563640414) (lf 1071953475720118320) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1187975) (lf 7822194189957278826520) (lf 1187975) (lf 1187975)) (node (lf 837769598262853778) (lf 8412670160794827784246) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5973385285) (lf 7305703361494888349704) (lf 5973385285) (lf 5973385285)) (lf 3162411)) (node (node (lf 100615582834835) (lf 105564659515436) (lf 100615582834835) (lf 100615582834835)) (node (lf 69823216672815) (lf 8265060189303468556360) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504023779) (lf 127555697999884) (lf 15504023779) (lf 15504023779)) (lf 3514795)) (node (node (lf 1581209) (lf 136353133035596) (lf 1581209) (lf 1581209)) (node (lf 117111747322053) (lf 1103466580228128776) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449960527) (lf 7674611236765148987428) (lf 7449960527) (lf 7449960527)) (lf 15033491552))) (node (node (node (lf 73735) (lf 1035940073541779532) (lf 73735) (lf 73735)) (node (lf 8707655931444491223180) (lf 1026930672914726964) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 134703328460868) (lf 130305886822541) (lf 130305886822541)) (node (lf 3482023) (lf 936853182003937342) (lf 3482023) (lf 3482023))) (node (node (lf 3288473613) (lf 7379517368183718068248) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669463) (lf 100064014712886) (lf 135802102669463) (lf 135802102669463)) (node (lf 135254830006422) (lf 891787498916200456) (lf 135254830006422) (lf 135254830006422)) (lf 3522869)) (node (node (lf 10268893321) (lf 15033172020) (lf 10268893321) (lf 10268893321)) (node (lf 1581121) (lf 1117002666804592712) (lf 1581121) (lf 1581121)) (node (lf 128108474179749) (lf 6493992585651732906004) (lf 128108474179749) (lf 128108474179749)) (lf 3506545)) (node (node (lf 12013838499) (lf 15301853284) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 1103475376589717516) (lf 1630279) (lf 1630279)) (node (lf 974899) (lf 828755801064947750) (lf 974899) (lf 974899)) (lf 918828887084204043)))) (node (node (node (node (lf 286731) (lf 136348770959412) (lf 286731) (lf 286731)) (node (lf 1026915284114751620) (lf 7822284272944942678060) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852101) (lf 1103475378200330276) (lf 48933703852101) (lf 48933703852101)) (node (lf 8523800631) (lf 1044931881982099498) (lf 8523800631) (lf 8523800631))) (node (node (lf 221195) (lf 1117015860944044043) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 1035953265466703924) (lf 12819226795) (lf 12819226795)) (node (lf 16040730831) (lf 6272523563778688778248) (lf 16040730831) (lf 16040730831)) (node (lf 3293455) (lf 127556905533514) (lf 3293455) (lf 3293455))) (node (node (lf 3422773267) (lf 7822320290746845429784) (lf 3422773267) (lf 3422773267)) (node (lf 136352328261784) (lf 9150593969139103825978) (lf 136352328261784) (lf 136352328261784)) (node (lf 794701) (lf 666609716570521612) (lf 794701) (lf 794701)) (lf 3162439)) (node (node (lf 10403094669) (lf 123157785346106) (lf 10403094669) (lf 10403094669)) (node (lf 1597507) (lf 1008922873220038740) (lf 1597507) (lf 1597507)) (node (lf 135805726941351) (lf 828753600967917590) (lf 135805726941351) (lf 135805726941351)) (lf 3539327))) (node (node (node (lf 1335435) (lf 954865384912748602) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 8412724198492798189612) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 134701315194918) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9445854497302812360888) (lf 7305793455477668479024) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7527046280383705464964) (lf 109961363914776) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105564995960976) (lf 8412580088802280210486) (lf 105564995960976) (lf 105564995960976)) (node (lf 114912724066449) (lf 693629115311538184) (lf 114912724066449) (lf 114912724066449)) (lf 3195163)) (node (node (lf 10268876933) (lf 8412724187497681911832) (lf 10268876933) (lf 10268876933)) (node (lf 12953559227) (lf 954868681233039424) (lf 12953559227) (lf 12953559227)) (node (lf 1585320401457315920) (lf 1044925282898968588) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342673)) (node (node (lf 1826975) (lf 116561655005256) (lf 1826975) (lf 1826975)) (node (lf 55531042054213) (lf 1117015861346893920) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076604459) (lf 936831191771381782) (lf 61030076604459) (lf 61030076604459)) (lf 1116976279532273688))) (node (node (node (lf 4630814725) (lf 1116998270033264704) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 954865381221548084) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 134702926594110) (lf 42336231399437) (lf 42336231399437)) (node (lf 17249018081) (lf 1071961177267748926) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302667) (lf 774702705905336344) (lf 1302667) (lf 1302667)) (node (lf 169328347742228) (lf 954863185017077814) (lf 169328347742228) (lf 169328347742228)) (node (lf 12544182333624451366932) (lf 855785093397463048) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3391789)) (node (node (lf 12282224791) (lf 123156845821996) (lf 12282224791) (lf 12282224791)) (node (lf 106115691405487) (lf 8265096218100487585864) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007331) (lf 7674737324360576057356) (lf 15504007331) (lf 15504007331)) (lf 3539301)) (node (node (lf 1843393) (lf 126458065109076) (lf 1843393) (lf 1843393)) (node (lf 117111478853765) (lf 134702523547656) (lf 117111478853765) (lf 117111478853765)) (node (lf 110621361574202983892762670) (lf 7231916400593078714404) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 15435874315))) (node (node (node (lf 1122439) (lf 112158642372615) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 1008918473160097844) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 134703462678598) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3178761) (lf 8191246189211708604484) (lf 3178761) (lf 3178761))) (node (node (lf 5436219409) (lf 8412535036313332006936) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322647) (lf 7822284280641524072506) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865737) (lf 936823495189987336) (lf 66526426865737) (lf 66526426865737)) (lf 3391803)) (node (node (lf 12416393365) (lf 16643981364) (lf 12416393365) (lf 12416393365)) (node (lf 21475369008) (lf 954875278302806092) (lf 21475369008) (lf 21475369008)) (node (lf 9003056068993060733092) (lf 1044931880505704468) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3252619)) (node (node (lf 15235080355) (lf 16643981418) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106405347334) (lf 1103496267310956556) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1666396739890462770) (lf 891813892429758502) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1116987274648551468)))) (node (node (node (node (lf 548899) (lf 954863185621057590) (lf 548899) (lf 548899)) (node (lf 10847144907794593103878) (lf 9150485875051465343020) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12101460473106039095364) (lf 1103490771363348516) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2023655) (lf 7305793452179133595690) (lf 2023655) (lf 2023655))) (node (node (lf 1269899) (lf 1117019160485757030) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 126450951569460) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 828743704423596040) (lf 14966972615) (lf 14966972615)) (node (lf 3227925) (lf 1071984268622544976) (lf 3227925) (lf 3227925))) (node (node (lf 12013723795) (lf 9150485864056349065240) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629418) (lf 7822320312737077985344) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1576329145188204574) (lf 7305586270103599759372) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3293511)) (node (node (lf 1548429) (lf 136351925076026) (lf 1548429) (lf 1548429)) (node (lf 5033746499) (lf 1035944469642133588) (lf 5033746499) (lf 5033746499)) (node (lf 9076843046387410583718) (lf 1044931880639922198) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 10201653272))) (node (node (node (lf 1597603) (lf 1116994971498381370) (lf 1597603) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 1026915281496997932) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12175202411205714526218) (lf 1103489672254357546) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2105589) (lf 7674737344151785357360) (lf 2105589) (lf 2105589))) (node (node (lf 253963) (lf 125354526933016) (lf 253963) (lf 253963)) (node (lf 3959857203) (lf 8412616117599299239990) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 7305658325498614562824) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3326235)) (node (node (lf 954846693886673028) (lf 1026904286380720152) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1581245) (lf 1008911876761583680) (lf 1581245) (lf 1581245)) (node (lf 17248821457) (lf 7010528436916257636364) (lf 17248821457) (lf 17248821457)) (lf 3342681)) (node (node (lf 12819095703) (lf 13422641224) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 125352782151780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630361895557480490) (lf 828753601236353050) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 12214919222))) (node (node (node (lf 13221568645) (lf 954873077803057163) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 102263037575220) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323595) (lf 16443179096) (lf 130306155323595) (lf 130306155323595)) (node (lf 3187075) (lf 114361558040656) (lf 3187075) (lf 3187075))) (node (node (lf 1433735) (lf 864774695634239512) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578646) (lf 9150593966940080570422) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577716423) (lf 127555697967112) (lf 16577716423) (lf 16577716423)) (lf 3211569)) (node (node (lf 48929945346069) (lf 136350985551916) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015911309487) (lf 8412724213885960978504) (lf 105015911309487) (lf 105015911309487)) (node (lf 195719848542244) (lf 7674755338759085572108) (lf 195719848542244) (lf 195719848542244)) (lf 3457387)) (node (node (lf 1008911880251703440) (lf 125359358771296) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 125907840311429) (lf 1103492968507588616) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407076245678) (lf 1044931881579446308) (lf 131407076245678) (lf 131407076245678)) (lf 16644104312))) (node (node (node (lf 9739988966106397196292) (lf 1026937272601968724) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449485359) (lf 112158642372660) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 1103496271471706186) (lf 5436465223) (lf 5436465223)) (node (lf 3293449) (lf 999906875724726340) (lf 3293449) (lf 3293449))) (node (node (lf 14026940557) (lf 7822257240352062128152) (lf 14026940557) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 900822188511789114) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287234073) (lf 5534689831825006821388) (lf 53332287234073) (lf 53332287234073)) (lf 3309887)) (node (node (lf 1269787) (lf 109963377180726) (lf 1269787) (lf 1269787)) (node (lf 12953575609) (lf 1008918473831350348) (lf 12953575609) (lf 12953575609)) (node (lf 61029808136231) (lf 1044939577087213588) (lf 61029808136231) (lf 61029808136231)) (lf 3449251)) (node (node (lf 1351717) (lf 954857684640104492) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 1103473178103300116) (lf 13893181639) (lf 13893181639)) (node (lf 2023651) (lf 999900283486847014) (lf 2023651) (lf 2023651)) (lf 102263909990452)))) (node (node (node (node (lf 1204357) (lf 1116992772206690358) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 9150503889449974857772) (lf 127005338427555) (lf 127005338427555)) (node (lf 128107132035271) (lf 1103512761596231716) (lf 128107132035271) (lf 128107132035271)) (node (lf 206716307161176) (lf 1044946175633473578) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 9887652990688889487364) (lf 136348770959466) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362477613) (lf 7527109351664846848054) (lf 4362477613) (lf 4362477613)) (node (lf 5436448841) (lf 666607517547266056) (lf 5436448841) (lf 5436448841)) (lf 3211543)) (node (node (lf 46730922074131) (lf 8412634115505134338072) (lf 46730922074131) (lf 46730922074131)) (node (lf 105016045559979) (lf 9150485886046581620800) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101321375) (lf 7231817308207136849932) (lf 15101321375) (lf 15101321375)) (lf 3539273)) (node (node (lf 4228112411) (lf 116561118134336) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 1117009264277127252) (lf 13624729795) (lf 13624729795)) (node (lf 136904835915977) (lf 127555698081814) (lf 136904835915977) (lf 136904835915977)) (lf 900803497418096664))) (node (node (node (lf 1409359877) (lf 918839882200645643) (lf 1409359877) (lf 1409359877)) (node (lf 6862972516324592599178) (lf 900819985864507444) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893214411) (lf 134702523875376) (lf 13893214411) (lf 13893214411)) (node (lf 2007229) (lf 1044946176036126768) (lf 2007229) (lf 2007229))) (node (node (lf 647199) (lf 10201579544) (lf 647199) (lf 647199)) (node (lf 12282388643) (lf 7822338321638029361206) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229187940496) (lf 7674611221371986198536) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3227943)) (node (node (lf 10256524826167014998022) (lf 1116976278928293912) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35738356244511) (lf 1026926275271098432) (lf 35738356244511) (lf 35738356244511)) (node (lf 7181475939) (lf 7010555458514021908492) (lf 7181475939) (lf 7181475939)) (lf 3318163)) (node (node (lf 1581215) (lf 123158993305676) (lf 1581215) (lf 1581215)) (node (lf 125907571876035) (lf 1117019159881777254) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307430383788) (lf 6494001601647080685604) (lf 130307430383788) (lf 130307430383788)) (lf 13422911560))) (node (node (node (lf 11074183301) (lf 1117002667811340360) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511141) (lf 1116998268757737524) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886871693) (lf 1103496270666399806) (lf 130305886871693) (lf 130305886871693)) (node (lf 3260675) (lf 130857454469230) (lf 3260675) (lf 3260675))) (node (node (lf 1695919) (lf 1008889885857579032) (lf 1695919) (lf 1695919)) (node (lf 105015777091751) (lf 1026920779055136822) (lf 105015777091751) (lf 105015777091751)) (node (lf 16510599366) (lf 7674728314962298044424) (lf 16510599366) (lf 16510599366)) (lf 3391797)) (node (node (lf 1261056275853246472) (lf 12885426228) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 864796144299327646) (lf 1026930673317609544) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 128108474425509) (lf 828744804740546580) (lf 128108474425509) (lf 128108474425509)) (lf 3408241)) (node (node (lf 3422855203) (lf 15033417824) (lf 3422855203) (lf 3422855203)) (node (lf 8412634141899923931268) (lf 134705744773128) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 24696963120) (lf 7674737337554715590692) (lf 24696963120) (lf 24696963120)) (lf 94561490010123))) (node (node (node (lf 9740205143287027277830) (lf 116557561544788) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228243495) (lf 116555346772020) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 134705745363024) (lf 6375989323) (lf 6375989323)) (node (lf 3244301) (lf 936857580050448454) (lf 3244301) (lf 3244301))) (node (node (lf 1450129) (lf 7379562404179991855128) (lf 1450129) (lf 1450129)) (node (lf 136902151184567) (lf 918836587021303866) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691900403601361141784) (lf 6272559594774731063308) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3440961)) (node (node (lf 1302683) (lf 125356540198966) (lf 1302683) (lf 1302683)) (node (lf 106115557171377) (lf 1035940071595622476) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608643239) (lf 1044943975133790228) (lf 128108608643239) (lf 128108608643239)) (lf 3187075)) (node (node (lf 10773132750418740527108) (lf 94566456131628) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8486430125394151096454) (lf 1103496267847827476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2040053) (lf 7674737338654227218470) (lf 2040053) (lf 2040053)) (lf 123154362794036))))) (node (node (node (node (node (lf 548869) (lf 9329000500) (lf 548869) (lf 548869)) (node (lf 125355869642914) (lf 7822257251347178405932) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852103) (lf 134705744887830) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121147495) (lf 936839987864404006) (lf 8121147495) (lf 8121147495))) (node (node (lf 900803498022609030) (lf 1026943869403299936) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12819243183) (lf 123152416636980) (lf 12819243183) (lf 12819243183)) (node (lf 14027448523) (lf 134706148212846) (lf 14027448523) (lf 14027448523)) (node (lf 3211535) (lf 1044957172628963398) (lf 3211535) (lf 3211535))) (node (node (lf 1812111379) (lf 864774698452910104) (lf 1812111379) (lf 1812111379)) (node (lf 1116998273120780440) (lf 954865384040333370) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1654938) (lf 7305577262904345001996) (lf 1654938) (lf 1654938)) (lf 3195205)) (node (node (lf 1269909) (lf 109963645616186) (lf 1269909) (lf 1269909)) (node (lf 17248559289) (lf 8412724220483030745172) (lf 17248559289) (lf 17248559289)) (node (lf 128108608413863) (lf 127553281654804) (lf 128108608413863) (lf 128108608413863)) (lf 3408255))) (node (node (node (lf 1335431) (lf 918836583665713159) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 954857686116761644) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 1103490771497566246) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905775456441) (lf 936849889374634032) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11610988677) (lf 100065759117336) (lf 11610988677) (lf 11610988677)) (node (lf 864788446912544912) (lf 7379562420672666271798) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085573325) (lf 7674521149379438624776) (lf 123709085573325) (lf 123709085573325)) (lf 3490073)) (node (node (lf 10268876947) (lf 954846691000483864) (lf 10268876947) (lf 10268876947)) (node (lf 855787295844155546) (lf 8265096213702441074752) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510338129) (lf 8781343810401557757964) (lf 6510338129) (lf 6510338129)) (lf 3342667)) (node (node (lf 1302683) (lf 136352327729216) (lf 1302683) (lf 1302683)) (node (lf 55531042021443) (lf 1035951068054077536) (lf 55531042021443) (lf 55531042021443)) (node (lf 136355080093896) (lf 8191246163922941165590) (lf 136355080093896) (lf 136355080093896)) (lf 1035911486239457304))) (node (node (node (lf 4630618117) (lf 1026926277485690944) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 1116992771199516724) (lf 1417261) (lf 1417261)) (node (lf 5436448843) (lf 134701986283568) (lf 5436448843) (lf 5436448843)) (node (lf 1720444884563640382) (lf 891817192172601406) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1302673) (lf 8264916047727113371672) (lf 1302673) (lf 1302673)) (node (lf 169328347856932) (lf 8486457137089800208438) (lf 169328347856932) (lf 169328347856932)) (node (lf 5973385237) (lf 7674638242969750470664) (lf 5973385237) (lf 5973385237)) (lf 3195179)) (node (node (lf 10268893331) (lf 109962706092076) (lf 10268893331) (lf 10268893331)) (node (lf 69823216672799) (lf 918844282260521032) (lf 69823216672799) (lf 69823216672799)) (node (lf 15369789635) (lf 1071957875780075532) (lf 15369789635) (lf 15369789635)) (lf 3391845)) (node (node (lf 1843353) (lf 13691240524) (lf 1843353) (lf 1843353)) (node (lf 125907840344261) (lf 1103472077786349576) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523735143) (lf 1044928583044513828) (lf 8523735143) (lf 8523735143)) (lf 15033524320))) (node (node (node (lf 188423) (lf 112157300195339) (lf 188423) (lf 188423)) (node (lf 8707709976289488486540) (lf 1117002666804314164) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027697860) (lf 134705745264708) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3514795) (lf 1044949475510583358) (lf 3514795) (lf 3514795))) (node (node (lf 5435957261) (lf 7527091320773662916632) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841255) (lf 1116992771602710582) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332425) (lf 8191246156226359771144) (lf 53332287332425) (lf 53332287332425)) (lf 3359031)) (node (node (lf 12416393367) (lf 15301640244) (lf 12416393367) (lf 12416393367)) (node (lf 175926223028272) (lf 109959619362888) (lf 175926223028272) (lf 175926223028272)) (node (lf 130307497435301) (lf 828753600833699860) (lf 130307497435301) (lf 130307497435301)) (lf 3539313)) (node (node (lf 15235063971) (lf 15435907174) (lf 15235063971) (lf 15235063971)) (node (lf 12027628456416746422278) (lf 1103478675124649996) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 811091) (lf 828759099599880230) (lf 811091) (lf 811091)) (lf 1008900883591462956)))) (node (node (node (node (lf 548875) (lf 9329164340) (lf 548875) (lf 548875)) (node (lf 125355869642884) (lf 8265006130714777223212) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535120437257) (lf 1103478676735262756) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712130791) (lf 855785095679164458) (lf 16712130791) (lf 16712130791))) (node (node (lf 352267) (lf 1117015862219309152) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 125351439925300) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 6493884492663606050824) (lf 13893198023) (lf 13893198023)) (node (lf 3326223) (lf 999913472794493008) (lf 3326223) (lf 3326223))) (node (node (lf 10134659219) (lf 8265042148516679974936) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 1008908579568877626) (lf 1531963) (lf 1531963)) (node (lf 696397) (lf 8191020978444014092300) (lf 696397) (lf 696397)) (lf 3211591)) (node (node (lf 12684845205) (lf 125356808634426) (lf 12684845205) (lf 12684845205)) (node (lf 4765294659) (lf 1026937270387376212) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 1044928582104989718) (lf 131407143297191) (lf 131407143297191)) (lf 83571943604235))) (node (node (node (lf 1597579) (lf 1008908580441292858) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 1008900881645305900) (lf 58827831877675) (lf 58827831877675)) (node (lf 1044945627757707400) (lf 134705745018918) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1153058410315284664) (lf 7674728336952530599984) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 139275) (lf 112160387203096) (lf 139275) (lf 139275)) (node (lf 105564995944592) (lf 9150449851752004452406) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085556881) (lf 6272631650169745866760) (lf 123709085556881) (lf 123709085556881)) (lf 3244315)) (node (node (lf 14295441557) (lf 9150593950447406153752) (lf 14295441557) (lf 14295441557)) (node (lf 12685107373) (lf 9150539929242110165056) (lf 12685107373) (lf 12685107373)) (node (lf 141302345490641) (lf 828753600296828940) (lf 141302345490641) (lf 141302345490641)) (lf 3277139)) (node (node (lf 10671579287) (lf 123158724870216) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 1035953265735155812) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545429098570) (lf 1044949472826228758) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 83571944439832))) (node (node (node (lf 9463472261) (lf 105562176995392) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 1008908577555300404) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448837) (lf 134703329247300) (lf 5436448837) (lf 5436448837)) (node (lf 17249018049) (lf 936857586492899398) (lf 17249018049) (lf 17249018049))) (node (node (lf 1433739) (lf 9150359763266782461976) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 8412724203990356328502) (lf 1499191) (lf 1499191)) (node (lf 16376307908) (lf 891813890416492552) (lf 16376307908) (lf 16376307908)) (lf 3457325)) (node (node (lf 6715326495144419672198) (lf 125355869110316) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115691405471) (lf 954873079279550536) (lf 106115691405471) (lf 106115691405471)) (node (lf 1035953273856082082) (lf 891789697939456012) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3457383)) (node (node (lf 12953264273) (lf 14227947604) (lf 12953264273) (lf 12953264273)) (node (lf 125907571875973) (lf 1103486371437723656) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040902862) (lf 7305703376888051138596) (lf 16040902862) (lf 16040902862)) (lf 15436177510))) (node (node (node (lf 1237127) (lf 1008922873824018516) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 1026932871938015284) (lf 3288719403) (lf 3288719403)) (node (lf 1062963875027648652) (lf 1103503967784779846) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3211529) (lf 1044943978355015748) (lf 3211529) (lf 3211529))) (node (node (lf 9731940489) (lf 819738702179123224) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 8265006138411358617658) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972287513) (lf 1044949471886704648) (lf 48933972287513) (lf 48933972287513)) (lf 3440955)) (node (node (lf 101715094446217) (lf 1032244) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691421873) (lf 9150539935839179931724) (lf 106115691421873) (lf 106115691421873)) (node (lf 9003074083391570215076) (lf 891813891221798932) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375481)) (node (node (lf 12013887651) (lf 1032298) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 134705744805900) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023669) (lf 909828290939273254) (lf 2023669) (lf 2023669)) (lf 1116987274916986924)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954863185889493046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 900814491930394668) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455614661) (lf 1103496268921569316) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781943) (lf 7674728333653995716650) (lf 16577781943) (lf 16577781943))) (node (node (lf 1400971) (lf 126453166358630) (lf 1400971) (lf 1400971)) (node (lf 8781505959783715651750) (lf 126452293746740) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714439) (lf 7010429355525432049672) (lf 16040714439) (lf 16040714439)) (node (lf 3277077) (lf 130857453863000) (lf 3277077) (lf 3277077))) (node (node (lf 12013756563) (lf 900803496814116888) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629402) (lf 8265042170506912530496) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1843423) (lf 1044917586317459468) (lf 1843423) (lf 1843423)) (lf 3342663)) (node (node (lf 103364428988556) (lf 12483280954) (lf 103364428988556) (lf 103364428988556)) (node (lf 13356277955) (lf 1035944470984310868) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 855785094336987158) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 10201686040))) (node (node (node (lf 7158066364012550996100) (lf 102263642112058) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 1035922479409578028) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291179273090748661770) (lf 1103490771766001706) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105581) (lf 891809489148756016) (lf 2105581) (lf 2105581))) (node (node (lf 385035) (lf 126454038577176) (lf 385035) (lf 385035)) (node (lf 3557187603) (lf 900819988146356278) (lf 3557187603) (lf 3557187603)) (node (lf 941365585509941392) (lf 7674593206973476683784) (lf 941365585509941392) (lf 941365585509941392)) (lf 3195173)) (node (node (lf 1237015) (lf 1035911485635477528) (lf 1237015) (lf 1237015)) (node (lf 1548461) (lf 9150593972437638709312) (lf 1548461) (lf 1548461)) (node (lf 140752589668560) (lf 7453250294686092181516) (lf 140752589668560) (lf 140752589668560)) (lf 3162463)) (node (node (lf 14966579351) (lf 136352864600136) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115941660810297348) (lf 1117018060370149476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676941) (lf 101165405241370) (lf 15906676941) (lf 15906676941)) (lf 12886007872))) (node (node (node (lf 10000375941) (lf 1008916277022687304) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 900825483422728244) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 16443572408) (lf 114912724082829) (lf 114912724082829)) (node (lf 3195139) (lf 127557308973136) (lf 3195139) (lf 3195139))) (node (node (lf 1695879) (lf 900803493190074392) (lf 1695879) (lf 1695879)) (node (lf 11437512780695877238806) (lf 1008906380545622070) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14966907031) (lf 1071957875511640072) (lf 14966907031) (lf 14966907031)) (lf 3244337)) (node (node (lf 48929945346057) (lf 11543756844) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911309471) (lf 1008916274808094792) (lf 105015911309471) (lf 105015911309471)) (node (lf 1603336999258325028) (lf 1044946173620207628) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3285391)) (node (node (lf 1335331) (lf 126458870415456) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 1103496267042521096) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407076245678) (lf 855785095276511268) (lf 131407076245678) (lf 131407076245678)) (lf 16643981323))) (node (node (node (lf 79791760533807327459983364) (lf 1035944471588290644) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154468903) (lf 1008922871206674484) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 134705745313866) (lf 6376005711) (lf 6376005711)) (node (lf 3326217) (lf 127556502880324) (lf 3326217) (lf 3326217))) (node (node (lf 1187977) (lf 8264979098121896673304) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651826838) (lf 7822338323837052616762) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769369) (lf 5682263784414951669772) (lf 66526963769369) (lf 66526963769369)) (lf 3350935)) (node (node (lf 10404224882845061103626) (lf 112162400469046) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953575601) (lf 9150593979034708475980) (lf 12953575601) (lf 12953575601)) (node (lf 13208400242012121219110) (lf 7674737328758622568468) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473785)) (node (node (lf 55528894275619) (lf 1008900880973856812) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503794375) (lf 1103478675661520916) (lf 15503794375) (lf 15503794375)) (node (lf 2023603) (lf 127555698212902) (lf 2023603) (lf 2023603)) (lf 105562444922932)))) (node (node (node (node (lf 1335429) (lf 1116992771199516683) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 918828890439909420) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455614601) (lf 1103475378334548006) (lf 114912455614601) (lf 114912455614601)) (node (lf 25233924214) (lf 127554758049834) (lf 25233924214) (lf 25233924214))) (node (node (lf 9887797105876965343236) (lf 136348502573176) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4362477585) (lf 7822257256844736544822) (lf 4362477585) (lf 4362477585)) (node (lf 6510223437) (lf 8191020976244990836744) (lf 6510223437) (lf 6510223437)) (lf 3227927)) (node (node (lf 46730922074117) (lf 9150503878454858579992) (lf 46730922074117) (lf 46730922074117)) (node (lf 105015911276699) (lf 900825487046672448) (lf 105015911276699) (lf 105015911276699)) (node (lf 1827023) (lf 7305604284502109274124) (lf 1827023) (lf 1827023)) (lf 3162443)) (node (node (lf 6375596059) (lf 123158187999296) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 1026943867457142880) (lf 15235342531) (lf 15235342531)) (node (lf 136904835899593) (lf 1071957876451164182) (lf 136904835899593) (lf 136904835899593)) (lf 900803497686532120))) (node (node (node (lf 2483101701) (lf 954868683179196480) (lf 2483101701) (lf 2483101701)) (node (lf 783720904639398026) (lf 918834384642424884) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13758980291) (lf 1103489672657010736) (lf 13758980291) (lf 13758980291)) (node (lf 1941693) (lf 936845485422542896) (lf 1941693) (lf 1941693))) (node (node (lf 647215) (lf 774702702281457688) (lf 647215) (lf 647215)) (node (lf 12282388627) (lf 8265060179407863906358) (lf 12282388627) (lf 12282388627)) (node (lf 1522262859110170642) (lf 765686709349597192) (lf 1522262859110170642) (lf 1522262859110170642)) (lf 3260711)) (node (node (lf 10256632912558071889926) (lf 11543150636) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 69823350956091) (lf 1026926276613275712) (lf 69823350956091) (lf 69823350956091)) (node (lf 6778806339) (lf 7305703363693911605260) (lf 6778806339) (lf 6778806339)) (lf 3342687)) (node (node (lf 1843359) (lf 125358016593996) (lf 1843359) (lf 1843359)) (node (lf 117111747289283) (lf 136347898544234) (lf 117111747289283) (lf 117111747289283)) (node (lf 1957999) (lf 828753601907441700) (lf 1957999) (lf 1957999)) (lf 13690830855))) (node (node (node (lf 13221666949) (lf 109960223506504) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 918844280247222324) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 134705745215550) (lf 130306155323589) (lf 130306155323589)) (node (lf 3318163) (lf 882809986475393086) (lf 3318163) (lf 3318163))) (node (node (lf 7600842271574581133446) (lf 1026904284635496472) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091735) (lf 1035927976967716918) (lf 105015777091735) (lf 105015777091735)) (node (lf 14899789974) (lf 882780299661443080) (lf 14899789974) (lf 14899789974)) (lf 3424565)) (node (node (lf 10268893333) (lf 13422362676) (lf 10268893333) (lf 10268893333)) (node (lf 864796144299262110) (lf 1026930674659786824) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 130307497681093) (lf 7010438369321756573716) (lf 130307497681093) (lf 130307497681093)) (lf 3441009)) (node (node (lf 2886000675) (lf 126459138850916) (lf 2886000675) (lf 2886000675)) (node (lf 8412670170696942895236) (lf 1103512759717183496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 202317522141232) (lf 891802892078989348) (lf 202317522141232) (lf 202317522141232)) (lf 94567328546860))) (node (node (node (lf 684626317392527492) (lf 1117009264881107028) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449468967) (lf 1117009263874179124) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 1103512764549021776) (lf 7449731147) (lf 7449731147)) (node (lf 3260685) (lf 8191291226307494019142) (lf 3260685) (lf 3260685))) (node (node (lf 1712273) (lf 7527136356769936703512) (lf 1712273) (lf 1712273)) (node (lf 136901614297241) (lf 8265096210403906191418) (lf 136901614297241) (lf 136901614297241)) (node (lf 14966939803) (lf 6493920523659648335884) (lf 14966939803) (lf 14966939803)) (lf 3473729)) (node (node (lf 12550627475) (lf 12214681654) (lf 12550627475) (lf 12550627475)) (node (lf 12953559225) (lf 1035940072937799756) (lf 12953559225) (lf 12953559225)) (node (lf 135805726957799) (lf 7674755343157132083220) (lf 135805726957799) (lf 135805726957799)) (lf 3219847)) (node (node (lf 10773348923200854310916) (lf 7527091331768779194412) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1646665) (lf 134700107235348) (lf 1646665) (lf 1646665)) (node (lf 2007269) (lf 891803991590617126) (lf 2007269) (lf 2007269)) (lf 123154631229492))))))
set_option maxRecDepth 524288 in
private def p27431 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3fee0808ff98916037a7fbc6b901413efe0a7801d1f0501fe0b0807e8d3f0a2415646978eae1a5a344c06501820194344876d0d3e3efc09d4fd789263f5a7fac94512860cfc4ab4ff3872a3cf2388c0c10d121db43888fca9fe31c343364fef8ece1c0c380836c9fdb042c0cd8f4e9fc3110c25b468581821a14344877d0eda19b43888fe100f13f061ca8fc09ea73d4c0604feb84ee3c927f4c1011fc93f9e38787218efe1c827f2c0970506037a7f1c06501821a143be866d00f200141204fe1800e0f9a7efc0f31fbb01c414280de9fb7103c2514fb985263ee27ecc0fd01bd3f5e14985d29e630b447984fd585a23d3a7e9c03b01413f4606582ac9f9f19c43644fcd88e601941ca840907d13f0e7e180c09f97019420483ec9f93124c2e94fc781e2037a7e2c28f0ba53f0e344867100f11a3e34780c08a2b190c28a4fc18b5a10ea7dfc2cf0445196e032865a9f331a140604241848208523b5c7810ed617b2360c09d1f321b024b8c33f12e13ef6032803f00e93eee06d80d90ba53ee62c785d68693066406380d90c860d241b282ac9ebf160c2eb4f3180ca3d7c39e86c1042600440028f309ebf019433a86a31ebd3d4e7a982189f6f031c06c82ac9f6b3d5c3574f39802e030479c86568d971cf43654fb381ba12ea384c76d0e113ec60f182669f5f043c7be47178dee1c5a35cc6b90181096e02c825b1e77078c10246878d0e03020bbc31301823cec0bb4fad82da0c327d5c06501c6027403b8fa98ce219f2118c31304611d8603887609f4f0a1c1af4fa5811e08c236ec7810db93e8e19f83669f431c0431187030ef51bb63c086ec9f3f0e0c1784f9d81fa0ab27cdc6cb1f331cf43404f97850a0ab27cac7730df93e4e02c81969f230ad416486e50e061dec1ae4761850a1d82782c41d096d1bae78286ea8ee71dd43b9468d8d1a03027c7cf7305911cc63c087309f1b0ad41644f8b856a0c5a784cf090dd53e2615a82c69f0f06c41b14f8585720d0c18b47838f0a1e0c32446938d261dfc3374f8381ee059403f4f81891a037a7bfc2950ba53df603781b505be053a362c77d0d893dee4f385c313d53de60ef857504351af63b686bc8ce31db43384f7180d23dc209ec06702793d3e0338f4e9eef1e143754f75858e3dce78a861e9dbf014476f4f71807a01d236ec6dd058d19ee3bf867a9ec7023c03481df1ec608cc7b7c6bb1edb1dfc3634f539ea61af27a6c0691ec51ae6342877d0cf1197e2e18a388cab1ae436086550cbe19b438a8f4c9ed71a24060465b81821a1434486550cb619b43888f4d9e9a01e27b4c0c107d21a247b3c76d0e213d96360873d0e293d8e0ef82149ec30e541f74f5f80ea000c09d4ec580a63b127aec09d054219ec7adc77f0da93d6604c848701bd3d467a880c09eaf1db434f4f558b8622f27a9c76d0d113d463458edb02753d3e06086890cb61a7c0a146d98cbe1b627a6c00707d11a6e3be869a9e6f019c79b4f4b82a201fa7a4c0751e470304791866c8d631d5c3584f4782d2138a797cf2f0d713d160cd813a9e87166c1054f418efa1ae279fc06d00fd1ab63bf86ac8e1b1df43864f3d81821a2432d871107cd3cee3568f398efe1a1a79bc10b1e6b0304344865b0d3e04f2799c10f029d1a8635087570d7d3cc609d80750d363cbe3be866c9e5b1dfc3494f2b883e1372107c097041d3ca632f86c09e4f1e1c3a8c7810ea1090636080c10cbe1a32107c28d0481081e103801f041d3c960ef82128da70a8406086d31e471df43424f21818e03241b14f1f80e20a443b0c1e10445021603680848ccb19943b04f1d8c0a19ac3234f1b804200d41024eb580aa3ad2752c6051d490d76302861e86b70d7406c835a8dd318041e284ce8cd319a43744eff9dfe1baa78cc6010c5d07b60f581ed0bf53c5e2fe859d0c5519ae33587828c9318143244efb9df61baa78ac7711e271e0436e466b8cd61dbc3104f1182360b22787c6130bfa193c17e862e9e1b18143104f0b9da600da784c66b0df1288e2858a229e0f18343244f058cd61be41b44f0386d20b5437c86e78f0a1b9a36fc601025e1342331c6df06d2198c37e4f018f063bfe3c286da8d4f0acc16446678cce1a9a77ec05d04113bee3c2876e9df30c9419382c1047d3bde3ba86de9deb17c47564ef3851608fa3a0c6450bb61e0c3c2875a897b1dcc3ba8740896712cc06584bc9de3007401983da9ddf07940f183289ddb0c94194809703c60a3411f4eeb89ae0462774c06d01f201fa773c32f06513b9630886309dc7101c6744ee180e618541fe4edf80da03dc0b580809dbb1c4c76dc7570d413b661fe8ed78af616142fd4ed581a2035c01b4ed383ca079c2fd4ed18c2a137c039848f07f93b3e308862a9d9b126406f4ecb8bea1382319c64f0c653b2630786309d8f03dc036817100fd1cde3be87369d8b01b421480829d8714c4760c48b09753afe036842701053af607e838305593aee14485d49d7314d43204eb7891201cc20b839707f93ace2448eb29d6b01b407d842501053ace20f84ba9d63182427b86209d5f0cdc3204ead866a1902755c1e904793aa630f85551d4f1dc43a3c7810e8d12c62dd8640895312a425880de9d4b187c3238ea38ede3a863c287829d3f18243104e9d853a178274dc2b906760c52128c29d04a13a6624e84a116ed) (q (ReplayFast.packedGroup 6 0x1d4a1ecc3d900420f8a872c0f50159438e02d845b21c30e641ed4319867e0c6286fc08b011e094a86ec0ab0306065a86dc3d109a5436630c82f2a1af0f2c26950d58ca214da869c2b306820b52868c3d10add433e3778ef71f1943362888502a197170c2d950c986720c92863c3a5099d431630c814909c112f625e8620a187152401b50c1878e11ba85fc7710c4142f62ff901ea17704cc26950b98a92151c01b50b78306140a85ac32f0c8142ce7ca8368a163072c0df80de84a70a7412950af8796133a856c33906d142ae15a831aa153078c11f50a78122023c85150a58ee61d4a851c53d0b693e1e14683211f0d428603487151ece3ca47b5800d04293f1e0498fc6a13f0174105509d8cf61c3a84dc3e921333fc403c4ff9835a03fc7fc476980ce1da476e8142a12f17fc1055095808210141f48ff100ed424e6ac85751a9542460898fbea11f147c280508d8b7611b2845c0cb0192174a844c0f91d7f015475f508782c6053a842c4d107c1420e28b8500a103039c0238451014141fe0d4837703a941f608082aaa0f700fc03c5079873e17ea83bc71707cd05de047827902ed41ce839907587120e04320492587ee2492839c1951d720ab415780dd015612e2231c48907f9097e12f8462a0e30a1c837c0fd06ee0a9a836c1d91f7a3cbc109506b82020ab2834c41907f9419e29881d486fb0df432050659f52027a831c1b7029d41661af836106624162807c06f201d4186221809ea0bf0ddc82ec2871f39416e13d8f6a86f30de4320505985760ca282bc34f01bd3fee14381b91ff53b360dc8ecca0ab0e3c1f35021836a01bc81050539fa60f7a828c49920790bb617682e90bf53b3614a8ecca09f1aac0bc4681849a1a02826c55d0bf5412e15a8314a093114404f5047859e0d62822c2c71e261bec1b35043891212d27b0c0f11ec14106209807ca07f1adc22183b4a07b0a542ea503b8992048a81cceef04093ed67da81788d2f1a5c32e4ee381d2092c77150379da6083281acf2f1fd540ce3388078a063014c79f502f871e0fa2816c3750605118e23180aca057043c0a742658336042c09e426184ca18fc1305017872e10641ef4ffd8aca081a7fbc39707bd3f3e7e780788d0301140ed82330d961a0404e4fdb8e020da27e9c39b0bf53f0631483049f570a541b0416b81ee05ac0288f3e9da30394022824f1da13e6621090069ef319ec04e4f638d7e3b6c0a14f618976405c25b4f5d8c320be27a9c61905e10bde7ab814285df0bbc2fb82f69dcb3d941f44ee38076027276cc10b02851a2603886889da3022c7ae46c181161b02767c08b1fed090603482408f0b01a47a9478180e63b6232ac06b0ca91dfe76884e08463023c118477d81d63f6a3bac0911f81145624285148edb01ac7bc476988fa3d823b1c08b1f551d662fe8ee48eaf01cc7fe475581163f4a3a7c2771ec51d2e2098ee280f3019403c407580ca01d203dc06500f501de032807680fb019403e421380d2084a050c08b014108ce047823282f302340bc417b811a05ea1f5c06b07d50fa603583e8813b022c04e4437812210da1f3c06b07cd0fbe03583ee87db01ac1f6421780d2085a10dc069043508560348214843301a410c414380ce050a09fc067027d050603381408277019c09d4435812210d221cc0910871027e045809e846b023c11a443b812210ea3a4c5fd1d9d01fe037807e8e8b1dd43a446cd8f021b3232cc76d0cb11a563b686948e3f1df47cc47038efa1c7a380c7030e011bce38186f28dcb1c0c37246d18e061b42354c7030d511d0e3a287428e371d1438d473f8ec61d5239ec7630e9d1cee3b1874a8bdb1e142f646f78dee1cfa39ac6f70e691cb637b872c8e171bdc38547338e7a1d6225fc757097d1cbe3ab873a8e0f1d5c39946578efe195a35bc77f0e0d19863bf86b68bdb1da42f644bf8e5e12fa00bc661002d197632e80168cb3196400b46578cae005a7f5c0691fd53d1608580671e8940a6077804f1e7d3e0e0368f82a04f183c78b4f198c223c62779c0971de53b262fe8ec88c6717f4319502580c23afa759c0fb1d65408e07f8ec2815b024c056456b8bfe15aa111c0710445110604c8440845701c4115422780e2089a112c071044908a60388228848b025c122423d812e08f211fc097047d3aae04b8eaa8487025c121462b8bfa18aa268c60109a10ff603983fc829f01bc0a7408180da0202043c06d010d15a62ff85688ae317fc2b8456d8bfe15b22b7c5ff0add133e30084ce89a71804269408380da020a316c5fd0c5918c62fe86308c5f17f43174faf82c63eba762c0fb1d89408614a8f80a03f16dc320501d80de013c7c1501b80de06a40b3814e9e6706a4037815f1e65406632986408d9f1d8c3674f7181d23dc280bc4631d713efe03781a902ca053a7adc06f035205947df46c79eb61b1a258c651066612c27a5c04f01de01b47a54f2581fe12da37ac73d0de91c9e37b87269dd3014c774407f80a201fa355c77d0d551b0613880e51e4a092c36050158116039412780450139404e134901181e60ab2807c1a901bd403601a83e0a0170784105500983c20822345c3f709c50306060868b0eae1cec2894fb9892e3ee22ebc28f0bad401e0368053010540160278ec6a0071a2c060500180a63b1a7ffc1a909c13ff6080848901bd) (ReplayFast.packedGroup 6 0x47ae90091e50b4145ce01480190c0217fc1ef4dff8c8237f622f84b69bbf060c15d83249bbb45cc7c64d85805200641ef85b707b536061ff85a88ef31de43e24d7b8ee235de78986a6993f01cc0388dff23d637f264ecddf0826377264dce8108263a1264ccc9b00e601b464c8c9d1aee104c6bc4c9d80e6326c6bd853123f5326e3bc87c51936102c2048d850a62360264dc06d193e32741ff91cd193532760368531193732742038c9a8ef3148c3bc84a107fe035c062807300da481c25d8ce2a40f1de41ff80d7018a12ec90352098bea138a903c4a123ca035c06a807100da32dc67684f3240222542ba85d519e1477e2d485a70a8a15ba3bcc4a123be102c8ff87438c461de43a1852ca40b14ec2a9520384fa3cc2732c215059e39928ffd1e50fa9477e8f2920123fe13cc44a91e91012227c3018619103a1a9c8ef86daa3ff12841ff91fea40318548f451ff81ae031403984bb1cf947f678982cca3f70ffc8e651cf8aca473a8fcc6050c8947de2dd80ab08dd47d61ca84349e6f066c79b51f38dba1dc28bdd17b0c4547c60fd8558a3df0054002909aa3db19b438683e6a13b427404f50458566411284ac38f212947ae039807100da101c2098cb49d2745b41634e6581a601cc0378dad1cfa0b442ba8e651f563a4a8f4c07300de138a3e5c5750f9539068358e40a3cf1adc1d951e580e601bc30884e29ec73d8c10d51e3804a006409a51e181a6031419a81d4a3bf3a848eec5c70c89476e1a08f0723b30d9c8ebc7010f19475678982c8a3a7035406282aca3a300541f751cf8032009c10551cd81ae031425d51cb8ce61c4c20483e7000e01da8e4c2710481195632a8214a38f0cbc19251c5871e100c1f351c383b2470613f8214a37f133c09a40bf87d202fc10a5033894640cc39551bd809e03bc04051bb88e6111421a83b323731c2439151b79daa0ff28dac49707f946ce2c39150a23309d40728f6a80070c4c12591b302f6000c0089118a3671acc35886cb0cfe08c4002809ca3630cc4320511984de446276cc19b1db146be03381a30d1946b61d085faa35709dc10d51a98342050a8d3c43d211d46960778082a3470f5c02e856ea34314dc89084a8a33f05d42198504a1f30cb487c519d80e2089401680dea3371dc43a38552a3330cb432051978c3217ea8cac0510109464e30985a50c5546461d6918f8a7a154a8c6c61909c1462e0d59112a30315148c050e18ad615a403090e0a313186426e51878b86439e29e90e70b5d461619b85bb0156099a1e7c3bd079e00da8c1cde51bde16b46fc475f8e8a1d7a316c64f0c5946062cd8568a2ff12742ed517d9d42191a8bdc77122f33c4c7c65177824245d616491738dca1dec31051718bfe16e432046698126025c13382610b7219a28b7c55522db1cec370516b812602540cb468b8c2a1a2a7bac2b31ee945a677b8f88a2cf0d0c7524d3d849a092469e4dcb8ee23c4c7c44d299a52092c6e54f038a7a1552708c0930056006c04a8135032d383e01d80749b6f0ab413045798af217ea426c73f0de1211613380cf01860ab2421c5450bf519a600d802d04150b5616a86690ef520b625d846a9043026404a8506903300ec03b8fa90ea9205e416802b019a053c09b81671042205c01580cd029e033c0e28358902f071442686df102e20bc42184e9038e211240bc6df102e13a40e38818909b025c04a8db71c220c4c724482f8c120ae419d8f02904300ac066814f02ce20b4067882f0c720cdc19a8359012e4594410884d0fde0cec707822f113920be04980951e66065a416c02b019a053c36f882d038e142c41751658c2218ba8b1c0cf01860aaa8b0c6110c9e18ba8afc28b03d208928aec28522a1456e02d80aca2b3272c4dd83ab1359455e31a81ef83de07c42fd51558bf607c41945153811e09bc346515183c208927f3c33721c910ee23d839507de3f9c21d5069872e41a2153c0fd07060a9a8a7c47f072a15d41f7514d8aea0fb28a5c09108fa1c7a8a4c27d034a3daa8a3c0e901d637428a2c60b0c8d450e07e81ab01bd45061c182a8a27f03f489ec1ad01bd44ee14182aaa273122425b513781ee40c23c1c7830edd44d62ac91339d4e187a890c06f224144c629e8556a25f444c06f8095065144b622484451a09448e891830aa25742942d851298bba449e3328776a24718440d59122a24b34340ab8cf4a247075432691229b27054c0ac8d92a2470c0c317512180e6137a88fc0ff01e2342a84cc475081242641f6511d8076112404f51198496446288dc05d0269446604e8f9b1f49445e06481d4a22b11fc2d680e70892027c33c87030871418633d809ea077038c01d853120c212d2025c04b2075444e04b828d01bd444620884c909f51a4e20884c90d2601da887c105021633da886c28706c11a4e3498122a2173de43374f3580ce3cd2884c0610aca082a883c54b0c2e17ea363c26f05421b1c7d2510584de076c1248232a20703740658225003e020a874c48f21d144060d88321051a0d6287fc5b1067208b419150fd8bc61912157c35f063e4162154c2af01920aa287dcef70df943e61a582bb06453aee24c8ebaa1ef171c3a0c4a10e8143d629d8554a1e7193c32050f18b86191a3a4c64d0e9143be39f90caa1db0a341b050eb81ea12e2874c39d07f9439e2a983e38e8a))) (q (q (ReplayFast.packedGroup 6 0x2021c2c6070a76466c30f41ff8aea4702014c06f07fe14bc0ff8029070a102c2048dad239a01bc01481ff0a5e0e1420584091b5a393c2988db0870b01bc036811b1952101c1c28ca68cd719ac32244b583b2472209dc11b09a1018e7d286cb22a500a629781ff00e200a420584050812054c031813b0ef2381c73984b503a2474c71f80e91ee209c43368f41239e378483681d91cc912d6014852f02a61e5209dd20700c747fc01481ff0812102c039806f09be14443a187c4805314bc08d8063027607fc0318403080e01b425a8cdd0ef214bc0aa811b07fe1e3c3c9807100da32dc06b80d50052006426883df0b3217543e58cf08f27071c3d6478f80c614bc0aa811b09da13440e387a0896b14bc031811b070b481c09dc4d123ca21bc27384ed1115018e25a8c9d03fe14bc1ff806d19b633b4200847519be327c3c78793070a0414036806302763d4434e808b012200047968c9319d6116c648479380da03540768792870b0ffc03681ff19b633b42008cdf195614bc08d819b195a062c1c2478f81a60b3c64e852f020a12d40368cdb19da07fc23a878f01aa01c465c82d106c23362655ccdb00da33b425087c4993f01c40368cb901aa09c43c9cebd19911e3e038806d1972018c1c183751992336413880ed05a206847a8878f05f61e4a25ac06d03fe0ffc06980c502a212d466f840119da327c90381d4993f07348e644b580da14bc0a88bd9193a046c06980c5096a07548f083870c820ffc65544b587fe14bc08d8c9d00da2f6425a838706fe32ac32044b587fe07fc036852f023612d46768c9f070b0e14655c4d11b090e160368bd9070a190264fc47500e201b465c810501aa034c0318027032a062c19b8331192632b411e808b01ce066c65f827702ee3fb48238cd8993b336c71c4c99820a04f2153c1a3027907fe153807303fe0ffc67484b5a40e47320ffc2a70a5e046c1ff807300de00a400c8cb5199e07fc6c98e37082638d471d8d1500e6338c69f80e3088612d43378fbd239e373a25ac0e3007a41820ffc3ff199e45cc29782a7007a01cc0748ce502a604140ff84b519c6327c1388f710cde3cb48e78c9d20da0b3c6488465032a19041c38fc0992300a400c8c9107b512d603983ff01ae031400c8cab1936326425a8fe71d7107fe672815301d2046c1ff80d7018a01cc038806303fe326c6a98d311c0639ec1388f710cda19bc33d903b19ce3a1a698c02900321f562298d1483ff33940a980e9007a0ffc03987d5193e3dc4337867b0cc2473c64e81ff1a9a104c6a741ff83b200a400c809f049e110c0ff855107b91f5608d802900321f5468ac4d107b51f56229844302a603a401e80750cda19bc33d91cf0faa09c404f902300e6018c6a88d4b19cf068c8a54ce581d200f403983ff00de00640138da5082605646d180751b5219bc33d8ce31a2a369c22180a1048e093c7378d8a99c745cc06b80191ec211847f34ccf854e01cc66d8cce99c30a741b64cdba40e47ea64cc3ff00e6326c6988c98999f333c20984111cd1333e735840f1cf932d61c191d29957326c2308c98994b06543204c918982048a153c07300da14bc66782a719c90e162999120854f0ffc78a84c100520064039806d0992336c1ed84431b0a13b4273806f194a0554082811b01aa0e146488043196a32ac0cb819b066e04f434e867b013e03941534cb580da01cc5e9818b0c82393c039806d19ce14cc8f2888a870b0ffc014801907b63614038807300da32d40378ca517a6438c2308ce119c602442398385198a09c40768f3503363d3278ac11b1e293d360c48caa854f0a9c6624f1580e601bc26884df0a2e4794437c86f09e621fa747c61509c93a0e12780a09cff1ddc31146f78a261bdc3524385a3a60df61c2837c9cdf15941044e6d83b2084a728c22f1d3514be2978e4f8a224482720cf15059138e6039920d19d333a420584091ca933a672884131c9d1de603685350ef2101c6774c999cde10447424535881614d23bcc06d19e514d62048e908a5f32643bc8ce90a6a064c2974e0183be09026ffc1fb059a37f68b685588a5f0ffc202840b1c0214bc6ff8dfc9c0345cc6324dff881610141ff86411a6214c473a4dfd8816101420483ff1d2231ec8f58e728a6b32643bc8ce90a5e01cc03785351bfa104c7278da302ae05b43ca4dfd80e6326c1ff8e7d18da103c9078e6a9b8309dc7a645358ef2326467485310a69369e06b80c5096d34c606b80c51bf91f56074807300e23704698803f049e1d547d480748a6b14bc1ff80d7018a01cc7418c6f0822104c7368e7f032637fa297c0d500e6194429a87d51b4e14bc8358e389b4f01cc8e98e35082638da3eac65101aa102420587d50a5e474c71f47d59c823a3a29ac7d50812102c29985351d1d1f5603980710faa38042978c9e8fab09c46d380e900e6482c0ab87d503423cc23eac64d0fb2484c3ea4da780e601bc6d28da7082614bc6d1520b8a663a0a674c77919320ffc039806d2242482c9088ce519c633a42068cdb0a6601b40398bd3241d4846036912107fe48445ec8ced19e6100466f8533241d4846036912107fe101c2018cef19ba14cc90852138f060d72908c06d17ae483e0c991eb8c82158c8f5520d80e601b46678cd3080e3342905c779240f14c489046d58cc21b527b9cf730d4d) (ReplayFast.packedGroup 6 0x4a9632991b0a52f17e42a4925e925f24bc59352878bf647a49444e8386620c94193802305824a5a58ac135250d299e58a8a671512139c53f4b15962a3a0c2798a60962b298c2768a76925f13cc58a4929958613b45594915925e24542738928a4e30334938482d8126026406180d110591e76014879c804702540119292a5474a2419152a1804e07cc11d80dea52f4a5c946529f812a00b492f4ae18c0a18243038ae0a5074a0c267529d8ffe1ff49465283a16e060c28384912505297e24f84a114bd4a6e2a185c10b6129c62868a70a533127c2ed47418b8618343a0529781aa08fa94ac33124be065c00f81c901594a1e198928703560c92949c325064e025c9445291812a025c193528f818603340ea528d86624a2401b928b82fe497a944c2c1058600da943c19701e20752942c22d064d4a0e1e892818732110293fcf01059149f62e191f8a4f717fc16085490bf549e637484baa28b150c2e590ff22893c4627b84f30dbe244a2f5c5eb1e2147668ec8646a47b15a491e8570a4ef170c2ed5275a2520d72939c5c70bb549167509244a4e303640dc8ef8a35716dc8d551b18bfe16dc8d8526f8236436a928c22d24a13c4678884d2a4db3b4c102526b8b8616bc2f1864686d70944116832306720daa934ca2f173e2eac932c1fb0c0a4992572c6050c122b92933c3d1099d49961ae86dd9d521dc42f486dca4c71794749514da29a188a930c1fb1299153630b854d0bf5497e1948325051a08fa8eac11b23a9494619c83268e8b0aec70b45579dee1d1416592510aad4976267925b874a44ca92ccea70c39495e26784d124ab0e64929c05f07b949461d2811b09a545be8b782cc9fdb0aec1aa83228a4b0d047f68525249f0da48eb8f06a49b018402e84d2a463172c9188f272289492e2fe82bb0c2617ea899d133231d49269188f272489491e0fd8944a48b172c3058644a17f0acc3b590bea48717bc2f88590a1f30aec87c834b0c260bf444582f0a48314ec3038ea8950b13a454250c38ae215ac1ea90c2a47f45b4166523d8bf23bb291dc2bb0c2e0bd2421c6191085488e29e82b30c1a48cc37086db0e7617b42619130a3e7488c74f51cd83f60acc8f98620814b02948e68196a47318541fb84dca46f181c30f523583f648ce15982c6a463150c2e585aea45f0cb415d834b0649448e8918596a45b45b4165522b8532098a914c4870a6d489e15d9106a44b0e7424784409fb73f6c3c65223856647ca910c545243f18542fd521d88a6133a90dc4870975486604c84cf09a20e640958036a42f24445aa84f91259244627984f71221485606d836087a70f4c85d50dd86664372908c7530e8a463a42ec02910b93fb61a08feca41f477c2b8520d83620d7a905c0fb0105481e0ba90aaa3ff00cc0108134a3f70acc16551ef878e47da256c4ad01bd47ae09082c8a3c317f43268640a3bb0a641b651cf8c1a0d0432341bb8376037a8e6c1c30269472e08d8175032d472630a8596a38307c40f1856a9f833f043c451bb8bea13728d5c3c72301469607f84baa33747cc31151918ea245ce3ae85daa2cb12842ed51618c1647728a9c61109b92e562e38b949f433e841b6514da3fa1dc28a5c037058617ea852c53d214a46428a4d0fb06d9450e010820aa24717bc32048fb824223ea88cc02701aa0912879c2a504d543762fe90f2a14b0f8c2da50998b822e5a3c1c7830c41421e2e1866aa0ff3a847de4f1d8b863c72836c06108dd0f261e4846ea0931b941644d7b9af63a7a823ce411d3d40ee86585c320671cfc3c586469fdb42cc74f4fe7840615ba7e0c77306b93ef62e391449f570f5423747f980521fe27bed0ef17253dc614182ac9ec31b947c64f4da14a432a79cc1e90516091278ac41d0b2e168a779c5c322cd3aae302860914913a0e27384e914cd39f60759032800709cc0014177833a05da360c0690d8139ce07591ca9a7b0e448dd4d299a7a34a2737c08b223139a603491489ccb03ac84c476983461da271fc0fd20fd38e60228e829c33067c0bd4e178c02465a703c4832299380e07390489bc3040489c4db1850e450a6d6c33121b908c613c82308eeb11ec3ba4515834a14523b6c27b0ed91d8e01d876299bf07ac66f4c9f88e6327a6d3c2891d7936961a08f069b4706e47d5425f81ea097a3aac0e30ea9364e32691649b17013c8d24d85860245826a8c28b1d5532f670c8e17080a32f269fc4410732134a698c0dd088133c62ba865499df060c2824ced811a023c8554ceb89320a3c06f4ce98b3218aa673c1e104453396142822899c700c400e820a99bf0b641134cdd83c2089a66dc5e1224e188a667c0e90ca932fe1ba912299730e3c1f545d78926175a32ad1ef0ca92d9e0ef91aa96c32d845b185c116cd2d862e385c316c1326e30b85450b211d2e19482551dd914d629a8cef0e9633ca29ac535193532de1d783ad135521be01d886e996b1d7c2ee4cad83b209f41094cab83c60822654c5fb1fa6329e2a680368cd718143354c9f8722111421a4c9d8b0246d2648c0fb08520202445c1e91de521be071910b00e91f2e0898f7c8f2b00841cc91be8f27043c16d90868ba318542c845cf8b9e03742e8478f850a08923bcc40d08a2011c0738475071e47143878f670d6e1cac1d984eb09451d0e046810b03363ce2297c055084e)) (q (ReplayFast.packedGroup 6 0xc043c590f721f22b3c5cf8ba3150618342e182b3216e3614288892d0c8a048493f475ba2fa1d6a91ed0f90bfa0cc40c18611216e3614290850721920b0c0a7923c8f173df43c589d8996b32d47814ef7866200c4945478b9efa17f419881830c22208485b90c90a22147c290850705620aec16191e5086643dc32791991b0a053c91e81c908ba037c0cb834d02360c9c11690a30ea61cfc77b878b0592290c95f8a8aa58f4a54912844109c600840af92b4a52b060c198843f025a4a22719c5c31c653df618090f7252a3df487c8d850bfa193c3088331030642dc86491990a42141c161814f247a116426790cb8a162e3a7bec3010bfa43dc32792951b0a184487c83310306208485b90c92332144428f85210a0e0ac416191e50866053c91e84590392117426780df032e0d3408d8327045a432c164850b1efa1b82865d0cb152547ae15991eaa52f07ec4ab5295a1ee361430890f90c9e17f41988183104242dc8cc851f0a42141c86491e508660ac4161814f247a072422c845d01be133c0cb834d02360c9c116928705921b84285873f2146273a943c50b12c549d628589d2a48b142c54050cb951e29148658f27257d48f6308922509c543f687e85b09e0336947809232a06740cc8aac53d0b613fbe7f78f02a1ef17f4198818321ee184485b851f0a0e43249128441058600841cc92b5099e04d40af84e2a1ef060c2fe83310c22208485b85210a0e479421f90c905764a2477c812d222d43268aa925e9fdf1b443a64eef887e4a22096c12d0152065a749c3d3077e4a22741d23322da3c0a715c1fb16a33a4c7814b159fde178253ec29d1d3a18cc1b34a6186d21ffe87d82c88ffb142c53e47fb86622c5492f44ad803e00c409a44a5894a12b2325c0f7010d0c06325818306024a0c74187fb14fa42dc5a88a810a223bbc2e185990b3e298453d92450eb5192e0c183010662142c7418a8713ee1ff43ff90b716a22a2c28891b11dde170c32792c70c952d46741833103064a5c94190b724e22d4491e928696a34a0c85b8e830662060c94b85ff0c22361428f85fb0a0e0b0c715474189ea2d42319c6650dfd18b62e1927488cf10cc1d284668c4b3cb43874301a5060cc486486250e82193c8d88183216e0c0492f9295003e00c431981348603060c19885f70586141c3168491060238ae2208021026a4ad2319c3010c651d0674186250c9e46c487c8e2b2506167c2cc90b70a22143487b850b251a2dc43a08abca1ef2e0c5a38b7d1582183487b52c3a56a1cf602d81968c4b3a0c94183310c4a060c85b927123ca3bbc91e90ed0bee141c04c92c30e794b261e78568a58b170c8e752c38c6e18aa312ce8325060cc43128183216e48f494b9271250f43b42fb82c30a0e1244220802107324ad481c856f026a18dc0b6862e8c4b3a0c2cf83310bfe16dc8d8882d0c4a060c85b9297258640e42b783c1250d4b0e8118faaa1db0ca48768324a5630a742ee523d8662060c94b924b1d052c5600f8031162926f628789bc9c573a0c715864f23624a0c87fc9bd0a1e2722715d2831c5643fc8edcb8d0a1e2de287fce2b03060cc494b8e83216e144487f850f14362c8c14e91db24962afa87fc51106624a0c94b8a21164e0a748ed924b15851cf694b92b10e7938ce2e08ba69c573a0c8d8818325864b1485b851123ca3bbc2cc86290552173c7198a33174e4b1c2e08e2a9c670cc48f28eef0b8638ca777c5b7066248f41e383d5105a3bba719c5b723ca167c416864b258e2532325c5990b9e0aa432590ff098a141c719843f07aa4a22963c29d133d4b169618331250628845938b8d053a42dc288864b0576476c561464b8b86192c2ee52c39d060cc40c18a2f17562cd414e90b70a224b0c8ed8ad2a5874a5c92550ff8b320aa42e78e448c971d743ad87511d42191432585e321fd3a0e96192831d064324535c50b0a1a29aa961d2831d06432495eca770a1e29b2864ce832506432495cd2bd25714afe2e1860d0c89432686490b70a223a0c95f8183245e4a0c28592c18a1a2db45b88abd24fa1e243b98eb1038a246295fd2bf030643249178e830a1e2dd455f82b30c1242dc5bc85110b8647e43c387891e261dcc16484c70c414afe9418b89216e2e3428892bb8b863f067e091f8a193432495d8e8325064af628592bc9df30d8477c52bd8a1a2dba95dd0c91d064a0c95ccb8b0a1e2dda870c491088143267419283216e1444864850b0a1a2db450c8b71164218142e1829d23f21e243c587730cca188429585dea1930cc40c190e10a1e2dd450d8b791646170c14e91f923b61e348648abea1c34a0c1988b8d14422e2459385c3053a47e48ed878d1586432638082bb21920d9a39ed0e10a0d15de3bb873d0aed4ade2a292b6a5634ac491e82c105860f3a364c1db0cb21b247d252b787ee174295ac19701e202b27aec1491eb94ace00f803507b54ac694b8eed0ad5210e2ff8842a51b2d0c2868b4c9ddf0cc494b85b70ad215ac1e08eef25194ab6956891494c329dc8b28a60a55f13a427684f1121d44ae895861e9d070cc40c192970b6e3a0c1e3856f207202a402e81969d074a940c181c92362469c28384bb087e3a0c7d5c5b701523eaa741c37b1d054ab627584ef16b14aae5c684f316a54aa65c684f712554a9e56a84e715710b4e159860905a5) (ReplayFast.packedGroup 6 0x222c11d8026923b1d1c8c749118c0a230e2629132913b227427684f11185227650884f91189226622a8640911706fc05245938c2a164a444cdfd058d221e271906309b920161e98183100921f6863918e8b6b08b42da48798306141a43ac24f10dd21c60c384d08b6b10cc2da48078192031c1b0480590423bbc28347ed861a0bd23f4c53d0b5d1f9e2e191291e191eae1d283848f5314cc85b478983f6252a324c0a50c8b145c85b44af839a0292253c74722e50d3e0e383028603071c65f42c1a3ae191a0f8c60f0c9a3c5a013c331253e02940c1925f0396009c06f843d0a3233ba096c4af094e037a052c30103e204b444380a5030619242688507058204cc90c40a5869e07c4180812d110e22243228ba1170e13c4287892d16e6060c283929501490d3e0f88301025a221c444864517420cc41a7878905620aec5418acf0c1245d408d84d31d26060c79381970392456a3c4c649069f07c4180812d110e22243228ba1170e2e8c287860516e6060c05282b10a0e2a0c94a9177125902961a780a4825b07c43228301025a2ecc3d4850b0f122e3a3d4c4e909ee2e3c36f89328f130c0432281f1025a2ecc54788790c930d3c5bb412d83e20c0409686490a1a1e2427b87a90dbe133c48883c512391ea6286850b10ea21c45b5892303064a5428347898a1a192409681f106021e2415d82b10662060c85b88210a0e147c69f811b02661ea4302917510023bbc53747a99526411c56e47898a1604b40f883010f562e4a324c34f143904b618081f10c8a2a4478082b1057607c41808645176e04b41988183216e222c283851f0f0e475469f41f18f5207c4543864517520c0493441f18f523bb416182c1056219240f8878909a2133c08d812f02660e943f689250fce1fa4463803709f20eec50947ed8c923bb43c484d1026604bc26781f10f520b0446e929d09f20eec53147898f1220140f847898fda07c632287a91dda0aec56a82b10a7a19245448a31175a07ec2ab878903e11ff61df84ce8c93201c3fe812d0f523bb415d82b10c9207ec43e8ac3098a131c492487d8a7a182475446498306141c21990b70a2204b43d48331146619241ae48078f5225923fec7fd025a20163d48eed0576060c85b85070a2210cc198880503f647cc8438ad6900b280c519860921911ff609687ed8f522a2c3d5d0b70a22421a3d4ceed05860b0432287ed0ffa201426884cf025e04cc4038f1109ee0eec3d487ab2511201e44e8899127200dc27a83bb16c920163fe87ed1dda2014403887985760ac41988183216e141c2488d3f02362b948ba48078fda191444c889d0ffa3bb416182c10662060c85b85070a3e34fc09980370a1a10fc5c048059dda1fb440288070ffa0b0c1608331030642dc283851f1a7e04cc01b843f14e11ff63f68eed025a1ff427b84e9124e21f443c850d0306141c94a8b6c8ffb3bb415d812d0fda2b943fe850b1592473451347fd8fda1ff2492c1fb245a44c23f6ceed058217dc1988183216e141c28f87ed1a7e04cc8f492188fdb060c7768507086642dc2908511104228743f682bb058617dc77c8eb109e613dc27491e9124a4a549604925829e243449584e324922492758c1830a0e10cc15d81c5066243dc2858a2b140223143248eb0a1ef07ec28591f3159a1814864c6490c413be63f68ef909d2258a77cc7ed216e144477c46498ee21dbc3a88ea10c92428a77cc50b210e2a02324d2510c9128767938eec8fdb3be40968eed05760b0c16082b10c8a0cc485b81830a0e1444290851f1a7e046c09990c9104243dc3f68037087e143450e50f783f60b2c370873b218e44c2864c53d148e43dc54c4ef9825a3bb419886df251e0aec85b81830a42445c77c4d3f89a6065c22d8d3ea06f498c2aa4fef8c2a17ec653c54b194d1e0e30287829ddb0d3c7764e7f9cfe155277bc27301da1b4a776c33115b6186405286011dd9029656d8ef70662060c85b832524be141c290851f06aa007c0138035088202948974adb86622b6a780c34f025a2dde300833116ee1864776c18321912dde0c1833121da49c485b4adba16e060c29090ec911f018481b434f86624a7c1a7412d8c8a0c040968b9091172b6c5d981f1a16e144495f412d8c8a04b48be8bad175228c454481f103f60aec9118ad483e307c48be8645111e43e20f8d17d0c8a2cdc77b8a891462223c5d6812d0662060c780832506523bb492f8ad506ae222c00f81f10a1e2ddc0528fef254145f6285812ca1f30cc41a7c18306523bb492f888b0662060c19481f1064a0d3c85b851f03924a8287bc809101a0cc40e480df069a4a143fd50bf8b8616c2793c183066217dc15d90b70a0e208428f85211df2035406492c703a9220636686fa825b19145c5812d11022b2c5b7c183245d22065cc8b9d0a7a0cc40c18881064e08b485b85110ff5220643f8881069e0d342868b6f0392469c06f47fb8b864afc79385b0825b19145ce8b8b14fe2cbc43f8a290662060c2868b6f1e022b2c15d8ef70ff60c94194812d06ae02948898fef887a141a780c1fb1e023df628890b697232e842858b9084a33fbc12846c781da1b1a73fc73b1cfd1e2e3c5862280c709bc0314ea78c1242fa6c2c61d0f173a9c7814645a1ee48f487b85fd0c9e1e2c7be83010c8a2e1c8cc81830a0e116426746459efa)))) (q (q (q (ReplayFast.packedGroup 6 0x15c87251f3812e0a3c8f943a3887e0e8a678c48319e14a9e0718078a5430a3c122529f81fe14da94ec483071e100c924512788060e3c0ef8483249125b64f1896d03f62552449d1270bc11fbe44987ef03f62032171c229044a0b8c0f6509f9da6427a949c10b02f14a360f4858304494a2e1ca847b07d14a1601d8076a4ff121c94052718866140218bc2b9062d4946047808d1a35353623c84831a990b1601a803305891c2e3858682840b014c10582050b7215a2927c1e90516088a914cce700a6475e0648f3ea323003c00a8240a1670e6487042d780ce01a416b50378a3248a4280500d865a140c283849107320d3494946dd8dba178c81b46dd8dba187a106c061201a0832463c5030a0e0e8487048c5a166231c27488c4a1d728a451884eb119d42ce27b84f114411ce628981790d5a1ce27e1c5c3094e3c0a77bc49d07561d7e2ed875f0aa5393e23b81a51ded1b4e07684770da51cfe29e873b0e7e49442aa4e41a32216ba6d2c45721d535de326862a999f15d4729489184e2333a441cff90912137243fc5bb055121de0328fc28f63025c04982610f6121a62c3906890cb068c64c485b89024712427c4752389212e04b828b01bd212623d839507cd1a4e01e869286e30dec1b88640907f068c0a1480390061bea40ecdf305a2392240ac0e900f1200633980768f3735dc3c346218c221f14310881d09ee13a44008815107e1b7c3cd48158f8a188440e84f709d218648908511109220541a0924e902b205436f87989093224436f87ae903b200442485f7113e4484288861915b620744188da523ae38ba310c8010c4221248f280d501a6186440e889f06c20d041828e489093184442546219c9e180c310876f1d42200430a885b10924584427485b8c32200430186210ede3a842fb885b10ca208c19f8adb102121966d2833b15b620da42dd0b30c4121660c1885186620c9240dc48303b24922401c6ed1f151e961c287a4900321dc40086110f8a2174374850d10d1200643b86150f8a00a4400885b0dd2143443248018c2a21dc40084cf0052200c3e2881b0a1a214240dc3a500520f441c2885890071864268811b099e0e941e588030566390491b4803870a206a400c803099e0e943fc83cb070a200243bc7c510ee142c0e287a090ef1f1443f91210a22185430184f70c421dbc750850b10ee4584441487f8c221f14285887ea4d3142c3e25127a24e187a931c07100de17e42fa82f48bd73c4c15a85eb0bd949468aa81f5045a098a739c4751ce545d6055908ca1a316dc8684e3981ca38e26f0c41d1bc141ce2dc917486930a041a44f5180ce3d427b2c0f520e533a63078ce8843315d48a78f65043149262ba8ee503fd48f6207804100ed48be35f867300ea001410a4f37811a3cda916d1491f19488e15282a301bd3bc67788b76a3e703fc7c051dba166187a6b8c289227d1ffe3ff8e2e99a735c466981531b3543ce135826905460912051c0a321e5021602a8084a3b30cfc8ec51d58126026423651cd8296138c77c84e0a383052c17a4663856a0cfc33141198bee0462011c331012a025c06680cf20b2008a056c0ef0159000e072800290af15c42b5854707b51e8e3d184f309ee1e7a3d1c7a309f2215a8bec61909c545de2fc85f505e516362c685faa11f1404283908f0366037a58bd28d0a16143c5a2492992522c5a8bac549040215aa8b9d1c1048945be0c08127032d456e4108ed5006d2b9e5738b40a26300dc0bf9292a25f14344b05117835643b218cc22f063143e60c590f78a2e140a73ac95f09e6259272fc24906cd382e1e184d29b87025404b83289a6b39d472f4d299a52382c69a824f1b852dc65b891daa08f026482350d39312143c4c54a0f941a142c50750c98a1a2c8273ace750c8639e27aec2f11eba0c3283fca15232d415e0c085029c07011c70141af835e044c0a75047873200da822c8f71e4f13a447a4f17851a091255cc5ad046524a649484f31571198e33182c69e230a441124f01a1d2438426e4ef9892a0ff271ac2f906092c4e30690d295cf2c4c19d8ae69c5f0cfc1b44cc7998e38bc2028e349dab060476a8eefa1c2141a76ac5010a0611040c08ed49ddb05f42814a558572295255ccab1156613a455c4eb1807e39925c7cb8f1ae52a4630b8a150bf524565488914950f2a1c4ae4e93867e2a6a6fec03d00ed2e2e4c18997067626a24b8cb8b12e225ca6e5c1b909bd34fe16d84e29423284c2748a10942b0af469f435f80e203541af44e7942a28c42738a289a7f0afc01b4b8b86820d0c4c247bb80521eea5a6c29304492bce579890d09ee2d32579c4f109d2243a557c507031a134248acaf306862aba3a0d2ad122a1d045c54cef8302141a5b8c50b0a1a2dc2448c883113e13a44484bb7879e2ece30c82bf0bf52e8601b812b09a12da65b48ba125552c76055846a962f4a9c565492f925e2c7459784e7166d24be49784ed09d22c5a5b4cb69173a139c5d64ba189da13a45ad4b8f9b42054c66c42c5858a3f4a5bbc05f02692d96576834315512a461a0833f15492a3e0be8506950f3e244c24a71822217ea531c0cb01b607520ddc1c3037528766e5835c926741fc36d4927867e3ef21afc06f01a60d7c1774925867641121a6c34d20ad222e19c90f0847707ec8b7402785760cc40c1832924be) (ReplayFast.packedGroup 6 0xb441c1905d1a054cde07b808708524cd62ec8d0a8edb03dc0b2876d1a164cce21480868edb344c07b81a9193a33fc7c1801b0eda4cc606e932f9f3a4cb61c18d008edb01b47ee8fe519f61db467e532b81d601e2994c087264f05c468053259d8e3402991c4071a194c861708d00a63f120c1f6531d85ba340298dc41b24b138060478e009d8b3b1468853198aea120c7b386bd07d2005600a81fea55f03b413f840919e149fe229927ea1d733d426b8d0e8f971f2c6804f3199ea449479850cf86023402772cf6707d932460da8ee5029e007468684070816342c6448c911a213b9668081691a9b322465fc40b1a190c0680d816702260c0467b8cff033e06746878d0306ea32fc6d1911f193b17646894301835e33dc0ce8d0301fa0c0471f476d9a2232741ff90891a0a10842148d071a9a15d41c78ee50ed9327607c8c9d010d1db63b682cf1eb532760b48d008aff15d41c7848307dd07f60ed824903fa3e948678f8a8af315fc2bc4af3883232723a0c74115e64abc27c84f312412bc627884f7170d2b9e56e8b3f06762c42556cae7155a0d0c5784ae786820cfc55144d589aa07b248ac91515cd2bbe555834315dd231646290eaa62f05348c64d7fa62e35fc2268d0aa62f11442228d08a62b2ea42758b98a6272f4496f8bd480ff01fc985d30b18a94c462ff900a804300841fe4ee7811e3b9a987c06107c120660718818a5bf016c2ff860125bd1ca63948721086d4c360a8830ca5bf0e6496f4bf98bfa0c345fc530b824a2fe2984c12519012f0e5ec812517854c1e8af915d04d14c1622b9224a60717f41828c56a5a7016c96953019486280c0fd8acea5fb0cfc1a08aa0a5f3208406f52eb8992100c4864e9386823a4a96ccacd160e0cec598524792ba491c4d0525980aa020a694c33f1a5148762db921c9df73a7c77d8e9aa43b0f448ea51a18126025c31b863904d13b9e13c8f509d5f16ec75747ff856a1ffa647c5b7105a0f1c8ea4c8d812e025415d8ee6991732348d08c8b0492323a8d0c24b049a32c2694c093012e34a265dc57307dd32be04b8095065a0c9a646cc8d195e093c65d50c38b6e430a8c3c5b70ad141268c791330e9a1794824511984d209ac88c8fe4a2d749648c741b1865e095c14383290362037a402c46f08d60e942199186864b18040c1880506e20c927f3c5b907ae3f9a7efc549040243427d9c3d123ee48748ba42c1867e0b047174e35867e200c7174dc3875e463a27ecbdd09fa31f26c0cfa90ea92fa6204840f25d631c227ec40918e104966e191a1023617bc0928be909fa05cc62b88178842138a27ecbe9024a046c2f784fd1ffe138c1fa881689fb13f45f481250bfe17bc2fe92f909c5302607580e9188913f68d0817109fa04940a885fd17ba301c624803d020a03a46044be9a342070c0b892f317d22f7240bc63d01fa45ac40b4be9807a468409285fd25fa070c27e8151180e04145f48c7d01d6302603b866d0d364b6c09f8c5f059e0dd41824be98bde138427184952349205e2f785f30bfa36c41c18fdd1c6913f609292fd234217bc1ff84e309c212540e181711b022f7420991a518f90ede082813e842f076410b41c38bfe17f42d48c56824b46840a488172342059c0b28bcd007a315c97e815103864b646c083b718a603ac0928fb2876f46840b3816518ae2f346c092d9038606a497e85ff0be217bc2fe92d501ba4c0409280e301d22fa461e82891fbe3c5425d4125a342059c0b28bcd007a054434980770026041c337867318121adc796870703120edc09284fd17d24b343b153018bfe17f462784230b5136062ff85fd1b014b668d081c302ce05945e6803d18ae4bf40a885ff0bfa13246c08fb398ae3ecc62980eb00ee19b43868c570bfe17f496c85a8a5ff11d41f64fb3989e4b542118fb2a5b34b64628847507da15cc2d152fd838e46827bac6091ee9498693089d4a5f717a416352f78bfe17f42d152f5883a16a2979c5ff0bfa16a28d0d2f3234213c427b815925ee4bec07b8087205217f40e692f5061a315c5f484290842314c3bc8c50a5f718044e452f987ee168a97bc5fd25e605645e6830d234213c427b8601039a27228d0c1590bfa180497b91a113a14bde2fe860125ea13244e852f58bfa07341868c57189e2f340e5852ea5e7180426388b0a5e3131c49152ef9fe22122976c45701ea121c25b451b8c6a146c06f52eb98ce018496952e984fe09c462552e783b24b961388214a5c7148c25c52e18e1a1c1296fc45b07c14b7620b841d18cd427607388490892427296dc1a119314b6662b8419189d4b5e075923ca3b718248ed52d59ffe370c2f7888301bd4b4e2ff86011fed46862fe84eb02422a227ffc5ef035a3ffa28dc51b2341205e2f9863d102d370e2f791e8902f370c40b52d1856a08bc18d45938b2647241fb85a89b3b37dc6ce82d11c9544ae2a185c1225548ae19d8e9b06ce08b4915473f85321cfa967c6011d5d09461178250a59b07ec36e42e78bf6165c0f682e6a59708e477342e785220b9c1114d718b7215aa54ac13b1f19294e24c8d7093f327e4529822f15291b56074826f03b600fc12482a10daa07f2963c6190292138a960c6010c8146e61c8843723720ed2056c04f01594ab6268805f099d4aae1a182b906293dfe24c8f7e8ae316dc2b850e588ae)) (q (ReplayFast.packedGroup 6 0x34220a3c23f002a33f423880cb028e340c1a48cfb022633dc05d802b091240842458d071a26343c2ba819f1c0108fe08990551a16122c2438508802b051c68180151a020b7c180401588e20d2467d8069022633dc04680bb20061a347b586b11e523d9c11f8d13061e123c2438d071a1615d400a857f88e24c8c1f4430f822633dc04680bb08e20d2467d806920061ac411f8d131ed63d9c06581471a06040c00e80311a1209141878e191a1e12542458d071a1615d41ca8fcd07d232241ff8c91028a020211fc1030062126468785d31c31051e0898cf7022a040c0188339028e15fc3588c9f0932343c70c8313047d327e0a3811517c2327c2bc8d10993f17540a3457f822a051c0898cf7033a023405d834919f601a428a900308e21afc19c80310baa15cc6e0823e8a2b009401580d901c2415406f848d1a15051e1a48cfb004a00ac06c8d13028e038482a80df1a16122424584871a0e343c28a8d08847f08fc67e4515a29e4d3428a41479a26044c67b819d069233ec034808d01761abc8018f6b0e5e3d9c0a38c9f1a0e15fc7038d0507fe02146a64c9f89ae1d2e28a8d0e8d5f045408984850906343c7758d06847f09148e3823e86934c841a445d3861e09122c6cbe10c2a17ec2bec57d1a210d260188222817702ec1368031044602ec2c68d1305020d222c6c0bb04da00c49a0431d8b12163205dc26d19f609fc68985d319f609dc67e826d0062091413f8d130926342424b8d07072a126468780251d7a342c13b8cfd04e233fc13e8d03017602dc0818033003a00ac187928906420c7467b8e190d5e1ad43938c9f1a0a1d2c67c81d90cb200fc64490891a213af613f8d1301b212347f447cb82a2449468082df20591cde0d2830105be340a289d0e9191214a423b90551a221064682923d09b619b439b851289b701cc1ff852920aa068c0cf81a519ea33dc68180950f9648f433b872d1d7a123c6d88cff07ee136a3e5c1510f95136e24785d9207a344a060c0650a5211dc82a80c089ab2f8426a8d0f1a1a344c0f48cfd04f6023c23c9055006a007c88783fd10d210846828c8900ca07b426d8cf5224a068c791923c8e5311e424d8d091afe3af42d683910e51443e68980cb07ea443c0418c88a21f104c5b0507d8b4634422a6c2bd0a99417623c848308fe342c6838d0901321d5a7e5c47905023daa7c0cd03034a343c07e8f809cd301a467e808f1a0619b4338871f1cd2343c6808f819a06068467a80d902ce0e0c28b81d49ea30a0c83e4ebda0aa126c6848d7f08e6128a75dc2891f01213e67d85731a023af48a08283048e33f43a791270b5a3414388d27f1a111a3e34781a51a06213c82e468f88124154241806b04f6023c38f866d0d1e1c442ba8cfb22ba41ec67c4711811e09ec241806b20aa1c42347c06b20aa1a3c38b8fca9573457c1128cfd03ae0bf613d8ab8834f15cc0d38cfb050a339415682ab06664c1c2dc85a305fa34020d3c5730aea3aec68941998cc233ea085d23d1a09036606c8d0b021611dc0d68d0e821703646859055021633ec0cc81fd0352069c0d58c8919ea33dc8878d03011a09f4168934b1ea1415607586f4995b34148348d108283100482a40d98dea03640d58d0281b34d4c9a5810b19f60b440cc81410d463ca40858cfb05a2066406c9203195a3fac0748cf919fa33fc83ec25520f94d560f78244a6a3114c25b531d81d21bd60fe8c88821706a40fe810a86934c7468141eb8b0e0892085ccf519124d2c08541bb99fa33e467f82610492250a085c1ab1a0606b468781a719ee03640dd822326a20b3c6898f45090a0a04351810b0dea03a41a441bb8356340c0d38cf701b6036406980cd03d607a467e832b062606ec4545353835233d29a8c0d926834d041124dcb997234120dac1b51b954d3e352871707d94d363978712a69706a48924349869233fa9a4c00f19fa0fbc2b9915e8d130954155410b821602340cc80d90d114d1e1678222a65303ac43b4fcb8ae63f2a946c1a1265d471607e900e9ec711cc1c884369dd30e541f4476d8d861c5c65c41fd9a223d8c683876d1a264ca468681fd090211d46878d0b0852408a0fec0f71d7e34147748cfb251a47140fe871519ea3ca47ad8165059e44dc7368cf89ec710847b153299a02369c67f4f6381ee4ca2008c1a100ce0b440058f6b1e9e1af4008821a8017002c0068f629d87344c0648479090612146858d071a1e0fdc761534584c209244a342eb99ea0bac681534383b609dc10a4f2f9e5e01e2992c14f19e942460d1819f19ea33dc848932519114d062c18d10a67f342c99ec41d1a214cee02a8d14a67310842c3910307f94cde03680f901bd4cbe04782791ed53fa6138827719fe3fa467e5327834234041708cf4a51b09b4137827104ea33f467d928d1a254c969918cff01da00fc03c866d0e1a3b1c689849310923422763c5d919fd213e1b98d008e87108468846618b0e34420fecee919f609c407b806b1d7e3434682838f1a0205c48008ec7010e33e401c842903b2342c23a80ed109e1d0c387871519ee3db43308f2904260b3c1688d0303fa0dd48808cfc9dd31db468982930b06089400f93248edb16fc3b68cf51dd233fc99393369dd34c9c8448d05090634348e287151e523ba467c9339050a4cba99cccfb04fe15d40ec821b1a02) (ReplayFast.packedGroup 6 0x5fa034c069023233dc08b858c82ff046467b80011a0e13fc3ba8d0880d305fc1428cff263a005467a82911a0606841458cfd011e01a20bfc033003a0094015803117c2088c112857d1521003e012802b01b2038482a80df0916342a005c031001633ec0078291268e002c67d800f0522005467a81a3023233dc05d810302fe3d3c0478cfd06423ce20bfc0310331003e0058cfb006205fc007931d19fe0a140ccc1990ae60892007cd03037600046838103002a33d40bf883f0d4a1c5c7ab800b19f6068c08c8cf7022e019c05d80311e9e4cbc0078cfd07de0a2c2b990d9045506ee0008d070206005467a817f107e1a9438b8f57001633ec0d18067017606ec7a7932f269106ee5f0931d19fe0a141718573033105fe0058cfb059e0054000851100623a3c113400b802a33d400582d10412340a005c24519fe0004683817f1a2615d40dd801519ea068c05d81030332002c7a74209848a33fc0008d0702fe344c2ba81bb01b20b3c1048d008377005467a810305060a1c67e8d0305a206ec41f430f8022340c68083731f3905fe1228cff002a33d40d1811919ee02ec08180d9051214540c28f4f059e0b44681837702fe0d620c2c11919ee00c4047818519f9091637a931d002a33d40d180011a0e046467b80bb00620c042ba8d13061e023c67e828f030b0614122430f802a33d405d81a30206449479a4301a14246441f74119802a05d408c800109c506660008d07002a33d4081802500560364070905501be342c24584871a1e1da4684410b872a0fba05ec4891a1500060fe8c89000215cc08582cf002a33d405d803317c2066467d82d11a06340405e80b10346066c09c8d0f19ee12541ba8117220233f40ef82151e8219b4180807c817b066405e8cfa84130dcc1b040bd817602f40008573002a33d408582d11a06082468880010b0a15ec08582cf00660074012802b006203645f0914b06c50826143828d19fe33f498e8e008333198400040bd8dea005489280b3017a00042b9801519ea02ec0818199027905ee681911319f9051e00a8cf5004a00ac06c817a800300cc0a383fd00024cfa0bdcffb0202340c7ee82d119f500060a3801519ea0094015817b1a1e00040d08d031b6233fc0ffc5d920a2344a000c033002a07fc644912520aa33d4081813d00023b6c23c86731a2648f46828af31a2107fe01981470af105ee82a8033028e0ff400a8cf5034611dc000874319110006019814707fa0ffc00a8cf50176040c0bd813d1e6a3b6c000880082f700548924147802a33d405d810308e2125424784891a1e342468581a30122415479a81fd224a3222085c01519ea02ec081810b08e2125424784891a1e342468581a3012241547a7410b803a042c0a38d0b02f6482c644417b82f633fc98e803302160ff42b98015017644940ff81999db648bc0cc417b828e342c019810b07fa009401580d902f604043ab8ebb1d85051e019810b07fa15cc00a80bb20aa34340fe8c89041207fc892841319fe1a8c76d81471e5219cc67d8077000a086a104cd0d002a02ec0ff86a31db6449479484130ce60c3c17b8cfa821700541048edb0ce607f4644810b19f6051c67f933d1a164494187d31d247a34144348d10828f00c406c817b050a051a085c1fd1912082476d86730d463ca41ff80bb05ee042c67f80b302f5042e00a8d11083a1064892810b1a1508fe11f807885ef205411fc005042508260fe8c8903ff005467a8103224a04fa0bdc01519ea019c05d8103006605ec1428287050633ec6818cfd0342023c17b8f6b20aa342c99e83fd0ae646a40ddc6a116cd05ee012802b01b23f620a3d05d1a26163c11240698176040c0188f4f059e089a00ac113002a341c26b8502802b00540ff8d13052633ec1478cfd03be02ec00e828919fe3444034811319ee0a546818313263a04541958147011a040c0188be1037605ec35986b10d96400c1188481048e343c10484d9209907fe0a38015022633dc046811501762f8411f8cff050a0c3c0ff8d1106923b5c683434999f601a4241868720aa342c4278d0c83ff0c3c35d8015047e33fc1428cfb050633f40ef834903fe341a1a4c015047e33fc1428cfb00d2051c0898cf7011a02ec18786af0d0e415468580dd00664cf41fe430f822633dc00a823f19fe0a1c681828319fa0c4c0a381030d5a05ea11fc23f19f6340408a803105c21634113423fa63a051c00a80dd022633dc0468033047e343c242830f19120d2468385090ae615e63a183fc8a130d24683931d019212d467c8743200d0d2698e8575096a33e42ec8ec51a150c3e0a38069022633dc04680bb1ed63d9c3468f29061e341c2ba91d103fd0c3e0a3811319ee023405d801501ba04540198be105be0c061ff87811a210b7e7f188770ae60104656423f8d5e4c7437a814700d2044c67b808d01763dac26b8d07197e4c620a3c0150192044c67b80bb004a00ac058819f033a343c6818ecd03fa0a446898c8919f6135c6838cbf19e10056015802501b2005406f911f028e344c8e28ec6828f0054688811517c215e42ea4015822600546838495091e142200ac1471a160d2467d823f002a33f42388069022633dc04680bb05be344c24c84931a1e34240cf93231fe50b7e0ef8471022633dc05d81ff0aea1b0c7008717033e15fc68783950922))) (q (q (ReplayFast.packedGroup 6 0x101484d41eb9a2633f414c81fd191216b44da84051a0a44240ddccf904c209244a9401580e203640dd8d0b1eb234240f580151a0d07ae0dd8d0b00e2036424480df005e34442c3841d08c500560dd8d0b00e2036400a8d0f0916212c06f8cfd00d2097200ac1fd191232fc23d80910376342c05e931d03fa322468880691a2609d400a865b10ee15cc01f915119f100560fe8c890002036410481a50346340c67a8015029e19b40a8807c83d308fc68041bb9a2202f40dd8583193906ee0dd8d07017a0a6406c8ec7044a07a48ce41bb8b0e07ac2c380d9092e467205eccff1a220c8411a8d0b017a33ec1428587037508fe39b81a319e902f611a8d0b20aa33fc1908073017a036468082f71fca08fc2388495091e125c67c8d0f1a12344c0ec8091238609fc794832b04810bde68082351a16415467f832100e602f468881fd1912019406c8cfd011e09dc6e086bd1e520bf417b80df08e212543468d0f06571cdc8d78cf485ef33f404c87cf05ee342217eccfd011e41540fe8c8900ca0a241438d131a063e047e542f78b02097668985ad0fa508fe11f8cfe846b33fc06c8d110642122417b8cfb046a01cc7f28cfd03be107425d80691a26378405e82ad055221fc14382471a06097435d86bf1eda1cbc17e82311a1233dc68984ff0e950976154934316ce33e4167825d1a02478418242f7850a161c8ce42359a220c84244841d17c20cac0348d1301b201cc7f28cfd04f6378422180bd03be0aac14382f71a06115422f8d091a0a11fc2d68391086e1c8c39286bd0d961ccc5b3823506861732190d32d06410cae25b84b109750c861958d1106424cc468381fd19120dcc684837d1a0a10146838d1126620c841b98d0906fa34141c7806906c6344a1bec42326a10dce683832100d2344c24180bd072a0d641f4870f1eda0ab41548283048e33f40ef82fc86c7120c924881b03be33e47a88cfc86b307f46a64349859e433c67a432b9f2e33ea190cd071a1611d40fe8c890812415499880bd00ca4cb41908cfd055a34041438d031f023b94997432181b2474c7f2430fa49e1d8413442f797c20df468040c188124caa05ec0bd19f615cc688932d0d3e344c2ba8d07018243a417b8d0b1bc23adc84682a885ef4cb47b88d11265a1a7c68980bd19f615d46838573018243a468481fd191233f417b8d0520d2037415642f78b5a126c23f8041081e35fc8dc85510b4903061ff80bd19f63444996869f1a2609fc06c8073083a10646858d0505ee3f941878cfd1a1e023c060430f81b201cc7f28cfd03fa32240208d0b20aa02f467d8479061e026406f84d7050e44947348076861f342c23c905503fa322406c8d091afe1ca41c885ad0a4610dc39181d50ce2054491e42f7892a123c6878d090122030620c8d051a1a07f464484db01810bae9778078834f17044f740bd8ae60a148ae915f19ca02f4685906b05560ccc13485b91e1e41f205ec5731a22457c67e80d90b9e344c142919d017a341c0fe8c890d1e069c68740bd850a06ec05e4217842e0b9601f8f2e85c705440a7424580aa3cfa010c0832206008211fc2830d1108ae23a8401205d05fe6838cfb04e201ac82a84710bb2344c24984991a12343c048839526463cf400080d9034633d40fe8c8910921c5438b8f290cee01f411f815102fd07a614c8d130926342424c8d0f26460e54048806b20aa11c40f081e919f233f41378f3d212208260d181a505d506ee0dd84971a2207ae26a81ea837703f406c919c83331044686418584e24c7400080d90ce21af403e82f702a244940bfc2cf029d051e1cb8d110bb22bcc689414399ea06847984119881610446838d05091241a2085c03f04ea4c74678807919f619b403886c501b209d48828cf119fa212c67d40699a2234040348cff1a1a4c74246810b028633f4336811919f60a4c7af414383fa3224246800117c2050c03e8079224a00e4020803f2036341467c82e505b6108c2b284d120a5050e208840b1a0a341c2c09068823300047a08dc11fd615cc167901b19ea0b4408bd03d1a05042e0fe8c8901fe123406c8097051e47cc80780730052341c892807d1fe2212468485d70ae649fc6e540bb872e2bca034cda71a01005636285bf01b20a440348cfd0b5a00546838587236633e48828cff044a00b426a87571a1501a623f915f0e1a15cc2c3810b1a0d005614883950e1a1b1423f85ad002a441467c8cbb22a1005623f83950e1a33fc65d82910d8a2ae4123906e801f040475d400b800200b400d802f01323424688847b1a0e160420e91b680030004683811919ee002c240847b1a1e13fc684400b804a00ac06c800b1a1e045c0a18d130932037c88f80011a0e01a467d9323005600940a18d130016343c5298cff03fa32244488573002a33d405d8067022e003c0c28685034241446814143822e002c687814319fe005467a806919f6003c05d80011a0e15d418741438002341c0348cfb0016343c08b8025005607f47fc8c89255e342a08bc06919f6002c687811919ee005467a80bb020613fc6848091022e050c68982951a0606847ea4143822e046467b800b1a1e13fc684806919f60004683801519ea02ec2ba80110876340c2d6828d19f9045e06e800b1a1e005467a81030162415498e8d0b19fe051c14482830286344c67e869d0e42) (ReplayFast.packedGroup 6 0x16162a885a28aff078c950457d8b8e0e7210dc27f043515ee2df8fc08af30f342694521843e07ca28ad1290c3d144e30a84dc8a1316ec85a44db82ea43da26ac59d1d9112c694f84b70a6d129e1c283a5246e1dc42f5876e88fb170c2e38bb888e32ef42e08bbe887716dc21f83c108d910d630a84e287df05c404343df8a423bb21d4c33103064ad21cfc5c3094e463a1cec75b0bb50e3607e81d486fb138c087888685970ad41654373a47e43d20dbc5630b49058e26884cf00be0f74019839b072e137427181b702c6053c3c98e1686c7142c4a54359808e0ecc385809e869307ec3a38f1325f615520adc06700ca056a195c4f71e190c868b48752860f2c142858b0c85fb0ad444442e38ca2193418342df85be0b8c4df42f780be47fc1ef42e3a2b20b7c1d489b085bf32dc8ac42978ca2466214ac5c322a9097619d8343163d09060838692847f11f421a4235818211d48f6421d80ba3e4a109c22f253508262d8884d062907fe2cb85bf0cd507f685c856c83d7184c31841e98132124489e40118022350c69682491a71066631b863f0715061666981851aba0564650418582ae055464a417b9232246c274891e828f09d476841438a761d7a08cc5b90add045e1d2843322e9042e11792aa81b33e141a18175219a1e0a05ec5bb163901a631091e8802b11dc0d2871e800f11dc073844902f21ad435887270cfe10d4003809e80230044706824d1ba90046127824b1b8d002e0798257227500060058cff0002447c00085d92116344a005c0fd0003042c6838011000212540f48d0e80030004685810b1a0e01cc0fe8c89017a005467d931d01b201a4681911319fa002c2b98dc11e8219b468687cb2081002e0348d030022000468580bd001633d40d181ff1a1d002e0348d030002342c005810b1a0e005467d80bd263a07f464484d71a1a343c3e584130a52144c0c28d090e56128c0a3912c80d3004408581431a0d00460088cfd012e0004685810b1a0e01cc05e80d900d2037c1478c9c80d302f40858d070002342c24b8c9c80230004685800b0216341c05e801519f609c40fe8c89263a01940478e011ed615cc33880051a0a0e5c00891b5193900460fe8c89017a005467d83ff03090016020840f26550006034810b1a0e122403981fd191202f400a8cfb263a03640008199222633f400285731d6e341402080110e4619c435e807503d63faa008c1170216341c24480050ae60ff41c680111a12344c06c8073000206648898cfd0b5a002c7f08436800b00446848d130216341c24480d900e6045c0008199222633f42d6801519f6002c6e086bb0e4212dc22184388003004468480910216341c244800b00e602f400a8cfb04e24c7406c80051c0200040bd4005817a005467d8271263a0044684809103fa3224005810b1a0e122416f8d110ae604646864001801602f400a8cfb04e207f4644931d00ca000406c82410f0a001416782d11e920b8c67a41999a06050e0d081a521d5045e085933d1a0d00460858d070286042c683857307ee005406c810b1a0e01cc7ac80bd0532344c08b8297073a0264244800117c23b840f780370072344408b8d030216341c00580bd263a005467d8271002233d426b8d0f0c8606941ce848903fa32240328be10f0206643ed8f488333000406c8151029e0b6c68041178216341c244807303fa322405e801519f603648898cfd1a221074874857306fa37046828f41008219b40cc88148017042c68381171a16002c1098d1308fe34240a1d33d21d1045e1048d0f017a005467d8271263a07f464481170286340c0858d0700e611e42398d131a120264766421381b2042c68380730016344c23f8d091d863d62005c2091a1e02f400a8cfb04e24c740fe8c89022e050c681810b1a0e01cc0058ecc841302f400a8cfb04e24c740fe8c89022e050c681810b1a0e01cc06c8477090a11f46858d131a120a547ac41178216341c26b8d0f08ee121408b8d0a83d70b3c00080d902a204e4992417f890e0df2085c1fd191232fc0858d0b017a005467d827103fa322498e8cf1022f01a4689410b87ca02f400a8cfb04e207f4644931d01b24abc0bf840908ea344c32a8573021633f404b828f01be01bc67a81170f2207aa08bc1a10412340a085c01519f607f464480bd04e211d498e84090caa15cc9578d1307ca05fc08581168413068c8288d0e83d70194342410b802a33ec0ef808f08ea07f46448409017a09c498e80650d0a11d40fe8c89081202f400a8cfb04e2042c10986c31e8219b440a800720ed042e0d08348802b02f400a82931a264cd400a80bd02160ffc1498d13263a07f46448d11083a108c6838d0509060e3c02091ed00f106ee0478065007e09240ed80790cda19d436286d9220a3e94150833d0b8a1c7a085cd11002a0a2c67e82931a2602f45f0810b1a0e161c23190e9073e34242d681bb19ba465c66f8d00837733f414c81ba821707ac3888015051633f41498d130b5a07ac06e80bd03fa32241048cf906b2042a104c1e1221107ae0fe8c891a0a10140f58015051633f405e8299041233749a28cf8841307f46448d05080a010400a82931a26120c1458cfd011e0a44681826d017a4c740fe8c89264e21da0f5c0150526344c241828b01ba02f498e81fd191215cc10e81eb1a120df46828041071e)) (q (ReplayFast.packedGroup 6 0xd7c167836105a218be40e8d9a85a30354069835f059e0d84037806d030a061c0c987b700e601c427185f721da18bc0ab8ccd05a232ca1afc0d300de01b40c281870326046c3db807306be1fcc41187ff10221ad4876435fa4c61d141af42ad82a201bc03682ac8c5f01bc4178d97068220da014c0290bab01bc039917c8537071c93440298052204c3db806f00da0a6c3ce818502361fe43538f130df60da41a0885e855b478c0c2429b8052204c037806d02e6046c062885d0c123dcc3fc40c5818a498c925835e818b03143dd40d78c1e18ba062c7d90f6a1edc3ac859d01aa034c1b080d70baa031415683ff068201cc038806d1c4239347238ccd1bd20a6c14f8cf08ba3182428a45778a7615da2bdc07300e215ec8e445b180be1cf22d7c06d00de05ca2c5c5af0bb516262ff927b229512663008a710c7d11ce2a481e10ad50f8e1f187e88883014404143eda4c22592112c6350a6d0086029802101ee020a0a2c451008e10041c7822b25c20ed209bc08b01223482033d34f027900860f0814519ba08940648f11004204dc033917d1f3211ca1e7c5ad0d3d0ef62e18b84863b023c04580911a6d08161c783ec828b07840298f43079d008603381e100420c7422083bd03c2014c0368cdd044a051410580cf21720812220c31d088233740f08f1100ce11ce80091770409110618e83ce87db01ac2418f68863b0c7466e802102920c740f08b4d0f1e10a48008d991b2217646cf431d80a60c721e7c06703c20ef6029820b0a8a081218ec1e11e8500860298f3f0192454403381e10042160c2c4820480430ef4010831c877b48a40298f3f019245440f0880304150c760298f3f0192454403381e10b160812033c42700cd088e4aa829d134d019e75a8067044636bc75a85b11cad088e02981e104160fb41498ce703c22d342c48053262201b41118097176d088e0f083ed169a15cc1de822307fe106c0b58067063a11d41e78093088235846d58d951b1e345c77480ed0086092c7bc870e8883014c0618f3f0526052467343cf87da0a4c67381e100a64c4403683cf169a16245d943ed80a64c440f0806d07da210c11280cf041615845db43ed83c2337420d8053041615842e8422383c2014c7eb844104460374105839907d911061cc81e100a6210c11280dd04160fb61e38440877b014c8ae841b1f0610d218ecda90b62394a033c16b08363ad41ff81e1063a493c3b0822324523c7c66e829302a2019c8008e5280cf15cc03383bd08ea19541f68f6708e635a46b684991ae911ce96d90011c950ef66c18e671d2a4b6c241934e863b05ac20d8eb507fe014c98881e100da0b3c2398d831d223a040aa83b704161a941de8567078e1c5c4248e8b01321afc18e8c9b1a620892239c2cf08360ffc0f0805300da11cc3c7915f044a3c445a680cf0192037479f815104160ef41e383cf0882040c40d8e891c76386c730847901da0684773481b827e11d403386a51eae1c5c4248e1d1c7a398c24cc0ed251911ce1ff857308e6126432ac6a50e2e4bfa24cc8430b120b3c0b58053262207840368ed9226e054410583b7109e358a239c8430b1208842b982cf02d6106c1ff8053262207840368e851afa05541058567109a213c6dd865503363d1435287171cf611cc24c465581321afc40d4499820a3a140aa806d0caa3a1c24c8f7f035a3f1c42580e71aa519560aa8654909f0ef404a8a90909b0ef404b8a908cab14a432a484ba5fe386c7308e7b08e63b9a421c61702d6106c0298c9b1086164480485bb0a964212421c84300a6402a421cc9b083646022d8c16905c248a213bc61f0ee21d4428a82490b6108ce303912a80b3016410541df83be09dc119400180f21a3401e8000907f46ec9128500903708944218222863b0c745a648038b36326a010c4212672161c01a802101920892400c09719d51f4e20488908f9f3714695824b1ba116be22285ae8f973a7c75191ce8e571cac765479389da13a4509436386c625323c8d29712dd1e1672e8ccf1bed1e0e4a6850d12911e065ce84eb1759141628c850488fb25ec4c084e912f111c623e84708eeb17dc03984e28ed33f6c7de474382ea1d0a375cf610e990c5e19d86eb062d1d7e3048f8e8eb7133c96390c5072e3be23abc4d1258e04a41cb84ce8ea73a4c57a474b867e1cca3a1c80306d1147628e93168e6f325c0ab8d5e8e670da47ca835c8e5f45e437d472b9df24822394c0610aca405a392c0e31c1d1c5607d93328d631ac426847118a162cc2385c50d13b91bde4e986f58a16277218bc33b062d1b2e15a8b508d8b2bdc2748af88d7f17e415f92c884fb04846b9427984fa09e46f246b58bee138a258c517206e12c2359caad15cd1ac60c390f6826317dc2f99354825304a409880368d5f180490f46ad835a419a011c0310045028e19a80a28d4716dc8604003833a000a350c47b23e91a7e2228f6283d70bfc0f5414188ea0502347c0e325091a3601d92a68d13121c6d2468789263f12342c15510c9006e017801a8cff022c92846619e2a16a232dc33122610cce19990f284ff026494a421984fe0862011c01d1da9006e00d80228cab1bdc64c4643882e410a31fc05d1e150de6243935086df0dbc1bc4631851e42a2310c1330256329a2e9c2990b9b126c2f045c582c63c622c6c5090149) (ReplayFast.packedGroup 6 0x6ee13781ba8363024c0d847f381a21fca39cc19f0e7108d62048234848305641204007833e001a3c9c0ff25a91a4e0ac869289cf1e4c2734809a52220222dac57b0b6a45d2508c49d1d391e4e508879309e62882223c35d088e1dda495c4ed09f224aa5c9c53d2266130c2f6415382a636ca418c82110612c465d5850b1735136e5c9850b17450c6e51a8b11176a08bc15c84db06352efe562850b159d288e5118a2c977b00cc1fc88868d670a747d1432d8d660cb22a5cac9148228049688a9e87e7142c4ea43a38a960fcc1dc83a28f97170c3e54bb9a25e25924dec9bd139214344dd4bb797362c1c5988e511455270628789c09743145c91c4ac3958613a427b88e8972f290c2748a4096e7170c5d84b339fe24a2a296cd9702ae333225ec4bd0a592ca6599850b16512b0e47584f115852ac61a28ab116e52dae912927f085d2d9e5cb84f1126d2a165cb84e9174d29ee5428a7a958f2b442748ac695e33944587492d95e224b25afc6df14d5287e50f850d14652afe587850d15f929ae30a83f706fa1342471ca6b2579230646088e2957b2af455f850f15852d76569850b15912af6286850b15791c463888b3896ab2b5c2748acc9183241c460810b11e52d3e19b85b900da09ac05388568203186c0804b4d8b764b025a5c13b1af5191e3028646968f0d044dc4b3d868243c258ec22f1df52c6e19b917096330f048c34b0d825604cc0fe4a538786294a582c3d1230d2bd628589ae8f8b17fc8cb85490f8916ce11792d1233e16ca328c6511d5920e6841922510712bce288927093af275c28589cc95d3032406e84b894a715141eb8a5285f3052c17c4ae78c324732239c7ad1c2d0bce2fc85f505ea11cc179472b8a8e1caa239c4731e212ae685680d4925b24b42748922956b0eec3d74ab18a1e2e1a4dec50b13792ab630085fa954f29d4548c50d1515295e956803680a301442694a538c0220721abc35506ae037a509c62109a1227e131805904cd225628789c690774ab41ee84ce9073145c8c447539f1243ec7d144af87a604ac01b43458a1a142c5b5432d967a43c459f432587ee4b1a14dcab30a162ac2080c101053612bc3a7410193721d4c3bb86650ee21d443a383450e9e0a6c19681cd0202130441d88390b760c9241dc6050b8644cc78185db0fd2013469e483996ae14345a34101962e04045ab850b169d17461848e58868f170c94c434593720a6c3a98ab50ede3a843bb866516ba170c95f85db0a4e07345aa429b9426227c44a8609123e20ec41c8a5714a60d1c1a28b1b24ca0d743bb86650b864aec14d85d094a70d743b78ea121e22c6a509c8951426227a50acf131231284e58c891f86821cca44fc8950e9e2d7c3a987711e26227c534891982761a9a44fc7530ee23c4c5a98a69259a1a9c2878a17023636b45a5489595761d3c85b85111f82170c55b48918a2e1382444c6a714ad220e26f877f07f243a2034c4f100d11d3e4db898712ea26e41a187530e9e484a43fc22f052921960fa88648e9f1dc428886ed1f0a05d428142d38e9e0b4a223c5c3088d1d4e30f835d0c122aea12ec753154e1d4c12e8ae88ea71d4c19d8e93157521a60f782428a77180475644a78a76181c2534865874a44d22e9c5d323ed217e91981f5109d21760f7857a909f4774036478b8f1625aa2bdc3370af52136809826290970a7428a4843849e251a24cc5a91901006600c8498900300644004589803216223abc0190ead18fe00c863e825300640944621803218820fec01903f907a600c81e8906f0064653483180323fba411c0191eb1003e00c800e836300640d8451b8032146a40ec01915210c9600c83249037006485c481380324be2408c01923e5202600c92a29007006491147f9803240323f9c01911051f6600c8a528f8b00648ad465b8032196a3ddc019211d1ede00c90468f6b006483f434d80320d323d7c019174104b600c812c8f5b006450a427f803209fa252c01909491e9e00c92888f4b006486147a1803248623cec01919511e6600c918a8f1f00647f24775803244fa3b0c01922251d7e00c8db08e7f00647e3473d803242c235fc0191ff11ad600c8ecc81bf006406f44a9803212a201bc019006d04068c78f03074a07d408046a58a12192234fcd3d0bb519561b38633845a0a648c245d58676476a2d7c5bb21b915ee2dd80ab04d1111e332873f0bb904068fb917500da040490d4361853a251a1afcce10c664ac2118c045049a076c04e8f9b04610bbe07e8f7085a30e3c1d942ad8566046c7c7429b8da6176a034c1211bb9006603481cd003106162e092b081ab0cc46ef40d39e8219b440a40c5888e439a039c33b1cbe3a6a038c60700e100662ea801880e3170428a406f85661d7a036c337015616ec1354029866e16e48f04019a3ca0062012c0b100ed00661828029018a01b400c80250f5a1e842679201215e0e943d287a6804b071c034401980da03143db8019023601c403785af0f5a448428887af24260ce41a082ef0f310066062806d00320a6c3d64019a2421444039806f2412130428587c5038e01cc0388025003204d43d78d6f1ace15ec3d385751f8101b606287b701a601bc03680d51012227c0c2811b0326061c3ff8831055a1dd487642ad80e201bc177923b06721da444a40d5855a0354069807100de))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcb630488c3097e0cb22eac61f0ee21d443a385d48cbb04040e381010dbe267a2eac53d22662fa4781427f90f209fc56d41098212172e0e381008213042432e86090202029436f85cb0c3e1dc4376869705ae143c2ea8a1a85af288472882d68d2f182430f87710dda13a42868a190bab394436241098202054432e86df02120d1630d85d48213182430f87711e260d1447181090d4e131c5c3434591c604241a2465d82021b7c2e587cb16e1172e08086df0b96142c2878b228bab16e419b85ff2031172e8648b268b37429c3f490a304f61b22255c9f50a1627da1c9c50d15ed0cb6304861f0ee21d443b788e31912192419682b9163a2e4c4fa432d949a142c52742d58b6e477c2b842ad86863c7212ed04f0d2105ee777850282032324080817b11de13e42788ab71592133c53590af074a2b7c1c28ad882f704040bd8907123e24ea0bdc8c909e204040bd8b2d123e2e6a0bdc1010c121344156896a82032324080817b04ba0b5447688e909da2394561850f11ce43dc25581890d450b560bd810111920974474891111e10976080817b1192097426890af099e23941e184f30efe23aa12ec10102f623b426884cf04ba234a0bdc8c909e205ec080897882f7232408084f909ee05ec16a90af09a228f455d811b1f22191454d42d5a15e2aca0bdc8c9020213e427b817b09a2046c26783a505aa291456e8f910c8a2a8a16ad13320921814524425d82360e94824417b959e2acc53584cf0f562b42080c2d504ba040430488c902f6187c3b8876f0dda3a8419683930b36394432288a88b37227446891cf0b7e172c2cd88ca87272324080825d05aa05ec19686090c3e1dc43768747072613148c786450cb90e4e464825d05aa248c08488da865b182430f87710dda186c46280a51ca241120bdc2d504ba23240bd890902020d743b886ed0c8a230216ac10104ba0b5446485d50c12187c3b786e70ee23c4c32484f106590b5e0528afe85ab2324278899d04bb0b5412e81010c120b5c30f87710eee3c4c33290af24ce134408d86a7117e236450888d685af18241e688d485ab0974304861f0ee21d1c78984d1099e046c1d286a7105d097630488c909f2097416b861f0ee21dbc7898ea105a90b5e12e88c909f2182426890af0236187c3b88f1311110976304825d0c3e1dbc75087711e261d1c46484f9099e13441d2811b231e1a9c5328a9314d6473c2e58a8c84bb182430f87711e261d1c26784d1074a046c8c786a714b505ee48084e912050426304861f0ee23c4c3538f750ede1b9c15982d702110406304825d0c3e1dbc750810111be232412e810111c2182430f877b0e021dbc37387710dda3c4c19b82b324661a9c16b81f502124bc42dc922b02f6131c47a417b9192097408088e10c8a05ea084c0490c3e1dc43a8853d214e44cc0fb876b02120e4c34b804a82f705ec46ec8db09d223720bdc6090c3e1dec38087711e26186c353885f02f6131c286892091c3182430f876f1d421dc4789891911bf2cf4470482fa31e237a1e6ca150c3d0406304825d0c3e1dbc37387711e26232427881010baa0cb4464825d0c12187c3b88f130ede1b9c080864509ee13c453b86a702aa2c4c5c6432d949a13c43538155162620bc58341019192182412e861f0ede3a843b88f13020213e416ad0af09a2046c35392c514d10406304861f0ee23c4c3a3810109a2133c08d83a50d4e463c54985c322ce2942080c8c909f2182430f876f1d421dc43a88f130e8e0cdc08084d1099e4ab4535811b074a0eec00d86a7231e1e9c54991451519097612e82d511e63bcc48442d584ba232416a890109d2191448142d584ba182430f87770cca0b547d988ff1212170c8bf90af11f90b56267925b1209097630488c909e20f344bf825d14b22bb45988f8f0c3e0d0c0aa82d484bb0f3446484f90c120cb430f86090ede3a84857825d21e22c7a196c3cd0c12187c92e876f1d420cb24bfc2b314950f3646484f1133a232427c83370c122664857861f24ba133c1e68b3e919323244bf88c9130622e2039d23312a601cc4c94983919225ac304861d0ee23c4c46491eb1696273a464c6230ede3a8446489831e3a49f47be8970993b25ec28589789193327446487cb117932862b291f6993b23243e58c9d0c1218743b88f1313a647ac4b748c9993a182430e87711e26232264fd28712c9267e4cf850b13390bbe03682ef0af5327664e87cb169625ba64ec6090c3a1dc47898c9c942b28543b84c9d9232257264dc5a71cb12d7e86d90d1167704cc095881a9193267445591eb12b9211e8fb87b7017912fe304861d0ee21d1c781918f0ea21dbc3738f13119212fa1e6c8470ede3a843b8875116be0eec1e68b3b0f4e45122e9c5d300d91dfe1ef90830a2e40ac3bf4c978a164c0264ace4f0bb532465b6850d17112cae2508a1a95e302945788a32941b2834595821315d9292e15c8a4a91f3142c59148c99d3e1dbc30482b3172519764648e5111f112fe02690a70a7a182415986a703ee3a9c16b8393021212fc32e4ac594822b149668a009913361429e916b17d307d4319c3a50b6908ce119863300e11fce06e87f28e5715143954be187fe2fa23d2cb190f49166e2cd92b68d5b03fc35640238066008a58cc547163104de04681368ff320843fc479580661e522e2c6110b89) (ReplayFast.packedGroup 6 0x16e4131826b014e025c47583c30f5a08e479c85a71ae241cc2fa85491e2e0be2089c55f0c36028c0a983350b4e0f3431b920f0ad60bcc1eb88d90256044c96143cd8c36054c19a85a7014607f441084730799157e30d80a302a60cd42d38821079a11cc1c381fc88e70f0c1eb855f08e50f3658684d28487169c6b841fd8bfe19020a9c61b02a6169c5a741538c36326c0e680a5066a028c30d82fb0966169c74886c50b4e390c6f18619079a38440fe82431c3e09240a9856d1cee151c7808e8d088a25220a9c5ff1de2157c042815305b6465a0fec01f00624acc0fe43cd8c32169c16785ff241e0f342b58ef10e5621a417086c0879b169c907805b10ad0d2e1a58f1685e70bcc2b5436f838a1d02051c0a306de01c447781cd079a08e441088eb0796202440d88f98ee23c4c54a42398b720cd42ff823891df028c1b788e7079a119c85780a500e20cd4404881b0ee23c4c3768f8d02364ad40ba88ef0a1a2b0496889fe91df2b4c9688a0290370d743118ad709e62aea404ca9d0a1a2a821e6ca3f0a1a290a1b7c0a311ce2af211cd2cf234223ac1e183d70f5e08e4131836f1011028e477802300e20cdc8b891a111ce028c2a4811911f23f9c1e18037079635c4304833722e216e430d85a710360f3473a481b866e206c28689c3138e0ab44c440a38b72028c19b8183118e04642d887f891df23e447386090c3e1dc478988ef09a6046c3538bb891df1824052861f0eee19943b886ed04fe0f2c0ba88ef11fa264c55f8989068e263247ecf85215627bc117895691df39d447748f991ce26f247bc50d131123d614e894a91e7257449f895b0d6625ba477c95b01b225ba476c4230a6d23ae08c88e59676134a40dc6090c2a455c131829910362de457c82ad16e9206e66d851511ca12742e18b568a9316e42a4881b014e0cca474ca270a1628ba473c1cd00e123965ad849d16f11c966c087249197176c9588b2a8f9f13a43e748c98c461dbc75087770cca1dc43a888c9119523662ad88d9103523864958b5309e2245a2b6c5a70ad91b066ad8d871c3e382472180430d81236604b88d891bf129423748d98126236246dc0970126030c0678db691b300443d8402f805a00bc2a741df9fd63dbc0ef449f893e22ba16ac3c105a90ee61dc8ec091af13dc79348d589e223da469c29d12851b26096846a8d8b1b1436440c1807e0302467c5c72561232e5068b2c919321149588a07144a249c51548c38bb60a6e24d829a918323e459048bf8a162c2244ec50f15fd217e42f92fd15dd0ef61de8b809123486c236488981ba4852417c8450a1638cc4178b10908b21142e18b9490bf2c3c59c833b15ad211684c8b9a906f4b645b2833f06822a7a3a2ce990e8914b62968e48905f171c5d2457d8c1615f23e7c4f112611f2e2e08b728f031e0449e476b8b521d0472c43fd9df20ff43b584e08f57122c25b41539b0e054c67942e78c2a0b9c27246d599161eac20784091c5a385436a8dda8f57322c6638cbd0daa1f3a3bfc89d145213bc467476b81b640aa3a2cb49093e2d62364c90b093e243a362c4a1093a246a34bc6971965035e32780d68d4737cc0ab8d8c8d2f37b42048df08cbb36fc697824d1bc90f8e1f18f028bab200c130439d8b860e722e9c3d10965172e07d80868a973a5c72185d91d210b9e7bf82e68a4b03fc25c45058c32052444844bf903611ca233c3d721750d1627c8934867b060c282873c85371d1c3a8918f08ce1fa213fc17b0732141a12ed107046720dc40e412f8c0e1814542410980da15ec14193548203060401b407394261d12038c5cb00e601c408086df16b901c608081c7067a042403981010c3604bc36f892904fe46ac563823300e20a740fcca010a16280a097c33d021201cc08086230ee23c4c097829b014a07e412e850b068909765208f89153d07e60398109067a04bc080829b014a188c3b886ed1e2605440fc850b12f507e65008aa914822a7c2a581f9056a3e341178315020e097214dc3370156323c21d829b08fb080c100916f006d0a6e311877b0e021ddc332806d0ba60a641e38cdb053612841b68aaa825f040409790da868b290c7c48aa0867b01cc0808345067a1b7c5df8b97158a325c36e433d868a01cc08086df177e2b1429e8c971cfd0976091833d04b90d1608480730202186c1a286df08f90d1636f86230ee21d443a38bbf0a7a39fc5f4918e84ff2aac2748aa8821301cc08086df157901ce2e58345021209fc4b586090c3e1dc4789877b0e021bb403989a4868b09fc05242d79922143c16b432d812e024c422427f8212182413f861f0ee21dec7898701065a217c4b5432d8b96042419681010dbe0b5c5b6432d82021b7c084850d0a1e2e2218dc183118d0b5e2858b7484ff04040e3810902021b7c596850b166904262e5810904fe499c1a2865d0c12187c3b78ea10ee21bb416b92c50a162bc213fc1010dbe0d14304865d0c3e1dbc75087710dda0cb425f827f258a0c6c5c982b314a909fe084827f020112fe080865d068a1b7c304861f0ede3a843b886ed0c924b145db432d8c12187c3b886ed014a0cb416bc0a50c12187c3b886ed05ae14945db4345820212fc0e38344897f042432e86090c3e1dec38087711e26217c2ea876f1d424b145494269812e024c134432d8a160cb45848e511459)) (q (ReplayFast.packedGroup 6 0x2ac19b8743032d129619f80ab1c5e1bec78986ed1f1a472c7c542438b761294121884687df03dc1f747d3968e25d22bbc6070aee48da3e7c08f20b51f16083873885ab186c16a80a28ec306e43b047c183ea49bc8a647bfa106145c87c88990a6d1e9630883fd899e13441e183fd06f91e8e0fa80a68d8f1b1c4d0478b8406080401b478183fe1e02384c7b5029d16161388e6c880311441dac4010cfa1c247b3838f04560ed42b985848f0716646b8476b8dba1e2a049c093013211aa377cacb0a162b52257c0ab0876436c7ef84ae8aaf07ec15a853d02ea4b442ab86ee8ed31da427b84f113911da645884e911651d6e4b88b8a8e6f03747e84155971e1cdc0ac815519451cae7db838c8e17445c8e346e7933226cc3b489b88dab171c1af457187a215c2028c0810a5e0142363c29d129d1b16451829d1155150e2a18e4085973bfc16546c1a0e600dc10187a48d5f362c2344129a58e0fc409442bf8c320afa34fc119099d149e939852722c116ce78687710ea21bb42d9455f8abe1d6a2d9d0870b8614442d946698c02493493645eb8ab623920a9c15312ad16c62e38bb48b37168c6ea458b855216a46ea45799732142c5d4456d93b6142c4e84117873e045c72044ed8aa20fb428584ed06c5157e2a687568a930af41564521912212ca276c1fb12c5139e4b581fb12a50f2645988bd115a0f2445c43af915e0ebc458439d873a228a272c22d20650afe15f91c08697099c13581e306950ab623982ac894f04cc2d884d288e704cc2bc4467975a142c5ce43d38ffa0f4c3d743fb9512142c53f43f9965e142c59b43c989423f0a1cec1fb11490bee30d8a670d1629ea17cca330a1628aa179d24515150bc62e1896a85a34b8416840fb81f611ba169cf171e720bc215cc5c311850ab655a84ce853707dc0384277815241b2121c0a9079107fe3e792a882a727ac0a9899683f3170c878839d05361e1a0fbc1cd05e607fc3b88243074a1d1c8c782f303ee18040fc85bb15ca41d403681f52269090e17981f703f245d48fb84870dd246920fcc1cd03ee0bcc05281f903fe0e943b88747231e25ac1a482f91416090c50241f9899e07de19a82f3038a38440de81f70b7602ac0e6861b0aa20c243b581ff0ee207e41c482a3061e200c77a800f094a02f424791231d5e168c62b41f9815615448c2806d045a07d4671911b032e05d46d681f883ff0d74311861f0c120bea0fcc7470dda3c0c4b591fd215623ec581400f9f76003c7e480bc83ef07340528365038a0fe415c81ff04ee07dc15681f88573186c16988c515860dbc15c8e2a87f302944b58ae5259a23345138069141507fe16b850b03fe28aa1e6c61b118a4b341b7c8dd09e213dc53b42f386de0bcc053436f814e07d475583539d5214f44b54035806a450a169c8d711aa2bfa121c35d0ede1b9c3b886ed0c0a0d0c12184a705a6412a16bc2d715150b0e0d7814f058621421a3c207014d0bee56b8b5509e61ba455d42f9a59a28ea0fbc35d0ee21d1c781853d0eee19943a889f30b8618b485f81f70d8e176a13bc35d0ee21d1c932896b0a7a3c0c30285c304ed0bce0fa86dc85b310cc2cd42438c3e44cc29e824285af4b3451941bb88ea1f4a0d8c0e90375066607981b0814f029c0cc870b138d0666358819884871dc43b783a50bd5066612180a78332029c1238365039a0b5c179850d05b10bce1ae87711e2643fc54a898c85af0734053824706ca028c17982d906ba1ddc33287710ea2181416b850d13b10bce1ae876f1d420bcc5bd8f7d24f90bce1ae87770cca0bcc1a389d485e714345cf42d986ba1dbc75087770cca18144e187c10f7e43c431692bb0b86325216bc53d05b244ca0ccc2d703320d743b887770e8e1d4433281cd12d6463c781804d11c613041738a6d0b86459434f87e885cf0d743b88747231e1d4429e87770cca0b6216dc87d12d50b662e1858a8333028c53781cd03310b5e53a81cd152106662868a828227171c8bf40a7839a028c05381990225090e44a89d2847345b48f841ffa59a2a020ccc78324ca2ee2089c95713ca4b344b740a793aa14344df40a38146029c089812f9042294c26740a7814e42bc089c1ff1379029e05180a70046208408984ce814f186c0ff80a70ca62c6c052812f1192188c3bb882f0a1e2c5c33288cb118104be30d84e7125e0664097884a83ff20e40514199908a13b45b040a7814e42bc1e64153842627ba08cc3c315ce044e1eb83c3097d029e08980a7014607140e687a3099e13441eb83c3025612fa089c0a70c3607341b740a78146186c08980a70b72483c1e183d7047217fc01188210a92207412140a78226029c051916302320f0c267411988ce1eb43e24113814e0a640e682d70fce2dc2053c0a30bfe044c2a28617066a054c2dc826304d6046433480a703320f0c23941998c2e4acc1ed8397244e3ce4950859682a7028c08985450bfe186c0a981ff241e06641a883530392208406f83fb05da0b9a0ffc0a302260f344108a5282a7028c08983cd039a029425986170a8a0d942ff82fb0c461dc4789882114a6054c17c81c9010e1abc5d984d305620b6416d811b026612fc17983f90a2207fc1648a1f14d2064436a44738f5a2ab21e6c1cd13790be615e852085e700dc1fc84e482a7185c43441138146186c0a983350226) (ReplayFast.packedGroup 6 0x71445e806913a5054e0078247014a036400782470212275c303861f0ee21ddc3b787510cca3a840a982130a4e27620cbc22f02f904c60078247014a0a341a180d90c8e1e1c09886ed0215036606c8c9e8303290c2858a4081b303642b685ff066a193c80f89bc81b303640ba417d8b860c5410486f30bc60afa0bac3f3139504c68658b9e82132634285898a81b3003c0fd824701b2029418386cb0af1036600781fb1e1e02f4781874d0dca48cc64e40bd939e142c4ec4053801e091c0528b030a162c2a019ca9f0a162a82007c0d900a62dbc4de83630b7600cc0c08821001e18d42f785f1017a0e0c8c2806d03fa3ce40f1820b04ee0424330882f190d04262f88592817b02ac2dd8335037a02f48d38802817b0d2c1c5400f81b2014c5b789bd06c616ec19a8641070e003c2fc85f502123b4c16983892309003e4de91a700a60d8c4de85bb01b20cd4320838710422dbc0078033030202f421f861907be1ed4084880304ee461479c85930cc220bc72e40bd81b20d8c4de805322ea02f44108b6f0a022a3c4018619232e461403681ef0262018406483b902f9036602989bd06c600cc0c080d909b607dc23340d98302014c06c81f70dde18342bc81ff060e0d0c0cb81751f0a1bcc15fc78d21e107fe0c1819783021bbc41089bd06c602ac02983350392065c08d850303fe0a8c8c2806d045a08dc0fa830707f60b2c95541ff83d21afc05e40d980a626f41b1803303022e445df860503fe24b430e87710ede1bb475080d9051a0d8c0c18053066a072428185111e0e0ce41938879046e07a2146c8bf160107fe0e28052830307fc4de80530c9e17f419a901f144616340c088e909560ad42768b5083ff26f42d7805283cb3c3c95c81e50ee23c4c14681ff11c61e8c7c4428d96de07e60fb8abd1562028c0fa8f7511c5014e02989bc83cb4ae41ae8b7081bb065c116920680a7014c2b681e500a603740fc829b051a07d436e92410ed60bec1b7428d933e01b414c828c83cb014c06e81f9057e0a6c1fc86ef03ca1bbc1fc81f91b5a0fec5d4811b1d061a9c0fa8f1300da1bec8ee42bf80a615b402980dd05f20afc0fc85bb066e1c442238b3485f307e464682f903ea01b406a91a70ebd0be636e876b151629dc488896a857f263402980dd0e9607e45c682bf0ee23c4c18b82f915150c5e3c084c7098a3e341c282fb82920bea15fc623246e1e045b48325150907e60688b29172207e415f833316120c5c541433381a2035426d83390e650c5e0688337094a136a17cc2b50c46466c36d877a857f03440388b9083f3142c0fc428d962a14ac7d041f981a2272a0f3c06d053248b20f2c30707f60cec32a417d99de00da06ec05301ba02940c08a0f05f20cfc75285c311d10376514850b1461014e1b185fd137a034441080531b5a0afc30982ef006a338c31f405383f226f441080ab0b76034419b82ef03ea00d467181e5006e087413b806100a605f407f852122ea07541ff800f086605440f380dd177e0f8c5ae41e7905e135417f8c9c81bb0bfc06e41e5937a034441082ef19c600d40fa81f90bfa007c0f181e703ca461414c828d105e1ed45df8cb516b90a362fe883083f326f417782cf10420afc14680d1066e00d4671898d03f200dc10e8175062e267a0fcc821059e0afc14681f5131a217c2dd80d103c6461414c833316521c4459a860d03f10cce4928964857f034419b818305de1c2c01a821d0f4d0a3628582cf106e0a3417987110caa2c1a146c50b13161834285828d059e20dc2dd82bf03f22cb215fc50b059e20dc32a8962851b034419b8b2909b62c042528a7884ab2b342858ad683ff07fc44e8af883ff142c1c9400f83fa0a2400741fd80da15fc8c240a981520f542364181940e142c504411187aa1ed2080c7ad1ea5034606881c7191e00cc08082ef01560cdc23e4101815610ea06eccd70ec6351a068c0ab0876034419b85b90bfe3ae405585b908d60344049843d039606fc19b85b90bfe19042999057216e1e2c88c40d1806617fc06886531d5d03460198a6302022c6464780d101b90406019859f234a328417740dd80661e2c17740d1806602ac19b85ff0302415c0cb86ad035a044430891f7071a17ec2b0806c806702ac19b80d101ba07f410182010aca0714080819703fe00cc8df41ff866e02ac06881fd0406080406e856522ea47dc24381bd100646140e480df0202065c08d828f05160a340e681c5093615740fa85ff0b7200dc088810f02563ab482b85af14e2487c1c38511232e180c12a82bf066607fc72d4333a3ee126c8ba84330a8627a215fc2bf06662b8c49c8b9909d618ba199c4bd03ff3f040ff42bf97523f045d5425588e2211430f850b0ee238cc789896b23f62b4a080c43b020107f603685b90bfe41d206ec0d101560cdc2dc907316321b0406e801d066607f41bd865a81a3026406180d1039a0f1a06ec5ff0b72037483a918481bb07140e480ab16321b040e6820320e617fc19b85b9045a09541b880dd051a0a2c147901f0b5e0e1c1e384af0302415c0cb8511057e3ccc29c91ef0e82152a29cc49b08a614842b491ab0a721d0c4f689f10ff626023a1cae10ed212f46ce897a878f02f48ba83c709750dc62ff917306e2196a36dc1f50e02213a32ac74302363e3436d8f131eee1bec32a904a8e87))) (q (q (ReplayFast.packedGroup 6 0x11141c891e70cdd0076267801d017a027424384b8813b02742128cb3003a02f43218ded1be637bc001801501530644697409d8966007605e801d1bda122493c401d9be6000c2678461078a114c6978def1dbe32cc00ac40b072a11ec8f6868e800700546f8809d196637cc35181591ace3ccc30c800301961fcc8d24003802a37c406380bd02a200546f8801d1a5e027465986a3035237cc0ac8d670152379c7998619021e07540c383651b6a03c46f480030fe6379429288110dd237e488d81471b7d03c604e8cb31be605646b380bd02a21a8c0d4818703aa3ccc00a8df106a2208c28340a98152032e00a8df1018f14c404e8cb3018e140a054c09d19661a8c6f981591ace3ccc30c810f0352007469780e3002a37c40a880bd1c7e061c6f48db50fe61e3c2928de50dd208c488d8dbe813b00546f88109006310a46fb401d9e96007200ac01502a240a400a801d819606446b34015802a00743518cb2802b00546f58151017a091200ec1a9002a37ac0a880bd021a053c815801d1ace00c46f981591966106c04040319a5e06a40a8810d0152053c01580f101ce37b403581a902a240ac6b38043035e36d40a781030062045c6f4819d02ee379414182c30139045e0d4814f00560ddc444875e821b04346fb41158512124c807410d802a37ac0868d6702a202f429780cb819632ca088c44307b1043605480151bd634bc0a880bd1bee14bc0868101012e02646f28def196600ec073849b223a445433e8df91ece02ec6f6869710910436659803b09360e641cb8def1bda1a5c84e410180be417c08040a9802a37ac6978151017a0914659803b1be6104c0ac8d6701f202a46fb40f98f2a0e5c6f7909d1bd902a605e8151002a37ac1228cb31be605646b386a31e6618640c9810f082634bc01d80e7015210646f6909d1bde030604c8ded1846137431f80c1088642ca054c05f1a5e32cc01d80a907ba110c04f810d0cf902a66f38d2f0aca158c6df826b108500560a880bd002a0ffc2078087196500566978451074a126c07c80a9002a033c82f81111f3900560788cb300ca11440a8905f022a091c84086830e5a1df4291872b05460e041c48247210219e46f48c23037a200c00a827904b2190200acde901ce022c05e80151bea12443dd4115a0be37a40788cb300ca039c04580bd1c0619e438182ab04da0a0c144871f002a37946fc819d1bea0f3c0988db4822337a404a8097013232bc6da8de508d20c4c41440a981f232cc6f38d2f0222114433e87551c721764123824b1b7e02a46fc411199660436338868c81f334bc07c8df68213054406c40f982a202f404384211be61de46f640f188f211dc6fc87d91be903be228835881b302f4043409d811608f495082471bf2027414086b8817b02f408440cb82b237ca064cfa92101031e08b8df2817b03fc6f880bd1bd6032407b8cb325ae19b4386869b028237b426b8d8d018e09946f48db525b60442064c0f7017a37ac07f8df1196603246f68041071e08d2064c4d70d4502f607f8df1017a11e423a80d91bf102f66f980f1017a032c65980c90d4605641748f331acd032e05e85f70186015406584e3072e1e9c3d68f20819703bc6978055017a17dc07c80ff1be2030c174811509ae221c6f681611ace010c84e8def07321e9c79040c981e232cc063c0bd01f2032c06380c90e7e34bc347866d0d3604346c682651b6a0c7c0e4920c821b02f4174811520c6073c40340f181f2032c06480c31bd203c469780f70eea32cc6f382731be604340ce81a11b6a363426b8ded022e1a3c336870d109204c627f8dee822f0564088c1871acd0436659803b011603e40708876817b02f40788d2e817b03dc6598df3021203fc6f881111bd6043435187790179043608680c30196042406487751bce03dc65980f91032091c127824b1b7e42a46f24111821a030c065810901921dd46f380f7196603e40888819048e093c1258dbf1bca018465585651bed044608680c301960424064877501ee32cc6f980ff1be2308c35181591ace043c26c84d71fa618fc0608dec821b110c08480ff1be211246f78451216637aa060cde71b7e03047d48e38821303fc6f88df5021214a46f941099bea03c469780f7021a04246f7410d81ee32cc01d80ff1be211dc07c8e7d01fe37c4065844308a24a046f5410b9ece4c7a060ccb3018236fa084ccb3007603fc6f8847701f2112473e40f981fe37c46f98413081a101c6598deb1bda37dc07c80bb1bce17646fc40d99bee02ec6f640bd89ae37b2054c6311bc9014e6008640806714f405588050936045a007c33f056a05f2003c00f048e0294084800f00661bdc4cf833f053a0d9c37d86ff0df21b3437687510cca3a8405e822f0b860c64935817d04a643f42ef810d000d00ce01980d903f20794019c03301b2003c64f92cd02e900ce0198153235615142ff8821001e091c0298f1b015210f43da91a51f5502a600782471e3615142db85ff104202a43da405382a615148d585b70bfe00cc41080d90ade0b54088403381b207dc0ff8033177e04c426d403381b2054c0078247014a186c8d58053021600cc0c089290b660952085c00f048e029406c86090c3e1dc43768109021607f2029c1ff01b2014c588916716b907fe05e800f048e02942e18255021207f606c82f30c12) (ReplayFast.packedGroup 6 0x212438b867700f5009601280151bda0ffc02a8696804b00246978df1002a012c07580248097004c6f78ded10921c5c33b80091a5e005400e8d67000637f4012d01d196500566f680131bde0054012869d0e421a82012c0131bde37b46c68015009e21241ff839508f6009400e8d67020a01ac0488003017a0edc153826525b60b3c6fa8db51bd2401c6df8049009610dc391865903b63e1c6f2404b817a025435a80130095013e00e8d67020a004c6f7839508f6000c05e870f0e261c8476d8437076e0a9c13292db059e37d46da8de9012a1ad4025cf87230500966c68ded002637bc00e8d67000632cc01e804b004a2122025ccb3019637b200acd8d002637bc6f680151bd611340258d2e804b1c4c38b8edb0cee009464c404b803a359c08280131bde11ec00181891b6a37cc0cd84030096014434840159b1a013c6f884431bda02f402d8d2f002a32cc21287ab09bd00560098def000600546f9405b9b1a013c6f880131bde37b423d801d1ace000c61181891b6a066c02d8de71d6a32cc01e80e91be6102c03b80510cd9016e02d825f1ec9013e0098def089234bc0c48db5033600746b381051f6a066c00e8d6700063262009c01d013234bc009804f0106027c6f5845b083603ba04fc013013e36d40608df5003a359c08380991a5e37cc001804b0d221a6c342901d1b19020e0608df51be637b400e8d67013e36d408380991a5e000c08081411bd5004e0608df5013e36d404c8d2f086602f40098df1090e115c0418ded25c60422060c01d013234bc060845b09a611746118ca50a66001a060c0c11bd600746b3809f1b6a041c6f980031846012c34886ab0046231c0bc80b1033606743498d8d1bd232cc1768fbe818302640a08d2e802732cc0758012813f02640c48d2e813310cc04f80c11bea32cc6f9813101c600746b382410132045c6f5409f818e002420f809e81cf02f498d40c7803a031c6f5810d0011031e6f68df301ce01546c6801d1ace031c0048081a04637d202acdf3003a359c00180bd02ca020402a8deb09a64baa073c0310011031e3428edd10b5027e61180bd013e115424784bb21f23ae2060ccb301c6004a04fc48f096d020e9768043883a37da009cdf31bde00746b38cb3007a000c0098df1082601dc33987070a5200746b38003098e13ea009cdf3196602f42438013097200746b3803d0006110c22b84531a5e37ac20880828027148c6f9801d1ace32cc01e800300ea19cc3838013222237aa009c0bd02fe37da004c0030026048c030813d196600246f3886f048e053a004c13d018204f406382471966004c0918061003a359c04f81071b6a02540828d8d0012040c6f880e70086000c05e80830d1e11243388def0f6e13fc0f18df51bca11dc08a90711bf237a40d287ce827b004c09180bd204a37da091cdf70246004c05e8ebe824704f4063ccb3000603043b1409f802600746b380430006031c1cc8117013e32cc041868f0ec6110c33782471e5a048c2608153027a018410683db0aca10c20a9c01d1ace010c0018013018e045c04f8cb30106110c912414f84963cec6f2413d848e026c05e814f2276197204fc013017a4c6c04f40ef8732345204fcdf1002637cc0638117003a359c0218003013e110c07781230d321cd48598df50a5213ea077c0c700260e6404f844300aa130407783da813f37c400980c701ce00746b380430006027c33e86950246130409e80ef884e37da063cdf3002637c400e8d670086000c05e8def0892031c65980ef07fe4962077c013000600746b380431be237cc6f78449018e32cc05e909d263637b2063c4130105004e6f88deb002610346f940139be237ac001801d1ace37cc701867d0d2a039c264804b002603ba04cc09900061a3c27f80c71b69053e6598dbf000621d46f341418282051e0c485028283116c859413da1c634bc0738ded08ea02f402a808102ca000c05e8d8d09be07a41368f37026313fc6da411787fe0e6405e811702620de46f8413189360ffc00e933b0181045e1ff80bd08a6496406040c7803a359c083866d0cde1aac33d8179017a067c0ce8df51bd212443cc875f018d04361cc8055084a1f52084c01d1ace041c24087388203216c312804a81f3110c22483db00b634ba078c4111be5032e2058df2818f37947718de6818337c465984131be502a62448f04803b061c87b801c81071a3c071906480a31c3434d83e7002604f2023c4191bed007600e80068077460c489401d803a37c40288cb31be6031c01d8d8d008e000c0c38db504ca3b6c339868f0151014606380bd0881011e05e840d082637ac659805f010500ee0638df3003a37c405e803b082637dc659816100a100ee6f9801d1be200ec6f680c70006135c6fa852902be243a01dc0c71be600746f884c100060f9420380f1021e032c2948df51dbe06440af8f3309b232cc697879f008e00ec00a8deb01f237bc08080c081e300746f880c71b1a03c476f8cb281e3000c7398edb04ca061c6da40cb9be600746f88407018e1304001890f09f605843838e731965031e6fb83ff1be600746f884c1000602f461186e9018e37b436f81330256133c29783bb196639cc76d870709f614a46fa8191035a061c6978db5002a09946f78d8d0132231c38440478282011c22882d0818f1064267409da5ae)) (q (ReplayFast.packedGroup 6 0x12e021895f004617f43278335039a26bc003850d099e26ac2c6926700964b040598987136a26c42ab89468097008c2fe850913720d0c4c3404381de010c02588ac8087008c4af87bd0086035c4d684d11e1e046c4cc8a61056a261c03986e68087054402180230c2213840d7850281af03bc57a404392be25d402189ad024214444af89b90f363c1a021c04312be25d415981510046184426784d102360df453083971df226641ba80d68087054432580f112ea054407780230c2217f4296815506060e1c1bf81870c56190402184cf0ac6058c22c8506808705540c881870086368466c8db91a9204e4346866d0d564a4a078c15101de008c308895f09ae0df426889ad008609f2077c0ef039a2662077c0ef038e22b2077c9b912be19144c380ef02361ffa077c645130e26e44af84d1135a02f609087fe8047257c07c81f501de26ac4da89b701e21ef436e850f136226b4267802313720f0c316878b017903e607789ab136a26dc05189b105ce26e2078c95f136e03bc05381f501e2261c50e89b881e326dc077895f014e07d45b78f7512e903be07780d1128e257c4db92cd136203c4933800681e303c44af89b7259a26c42ff85b70ca103c64dc80f101a203ba078c9b7017a18b44da40ef936226e44db835d0ee21ddc332895f24ca251c2dd82b91369039e7c681f50236013a069c03f01a6161206ec2071ba903661ae87710e8e0b6c00340cb90fe07ec19040c7853a26a2060ce5d0f0a3dea05ec361133102ee00a81a6810f46f4043808501f502ce283845904fd02c64998f8c8003038c8858000815b4344051409f858a494a009c59f002500c61678e5719aa39646a28e130006104c018409d8a8e15ba04cc5ff2441020e4ac894103f625f2040c79113c901de4b68c1080eb0e7445a406792da376202dc6410be60c8a02ac7fd14ad00ce2e185bb0065014658283d1243a2392013c5b70bfe03440528651004e01c2027c337015603742bd404781d2441401f8fce808726bc27589ac80770aa4103803b0086012402792cd00a2372418682a9040e0124027803b00864b34028858b0b36011c02a9134808f4b3402880470a823aa402ac60512dd011e0a88dc9060a0b3c6ea83530bc615543a3875d0bba17840238cb1084205a48be4051853a2572027c03b0086012436e893e809300ec021804f0ee21d1c02483a500a101269238049053a00ec021804f0ee21d1c02a84cf12950156028893f099613148bd8649128501468c784e6809f0d743c8404b8dbe001a024c03b00861e4431684e6808f15cc23c80eb212a4b5c6e7866d0b0e3d0410d8dbc808700ec10382a90d8e010c02385a30b5215cc0248151009e0c14167804b1f5a059c0b88d651b1232c4082803d07fe0edc76d867300ee02c4059914700ce10746e7404b8076010c02385a905521b1c2d185730092491c1b686fb0dfa1dcc1ae861f0bca012c26386df1395012e789804a809f1b1c10382a91b92491c1b686fb0dfa3c4c3b9835d0c3e1794027811b0095013e1038dc9038e0fb427484d113950126103830d1b92491c45a836d0df61bf4789877306ba187c2f2804919820564025c2c9152501261ff84270e2a10846e48e231c4e3894026814504560e3c69d870f207e02b2023c2a90d8e38a418282cf061a05441038dd5248e0db437f8fad02ce05c43328d6d1b2a332c0248105027e3b6c339894f00ea03ac74e40438d8e00ec0218fa1248d010e36382070552374a01dc2a9040e088c4b6858b0b36278c4aa822305523724182830d134e00ec6e98c0f101a1b7c53f850f098e13145398d651b9a0e8c02f8127046500ee1a486fb19c100c681a868c804b0734003401d83a2001a00ac5c70b86279a009d0af00131d2400340038012005400180471bd5000e6f9800907fe00746b38025196600f400a80131bde000c264809d008637c2004c025196600246f580f1001237ac00a80131bde00746b38003017a37cc26984c9121a00c422181c7088a410c6f84031803a00246b38deb1be6132401280131bde00c46fa8391196600f41d987050e0608fa018c0091bd600946598015003a359c00184d702e637cc26984c908222432004c03b001200c46f880131bde00541cb80251966000c6f98413009637d42948b45121e1b7c07c404b806237c40128cb31be6104c01d8015072e004c6f7801d0006135c0b9890b09a203e201dc025196600c46f880eb002637bc00a8df7017637e423f801d1ace00f400180bd088637cc20980770cee1cb42ec84a31bce14a46fa81ad09ae12540b9878f00750026018804b001234ba025c01d0096148c0098def002a37dc05d8df908fe359c6118465194a06242998db50f8a37d2025c0311be200546fb80bb1bf20e5c0098def003a13446c980f90e520f6405183bc8063005405e8489096e308c05e80150912004c6f78df7017637e423f801d1ace110c22f80311b1a135c6fa84bb0a463ae43e2818b1b6900c605e8015006234bc04080251966038c00e8d67007a000c0d18c9920c21a72018c4612271009600a80e7002a00942108df6804b00746b38deb002637bc0128df1088a37cc264840d00621abc5a14031803a134a012c015004a071c7594025802a107c06c40159bda0054012804b00620152025cded1966032c00e8d67007a004c6f78ded0006) (ReplayFast.packedGroup 6 0x2e8a063c6011da6223c77e84d2801b003410240b9801a4ca205bc00d10ed02d600686d2815f003425a4017801a005a04fc00d0cad02460638956811f0a74316896a811b3c6408b8302809f013c784884e811735dc0034089811209341278c32811330341258c0e801f06a4408400d8fa21f6c0068091011e3d341ae400d8fae050c006800f014a1f6c007808d0f72053c3f08e350fb9003e04f8006801b003c0068517028d00362fe864d1d5e003433f8153063900360068091011617f43268eaf011204dc29b929f037e20440aa80af1a660a2c254809f028902be048808b1a9602bc05c80b5016e424c18041558122022c0548d56826f022c048800d026e0cdc8f082591a8206cc0e58531100235542ec8d58801b17f43268eaf001a0234045922502aa347c0df81cb02c23ce468c8503100242cc6918d27253a34720b0c1cb037e193411b81e9104614da0aac5fd0c9a3abc0a9d22509fe454a007c143001e1934021c5170a6d003e02181f10a620554268800f0f66054c2878531011a42dc42088851c6a20aa0aac187032242dc3e6808d0116023c68d81371aa2175c68c8d270aea347c20e8d24801f1ecc32685fd011e1a940aa87e30fc21fac00787f082ab0554412814f829e437a0afcce90d8d0556045808f19da1bc436782530f71054e045808f107a1f94129814f910233820a2c5fd00523abc0a2885510f621cc43090a7075648420a2c091011e143c4298863214a219a0a1c1cd022e024404788a11016226c0a1883319da43bc378414391360cd444688a1014a2dbc40f860d0306228404680910116023c2e1850d207621ac19c80ab10f20c9c3438d26828300c400340d9800e050406c90c705364b344078601070a2a5c2a683d2828303649668aa681b3499406c413f8c3600ea083cbfd17ee176460140b3872e494a018c4d10062026436f8edf013e00bc059830b00e2032c1ad89151e6614b2059c031099e026476f809f005e180405987fd058a0f0c1cb86150e9e168429a80ef839a12ca059c1bd066e21c4253812b104200dc267817b234e02cc0558803005900c6267812b066e21c425386df005e00c40e487f880630cdc00d8031072e221c2fb8851036a43b204fc4cf0dbe1344017861106fa0e5c0958117066e21c425380990c020504326928f027e00c431f81ef0af6027c077810682830cdc5a6809922e2171207ccd9919a2055c72a40c18612395a04cc4d1099e1ba407c402d9f6209aa015c02d005604fa018c0370f4e4b2a017c6010c3200bc7698099249a082a017c6df0132050430c8601029e00c401785fa8063051426783bb08e6134409586190c0200dc0f6814508e6133c1dd84d1025600dc0a981430282186430080c123124c5c20c83f5082e106c0f7830d1eba05547d38199006105560c882608183054c0a181410c321fb40a781530132050c26b830d0b4603020a9c4d1029e02640a08e17005e051437486190c020ab40f783df118e20fc0c6851f0ba9053e0a2868b029605043008821255a09720a2c4d10132050430c86011c2e053c0f681450a9e3f4c267414f829e05160a285bb0132050430091071075053e04c81450c32050c2dd814f0b42058c060c5cf0181053e3008619028202640a285bb20f2494c2674145828a133c19b826902821864271918d072e3be43108e16828b0cdc134809902821864300814b099e017c7e983dd10ba00da0a1c143013316e42678141066e385c04c856104d2035a0a1c1410c3218040a1814910420bfc17a81ed0ead050e35881410c02186426792ad09a23f4c08b909f11b61ebc0f7857b24a6050c31b862b0832385c8dd90b3028a2abc1304145822e1caa0a1c3370c021864268909f099e4ab40a08fd3022e236c3d781ef23c21cac1314141a55a134415e81870f42141a09fd28f006d04e609c864b1eb61a2a09ec615177904e61138229003e475a098c401210101660f08058824f08e491a4123a2da4812089c0850225045e3278335039a045c0034119a05240c413541178bfa133c26881870166190208ac949053a266a089d19509a504367c4898c82133c0c4b541058a46001a07cc18704fd032e45e810d0212041445a88b90a7a3d5406588af0a1a03e477b88b3116e07c401140cb8212044c32688b90bfa229408288b50d4a22a406580331145044e45c810d020a22d437483c9006601d2086c8b9114a22c428788af020a22d408485fd000e193435288a9056a3abc03a8b50821322ec4528105116a22e429e86dd03ea01d445e860506ba44cc3b883a50ea2133c2da83ae820b04143cb8109215e499c26792ad004622bc45e83c3093a043445d86110e9216642ad88b70b1215f445483430d3e229a086c4cf078622f493388af215e008c2688797014615841ae87770032199430a8113116d042645881090a1e22ba084c8b9021222ec08288bd0c5a03440e686c48213041432688b10bfe143c3df88ae820b04140034107a15e133c06b87a4820b22cc933850d115d04060fa811b21b6028a07dd267014503e645c84430b8203e4459849f218e050a07cc4430aa219343a484cf0b8a03c628b88ec81df15143c140d787960462039d1d511bd012e1ff877e808717f432687bf0961008e01189990096010c19c89b9067e03544c3402380963c3c011404b92ea010c02587d31331)))) (q (q (q (ReplayFast.packedGroup 6 0x122c05b8e6f178206b439f8bc304423ccc34540b7891618ec0ce8bc501fe14c427f84b9178606442364083808a0ffc066802d0ae6002c01f80b7188231c462d80e904e601e43368f4125ce309c2c18c730362020c61b8c6f012e0a2c35f40b7807e00b4066804501b60ffc2b9800b0be217bc07184231892317c2ca924301d209cc1498079016e03fc3368c850e1a07a49458c7681c700fc01680cd008a036c1ff8573001610bc0718c3f01d201e4336870d1e824b9c6128583263e31a205bc1a5016d038e1c780e300f700fc1ff85730016016c336870d1e820fa405f84831842160c625405b87fe002c03c807b00b605640c88bf681c70e3c01f83ff0ae603a403c866d0e1a0faa06dc3ff0ae6002c6408bd9188e31b4211803f01d2319403c838f0cda1c347a083e90906320c2c18c2d017f076405f4045819a003c2ff85fd0046036c24c8023001e002c2ff860100962f2c5e78bd304e601ac2018bd107b2114c230844317aa2f0423d804501ca093c76781a520462f6a025c023001617fc31e85fd0c0218ec208840b18c231041ec8461088609ac5f5824f0e4a054402540db978e30542058c18819b00b406685ff0bfa4bd2066cbdd19020fdc039c63d0c6a18ec011807301b6017c061c12500a500b6016800f25ee321462f81a517ba306c01f800b189209cc0748c81016e31c475b80730b9e030a05bc40b090202da061c00b17ba312460d8c5f190a321c074803f04e6020e0d28485016d016e00580e901c62f9a016c48b005a030c06680cf102500b6245800f001600b402692f718ce2f746248c1b01d203fc811853109720ffc22180790cde19ec35b8e3917de1a2463b8391076618f431a863b190213240c88052809b016c5e8804d178d00b62ff85fd005a108c2d0402d801e002c5ee8c49183603a401f90230d7e14c41ff8ae900f2110c230866f17de19ec71c400f805a03f4041863d0c6a180431d800f083a2f74640814900a605b488d810f180e055c065414981fa003c20e9308801f03f4007842e8223227c103400f8bfa17fc04185a3040e03f400585f10bde18f431d811106121a2c1708597001e099c91c85310d12062428341118bfa17fc04185a301fa059c34540fda5e6008c5ee8073190103ce2ff86010732114c1f04083810600b462740db8bfe180420b8ff6805b018400585ff0c7a180431d8207006a425c1f084610059020e00585ff0bfa30f45e6804118ae16a42d1841d07fe15cc628881500ef19b43868cb880e71044633405b808200fc609401d80e6029a005c05b003a17cc00585ef1f3e0ddc02d400b801601dc2c384350106054400e860105c2052c06d8c1122364c2a06dc0770bfe17f40fa85a9003a18f402d82e101fa002c03b858318b2052c0a6808302a2087c14285fd0c0218ec15582690a36090c0538c550f02170c98a4083803a020c0a480ca8107002c03b8587086901de041805a80eb17fc2fe820700ed007603a805b0c02007203ac5ff01b6081c02d85fd0c020c24608896d00ea07dc4e584f118a9036e079805b054a0a8c41086010222036c28d80068223016c41081bd100503ce02d85ff0bfa16a4041c38318ad016e02d811101061cdc31d863d065a3edc2fe800b0bfe17c4143933720d64044187859301e6368c91c405b82221cdc00585fd060a31342ff85f10c7a18d431d8071122a016c9278fc50b25020e7db85fd060a17fc1038c11248e020c886808106823132088c5ef0be617f47ce8287050a3d72079c5fd0bfe00ec1238601004616a462b8c7d17de2f74186840f02a2319c0888724801717fc2fe85a3001503862ff8601079a24b2005c00b0bfa173c2388c868017173c64380e10176173c64385ff00161f2c5d7400b845a18042e78c87108a0a6431d829b01ae1dc43a3875113ce463c6e190a3074a03cc219800b08d9038630085cf190e211441082990bfe30ec070817312d62ebc5dd92650c0a224c51b849b0a1e2df42bd886523ed05ce2ff87cb0c02211414d80d70ee21d1c6e180f30b560a6c06b87710e8e15540fa918f074a1d442da86490cbe4b344fc40f38c5a2dfa070c5c1187617fc2d8829b01ae1dc43a3850f07be03cc07091a70b8e2e0a079c29b12d64b341678c3b050a077c61740e181be03840798bee81c309ec06f80e10d0243d20b4c96d17e5013e08d804e82c3171c30582c082ab0a748ec410194be2592037cf75020201ba0a9c0e5049e0a820a7c1c71c21019e1038066825b074c0e0812d0d9207a486a4147891a3c920a2c61b0ba104360868964828725a47c48990826f382c3d7412f8c2635da094c331030608741d440d78c3e181c1ae8145005e133c094889714722a5c96680d7176104a60a284cf074a134408d802f0c3e17942f1835d028e04a451a85530e9a1b9401782c913f904a60a381450c460d7409486e90dbe04bc9668345136104be45284f914d104a60a28129028e420c5d0925682530514017835d0252050c0978136828704a40a2802f0c460d7427984f7029e050c19288d101b224d20a7c129028f04bc0a24129828a00bc30086230c3e181c301835d112e28e45d380d909e613dc5d88b63126e03ec86b8ed30251051630f86070c460d740a381451509051e003862306ba14145d088e0828b187c303862306ba14145b341439362036450b413785ae) (ReplayFast.packedGroup 6 0x4c3400240458bfe17f41ff85a917c10106300807900fa00f40a8813517f100fe000863b001618f42ff8037040e227c0eb82670bfa00b42b9800d001e2f5c5e485d925ca2f745ef86c30b52160438b83ff008d00162b98005184a4b5c336870d04560fdc61340058bfe1804055930e800300fc12d800f03c6425c030805d007217fc1038247005a00342fe804100022f5c5e08bd10bb242042288bdd17be0ed42c08bd2800318ec23785ff0c0200145f68c6305be0ffc00040058ae617640028c67184a31a40dd858118c100162b980050cda19bc386867b045642045f78bf10b022faa020c00b188a2f2c5f38c3f0192001201fc00b006e31240058037181e003461081d9179600fc0078c09188a17f401685730bfe16a41ff907b0cda3d0410a92e90b02399462040378bfa00340168573001e002c2ff863d0c7601040228bd7179217649738bdd17be1b0c2d480370b021c5c1ff826b008f2f4c945822b2625011601685fd001a01042b9800f001617fc31e863b1812011461585d9185e30c42d480370b020ffc1358c2720f619b43868fcd045630a496f8c24808b00b42fe8041007e15cc00785ff25ce1aec7a0867b0cda20541ff80490b5231f4066800525a6319a020c573001a003c5e38c0b182e06ec2ec8c151836160460e4037805a15cc2ff85fd0b520ffc01b800d001e002c0208bcb181e3084604821720f625b4304866d0a2a3d048e140418ae617640208bc7181630740dd85811829010607685ff0bfa25b40408ea51f8209cc23b81a5015e2f2401f80b8806f0034007800b17ae30ac6228c1718120b94973402d801e17f42ff85a318fa002c62485d90b9e321a006c00f001617fc31e85fd0c76084400685a322be312463e802d006e306c131896d12a2253c2ec8576806f002c2ff863d0c760784088402d8bfe091c103800b1892306c1248c3a801b00dc0078041008a01240168037001e011c0064049801e17fc2fe83ff0b5213f2023c5ff040e15cc023858318fa31c47588c1a808f17f42ff803b06ca081c2b980470bb2307401f8e6518e5011e63f8c6b182e09d401f88150cda19d438686d92516054c63a92df17d900362fe85ff008a00b410380370ae6003c02485830b52011c1ff800d18d5012627e842d0045011e02685730bfe17c42f785fd0b2216a41ff85d918e6012c6344045806e003c2c3858f18fa1764643402d806e003c016804197ba160c5ef85d917ad00b601b800f005a31ac63885830bb231ca016c0370ae6003c005863d0c7601042c18c7d09fa008c216802d04d6306c96f803f102a011463b4041806e15cc00785ff0be217bc2fe85910b520ffc023800d009231a4020804b84561c5c33b88148093176401b400d801630242fe8c7f18c609d42419095001a0544629830905ba0b8462e81a11809011e005863d0c7600b413592df008e305c63a803f16662052023c5d9183a31e401f8815008b3fc47e640378016003c2b98bcb1892161c6208583189631140228be7006e303c007800b188a2f2c6208409004610ac62392df18860e5403d40458016312462280eb006e303c01f84090bfe18f42fe86010c76026c135803b12da029c2218093008a0224145812d000d0116050810b0cf900de00585ff0bfa00b49888059040e30fc01c8be7048e04c2016c06126210076005808917ce2f8c1248be4801f17bc3f9804b001e17fc2fe801d1902306420e80db0b450076035804b07fe00b40078037008e015c211804d003a0124022866d07fe205402d404580161c347a08073008a0192039cc0b1b823032032cc41184230fc1c780be808b4b9c0228cb918490076007804b005a01ac01b804700ae108c026801d009303fc3cc401d8522108c1ff800b0c7a18ec13180490cda020c2ff85fd0c7606ac39f896d003a00ea024c00b0c7a18ec131842307fe1c340328049186a32e461b406587fe305465c8c1280931c341ff800b0092310465c8c3e80930ffc2ff85fd01d209bc12480790cea1b6415083650091015e1ff800b1892306c2178c7101d200fc03c866d0e1a4a2c93f8c76808f00dc035804b07fe00b4007800b083a105c6248c1b009a03a403c866d0cde3d0433d92e7185e019461d80471f72015c64385ad18ed019660d800b18921e6407a901517dd015e005841d18922dac98284431c722fba01bc04b07fe003c0398417009a01ac20e8c1b0016312407480790cea1b64337867b25ba019401685f10be618f431a863b10420fc40928053019a03d402b80b700ee31dc617839104e2034c0ec809f059e040c981803706ca0d340f982a1048e083a066cc1b001631242ff863d0bfa18ec1358bef007625b41a384431c7102de0058c4901d201dc617827101a60b3c98183650542054c12390e517dd01de148879280e701ac02583ff001e002c31e86350c7601cc6248c1b085e31c4074803f024a0bac0298c7700be03ca039c57325ed01ae01685fd0bfe2f742d1804b17861a2c7d78bcc8097003c2ff85fd0b522f7460d8c8100e6012a022c00b18824b9c613402d805a15cc00780cd008a0ffc0358bc718363054211804d182601dc041c00b102a303a035c083008a2f742118bd1005a03345e9800b17960ffc2b9806b17921db4973406b97a6108c5e8838f00d62f3c1ff85730bde160c5ef848307d23d9c26e800b1796)) (q (ReplayFast.packedGroup 6 0x263c06a888b13c101260e6805c804f01740e6802700ba016c0688838804f016c06b87711e26009c05181f5009e151402482b1058e25744b7808f127d013e01380a3009e060c031404f814607d402d80d70ee23c4c0a1804f150d018e198821d2071009e013805b01ae1dec38088f300b6035c3b88f1300c607d47c48993130a265c469862c80c7016c06b80630ef61c040328ce11351019602e805b0c0a01944c280fb133a01a428288aa80cb1d2c14e862d1325018e4a289570e96250a02ec05b01ae1dc4789800b0c3627540318065254a0174086406580ca002c4ea805b12ca035c3b88f13014607d408682cd023604a2032c7c70016275402d896501ae1dc478980d1014607d41008203059a046c09b800680c71f0c02d80d70ede3a843bb866506ca277430289d900c6091c93e90f10c5a49dc0d282730169018e00589d500b6259406b87711e2602944c68f8900bb07d407d800680b701c400581cd12ca27544bd806f000d013e06b876f1d421ddc332804f124e171c9588942809f035c3bb866512ae06144f7400b809e00c4005404f8536016c06b87710e8e013c02e806500d6154c26184cb000e002c2aa8337074e0ec4287876f1d421ddc33287511e26091c0a7806d0c0a17b415881dd00e62bec413806315d501ce005833701ae1dec38087710ea2013c0c180d506520ce41aa822d067a10cc8518369164901b61238afd170621b453a80d505920d5415b82d9067901ae287804f01ae1dec380853d15f62ae4592406580b6143c02780a7009e035c3b8874700ba07d47818b6f15f5017602d804f00ba143c4e180d70ee218143b78ea10ea22e4c878831105290176027805b00ba143c5c1405d809e035c3b8874700b63c4c8c78dc309963e3453a405b809e016c15d831b0091016e02790d3000e07344ce874b13a5013e14d800b005e01ac14d805b01ae1dc478987470016013c1d285530bd20b2408d8dac809f002c02d806b05361b740fa80d70eee1994027806d001616ec14c82570b9a11ba027c5bb000e013c02e405b80b60a6c06b87710ea214f4005806b0dba07d43a3806480b701ac14d80d70ee21bb4789800b00b6264a035c29b01ae1dc43a3810903ea1d444b5800b0a7a0196319918e8017002c0fb80d70ee21d443a380651e061e442e192bb15e61fa2032c95300ca002c0fb80d70ee20d243a38109001607dc06b877106920bc43c8406580ca002c0fb80d70ee20d244b74065801607dc06b876f1d421ddc33291f90a22176c24d800b21aa0362031c6050c5a4aec93b90f1052a0a7c0d2847700c501860e6814080bb0cbc7f6884c80b7039c7c440018002157a02cc0012359015e0008ed680a70004352404f80020a5a026c001213d012e0008eae809300048cb4047800229c2022c0010a990106000879c807f00040f7403d8002190201cc0010bf500de3c489ca806b000430c8d3f0bf500b636f8037004601c4016896b114a13e44b786230eee199493b81cd020100b6016806f004600d40fa813b059a453437284f90ef60d744784037a4ce00b201ac02d014600d40568571243a17aa01ac8e7000d00b603881c5039a07dc30d92170b520512010c1c7000d007e27a8022803b013c0f3400f893a008a006c3ad0045002e2a8813e800b167c09740038a12000600780010c7a18d431d816b01860004001800d0bde205a001c00102ca00042f88003001a007421085ef0bfa17fc005863b0852168c2cb8021000a18f4814846f04d600ec09c834705c201d200ec00f000218f431a863b02d6030a002c00d000600040058427084a0012007c5ff0bfa12640018c830016311c0008c810852176463d4005990e31242ec8c7c800700040019001001e049400280030002002c2ff863d0bfa18ec60c896d200a09aa007c00d000a000c00085ef001e10847a38001001617fc31e85fd0c7640a40b5826b02d1003e000816b0c76002c31e800f04d600142ff85fd02d1003e00790290001003e00180010c7a18d431d816f00a50016001800102e203dc00585ff0c7a17f431d8005001a04648148245061a0d1c23784291901003600183ef000100160028003000205c40078225001a172a007c005000600048008171001617bc31e863b01c23ffc26e826b04c6125c147873e801b00042f78f2b044900162df85111f82002c31e863b0006000480080f7035a200413181710c02001400690050039003646884f114550016002800102d62ffa002c0030002400407b81ad100214440b880050b7e04943354005801618f431d82630c0204946238c19187209244688a2b024227f2001c1c30002315c210800101ee17bc03f84e280030034007800b0bfe17f401685730002000c5e58c33184230246e08f410cda00141ff85a91891001600585ff0c0241ec03c807d181e00e401e815119c604d45fb40038bfa00040168573001a003c00585ff0c7a18ec01b820719c6091c44f801f03ae00fc6048003185609c497286bd1e821b5c33682a106ca01041ff85a918f9000e0058c090c7618f42ff8207113e075c00f824719c615cc31a8601008a000c1b2800500f201f401e8151026a2fd40298107037616045fd40058cda19d47a086d925ca0a841378c1e8007011401185fd0c76002c31e85ff040e227c0eb801f04ce00d46718573008219b47a092e50006) (ReplayFast.packedGroup 6 0xbc67489eb002600c40e380cb0b9e020c8f0800113a60cdc057809105523912017c02f13c900c600e89a90b7616dc4ab808113de27941288053132d004e005802f00262792017c96f005e27740009274805f002c32680530096265c3c882b5058e1b8439d800113a60bf487a800d204e27aa015c00113a500960058d930031007608b800a8037011c5bb4015802a020c4f5400b80020094015801b009200bc03d80d1056a002c5a881f5003a00cc038402f8092006c028807700b6170c051401b80360192015c04f0a1e018a00fc53d003e176c720875d0896247200fc44f0189006600080068023145c4418500800300c40088099003e000400c8035005e00ec01c800b00560e94269811b047614f4024403b815a01d201cc0ad12c900be0e885a900cd00ae056802a803f00bc00f8099099e114c8118500806b004400c8031007500be0088001005e00c401a806900fe01bc53e805c806b004400c84cf074a134408d80991076002c00086df003604f40368123014100be00f809901dd007e36f801100020c2400f8e56805725940398074803f004400c80990b5100662689267099e004436f8019013200042b28567003e0304053808505c602fa00fc0110132000400f809c8033004404c802b000220845af809d09661b7c00c80cb02260c2407c402b839a004404c80190dbe4a0c065800106b60c2c04991950a59007e184808480330004799401189a20044308800100321b7c1be84cf0166000430886df06fa006400881170ffa4ab40158303011a1d6431b804d0b4a20b402b87a700620d6c065875b1c92375c00f83ec8057000436f864d0119009e6a780b91925006636f8611022e00041be84cf08320c0c3ac401180221b7c857861100020ff2008c6df0c22045c0008ce90b32151409e86370c9a13448d1856b00560062000c0110266000400883d709a50046268812b0002133c1e18821097d000600087c90002259c00084d1004e045c08d802f006a029400882a90d8e010406e4011806a00fc30c802f018e134401384cf00be0294000811702360aa436380411b9218a4008803d0c4200e40db40418d8e491c916898e807f134401384cf00be18e40c78f19002218841cd85a50dd205ea01ac4d1004e00d431081930c3235dc01791e10b4a00e637485bc806b009c2678d9309a2017c008c61900690006000853d002225aa01ac039006a0e5c3d64011800217a4268811b005e0b24370873b0a7a133c1d284e70ab10006017804109a2009c08b8821002202944b580010c4225bc4ad895d127e005405140018c3200042a480388003009c2678001114a2594268805f0c32007c01c82bd0f5a0f4c061810102c63952008c4d1004e133c01783a51042000408d8011030637fc2a986eb1285000696381eb08320002008c02f09a2009c08b84cf00be010410382a90c32032c28185070f420e648708045007e1ba422d84530b9e1694008854b003e2532020c027099e18643268d771b2601040788162808300bc013864d040e134409584cf0c32147402f811702361ba402991930552010404a8097019e416402a87df0fee1fd4694880e80ab08ec3d84041877e1eb40204027804e133c26881870112015403583bb1ddd01ae02a84d1030e4954283405589a2006c017812b039a02241d2806b0dbe032c374805500f2007c02285a1204602b47484089830e140a035c00b00d6023c17e808880fb0a7438086d106d5019e184806680df01f41a0807e8037006c32440619e3600b200dc1830a0605040e6801b00de072c030850680df0cc419382370e7a14642814061886605040e6801b00c2032400583310a3243847bf81b9009248941ab87610742037c29e90ed019a0a442fb806f0b2e026c720844f21cd03260648140819b0ce4024818306620ca42fb85f90576141c2818433244a03346d192310522165c05040cd86620ca419381b9055d01860308331216e45c4299865281931ea4001406d80da0b22061c3bb077e12ca05fc53b0615029e1e585d2810b0214298927f0a01021672b808519aa029c72c4023882a008a05dc405004502e62048022816f102c01140b58822008a057c4ef004502b625080228157100c01140a78826008a041c573017501ee0248069014e002c018807b0a1e00cc04140a781a2020c018850f00f5028e0aa833f0bca065a039c12700e501b615a82b300d9002e00589e280cf002c03340a1801627a204ec00b0e89026e00584708127002c48a408f80161fba044c00b1019020e0058a7280ff002c52e407d8016291a03dc00b14fd01e600589da80ef002c4f84075801628c2039c00b15a901c60058b4080df002c5c2406d80162a92035c00b106901a60058a9880cb002c4ca40638016271202ec00b13f5016e005895480a3002c4d3404f80162742024c00b13d900b62db83c10139009e017803a8017002c0248099005e00b2005c0270a4602940138523000e014400589e5009e002c028898f11f2009c005832b0dbe22d2028c0270a46001c8578051014607d40278027005a035c3b88f131f1223da028c04f004e186c2db86e907a2014401191df09e61f02027c61b0092013c02d80d10b6e1ba41e88051005a483c2d386170cd1016e8978026809f002c4b34049820a009e02d80d70ede3a840058027009226844f286050e96))) (q (q (ReplayFast.packedGroup 5 0x1240208015000a000c0fa806a800b00ac002805f1382182c287804f137e270c19b816100720aec0c1885906520ce42724005800226ec4e5801f139d000e0008003059e005a001c02b0006001449f8013806200241af85c712d1001600080230a1e001c01580030066017c01480570026013c0658121059a001437086e3015e1994333800902ba16940218061217a171c00d81930bb602e46bc40298002008c0018047006600a414e89410c92004401f4029a2920b3426384cb1ba63ff47184023800200ac001805112f201544a589630ea6262c19882bb00fa1d9c46780091399000e019805f001a00a401280350072000c017802312ed00be0008007005e143c4e589cf0b86007a01cc0010096434a012c00112c6143c01240358002001c017805f0cc60144287804b009d00a60008029000d0096025896080470aec0c1850700b205ea010c72f0d65005e01080348027015c008c0650049003602e802480130024000803b009a012400680ff01520f6416f8f25090e12cc0a390230936071c00889cb00560e7c4e740118092009402282cf0196004c0578e6b1a6a39c473c82dd043237ea006c05b004a00ec8a0804909360fbc026800d002e081c0088dd3016a32c200bc025001a00ec8a0849b009a081c008803b009203fc8118dcd02fe1402008cb1500cd003603c8055004a00ec0248063007201bc07f8489234a161c1f284430ae60034036816700210036006849b015e008c38c871d0e360e7c3a387310d521d942a9855902b6176c2f3853f0a821724266811f023a027c00b86bb0e4e470c21c8dfb02fe381203cc03b0092408c289405b804a00ec031804a807f00fc01580cb127e250c05e894a8077000401d405591ea014201dc05b007500165d080050086019c1b9805480ef0aec198818324bd01d64a8829d008501ce0398075199202ec71b4075815602d46624073998638b405b8e3080bf018c012401b80be118c00d4071937e07ec4a4401b9df214da005c2f70ab6006a002c0050015007600e811480df0074048406d803a1b12035c01d05dd00a6014800a80d300747fa4067803a491a032c2ff0015018e314800a80bf1934005405d8c4e002a02dc60f0015015e00e897280ab00744d04051803a2672027c01d133501362cc800a809316740054047803a0aa2022c01d0605010e00e89a28083167c005403f803a251201ec01d1309002600580090002002c01286290086001a004c001001100ee045800a80330074012834f003100ce0008033000d00e6005801d02bd00d600e8303004900ce3a4800a806300744ae402b80561bd4017c02b00272254005801d0c9a) (ReplayFast.packedGroup 3 0x11c015805f000e021c00d800b00ea00348d880690162250a006c001003200ac0198009009a001400880470006003c00a80cb024202bc2db8087000e07d4016801b001601d42e3805f217a46c414e824f007a3e3437086650bb60654013400b800200346b5800b00e50026019800300320044002800f00120056000802b00be0124020801503f6014c01f401580ce253c36a89de801f000400280030066003c02080370006143c038400f80020014023801900560044065800f024202bc287804f129200740108d6b21a612b403b400f8002014402a89bb001e2c52002c0050066017c58d800980121692002c0190066)) (q (ReplayFast.packedGroup 1 0x17c0158005001e0024026800300a2252c4e691b10c16171c0aa898a8007000400c8011019600cc0018005001e0054057812103ea002401685b7009a) (ReplayFast.packedGroup 0 0x66017c0008003004a24fa001c001002600aa000c0010066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27431 : (runProg 6 (evenMask 217) (s27431,get4 s27431 0) p27431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h56 h64 h78 h80 h84 h90 h107 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s27431 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4290 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,Z5212,Z897,Z897⟩,⟨Z1819,(R Z6162 u52 52),Z1819,Z1819⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7615,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z189,Z4584,Z189,Z189⟩,⟨(R u7 Z1149 7),(R (R Z5381 u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),(R (R Z6694 u52 52) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3378,(R Z7825 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z370 71),Z4828,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1439,Z5545,Z1439,Z1439⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z6891 u28 28),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3619⟩,⟨⟨(R u109 (R u78 Z632 78) 109),(R (R Z5100 u20 20) u84 84),(R u109 (R u78 Z632 78) 109),(R u109 (R u78 Z632 78) 109)⟩,⟨(R u80 Z1646 80),(R Z5748 u117 117),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2645,(R Z7163 u108 108),Z2645,Z2645⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4364,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,Z5270,Z961,Z961⟩,⟨Z1854,Z6406,Z1854,Z1854⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7688 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z270,(R Z4731 u127 127),Z270,Z270⟩,⟨(R Z1203 u20 20),Z5424,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u56 Z2047 56),(R Z6754 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3427⟩,⟨⟨Z456,Z4861,Z456,Z456⟩,⟨Z1487,Z5598,Z1487,Z1487⟩,⟨(R u109 (R u107 Z2440 107) 109),Z6926,(R u109 (R u107 Z2440 107) 109),(R u109 (R u107 Z2440 107) 109)⟩,Z3663⟩,⟨⟨(R u7 Z722 7),(R (R Z5121 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),Z5841,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2713 u120 120),(R Z7261 u108 108),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4431,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1073 u117 117),(R Z5317 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1920 u117 117),Z6506,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7727 u108 108),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4771,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),(R Z5460 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,(R Z6829 u28 28),Z2136,Z2136⟩,Z3505⟩,⟨⟨(R Z518 u43 43),(R (R Z5058 u20 20) u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1560,(R Z5652 u127 127),Z1560,Z1560⟩,⟨(R u57 Z2516 57),Z6986,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3760⟩,⟨⟨(R u80 Z794 80),(R (R Z5143 u20 20) u84 84),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1744,Z5954,Z1744,Z1744⟩,⟨(R u56 Z2826 56),Z7494,(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R (R Z4147 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4515,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1123,(R Z5353 u90 90),Z1123,Z1123⟩,⟨Z1963,Z6602,Z1963,Z1963⟩,⟨Z3327,(R Z7780 u52 52),Z3327,Z3327⟩⟩,⟨⟨Z334,(R (R Z4798 u90 90) u127 127),Z334,Z334⟩,⟨Z1375,(R Z5502 u127 127),Z1375,Z1375⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u108 108),Z6863,(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108)⟩,Z3568⟩,⟨⟨Z574,(R (R (R Z5077 u20 20) u84 84) u90 90),Z574,Z574⟩,⟨(R Z1604 u127 127),(R Z5698 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2596,(R Z7051 u52 52),Z2596,Z2596⟩,Z3829⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,Z6030,Z1763,Z1763⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7557 u108 108),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4306 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z913 u84 84),Z5228,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1825,(R Z6254 u28 28),Z1825,Z1825⟩,⟨(R u57 Z3022 57),(R (R Z7628 u52 52) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z194,Z4652,Z194,Z194⟩,⟨(R u71 Z1165 71),(R Z5401 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2010 71),Z6713,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3385,(R Z7832 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z396 1),(R Z4837 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5566,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6895,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3635⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R (R Z5104 u20 20) u84 84),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u80 Z1652 80),(R Z5770 u117 117),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2652,Z7204,Z2652,Z2652⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4380,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),Z5275,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1863,Z6426,Z1863,Z1863⟩,⟨Z3115,(R (R Z7695 u28 28) u52 52),Z3115,Z3115⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4754 u20 20) u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5433,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2061,(R Z6760 u108 108),Z2061,Z2061⟩,Z3439⟩,⟨⟨Z470,Z4866,Z470,Z470⟩,⟨(R Z1498 u125 125),Z5611,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2459,Z6950,Z2459,Z2459⟩,Z3690⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1723,(R Z5848 u117 117),Z1723,Z1723⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7276 u52 52),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4034 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4450,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,(R (R Z5326 u90 90) u127 127),Z1077,Z1077⟩,⟨Z1928,(R Z6526 u52 52),Z1928,Z1928⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7737 u28 28) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4778,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5469 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2151,(R Z6835 u108 108),Z2151,Z2151⟩,Z3521⟩,⟨⟨(R u107 Z529 107),(R (R Z5062 u20 20) u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1578,Z5661,Z1578,Z1578⟩,⟨(R u121 Z2542 121),(R Z7005 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3778⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R (R Z5150 u20 20) u84 84),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1751,Z5978,Z1751,Z1751⟩,⟨(R u56 Z2833 56),(R Z7512 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩,(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4546,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1127,(R (R Z5362 u90 90) u127 127),Z1127,Z1127⟩,⟨(R Z1972 u110 110),Z6626,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3339,Z7798,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z340 7),Z4803,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1379,Z5509,Z1379,Z1379⟩,⟨Z2254,(R Z6867 u52 52),Z2254,Z2254⟩,Z3579⟩,⟨⟨Z580,(R (R (R Z5083 u20 20) u84 84) u90 90),Z580,Z580⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5707 u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2607,(R Z7116 u52 52),Z2607,Z2607⟩,Z3833⟩,⟨⟨(R u65 Z849 65),(R (R Z5185 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R Z6062 u28 28),Z1788,Z1788⟩,⟨(R u57 Z2946 57),(R Z7588 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4314,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,Z5248,Z917,Z917⟩,⟨Z1833,(R Z6362 u28 28),Z1833,Z1833⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7648 u28 28) u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4670 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5406 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),Z6724,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3412,(R (R Z7844 u52 52) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z421 65),Z4843,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1458,(R Z5576 u127 127),Z1458,Z1458⟩,⟨Z2401,(R Z6899 u52 52),Z2401,Z2401⟩,Z3645⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R (R Z5110 u20 20) u84 84),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u1 Z1666 1),Z5777,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2660,(R Z7238 u28 28),Z2660,Z2660⟩,(R (R Z3903 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4414,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,Z5296,Z1044,Z1044⟩,⟨(R Z1869 u108 108),Z6446,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z3121 u108 108),(R Z7708 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4758 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,Z5444,Z1235,Z1235⟩,⟨Z2074,Z6795,Z2074,Z2074⟩,Z3446⟩,⟨⟨Z481,(R Z4888 u127 127),Z481,Z481⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5616 u127 127),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u80 Z2489 80),Z6964,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3708⟩,⟨⟨(R u71 Z745 71),(R (R Z5132 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1732,(R Z5856 u127 127),Z1732,Z1732⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7287 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4470,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5334 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1937,(R Z6542 u28 28),Z1937,Z1937⟩,⟨(R u126 Z3306 126),(R (R Z7750 u28 28) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4783 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,Z5489,Z1358,Z1358⟩,⟨(R (R (R Z2185 u105 105) u108 108) u110 110),(R Z6843 u28 28),(R (R (R Z2185 u105 105) u108 108) u110 110),(R (R (R Z2185 u105 105) u108 108) u110 110)⟩,Z3534⟩,⟨⟨Z546,(R (R Z5068 u20 20) u84 84),Z546,Z546⟩,⟨Z1584,Z5670,Z1584,Z1584⟩,⟨Z2560,Z7019,Z2560,Z2560⟩,Z3803⟩,⟨⟨(R u80 Z803 80),(R (R Z5155 u20 20) u84 84),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1755,Z5998,Z1755,Z1755⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7517,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R (R (R Z4175 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4566,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5369 u90 90) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,(R Z6646 u52 52),Z1977,Z1977⟩,⟨Z3353,(R Z7804 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4812 u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1389,Z5515,Z1389,Z1389⟩,⟨Z2258,Z6877,Z2258,Z2258⟩,Z3594⟩,⟨⟨(R u80 Z589 80),(R (R Z5088 u20 20) u84 84),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u80 Z1635 80),(R Z5716 u127 127),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2612,(R (R Z7133 u28 28) u108 108),Z2612,Z2612⟩,Z3859⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1793 107),Z6098,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2951 121),(R Z7592 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4344,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z942 u20 20),Z5258,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1847,(R Z6386 u108 108),Z1847,Z1847⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7668,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4714 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R (R Z5417 u90 90) u127 127),Z1182,Z1182⟩,⟨(R u71 Z2023 71),Z6741,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3420⟩,⟨⟨(R Z436 u105 105),Z4849,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5592,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u109 Z2429 109),Z6919,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3653⟩,⟨⟨Z705,(R (R Z5115 u20 20) u84 84),Z705,Z705⟩,⟨(R u65 Z1692 65),(R Z5784 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2694,(R Z7252 u28 28),Z2694,Z2694⟩,Z3990⟩⟩,⟨⟨⟨Z35,Z4421,Z35,Z35⟩,⟨Z1054,(R Z5306 u127 127),Z1054,Z1054⟩,⟨(R Z1895 u45 45),(R Z6478 u108 108),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u126 Z3203 126),Z7715,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4764 u20 20) u84 84) u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 Z1248 57),Z5452,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2080 u120 120),(R Z6814 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3498⟩,⟨⟨Z499,(R Z4899 u117 117),Z499,Z499⟩,⟨Z1553,(R Z5637 u127 127),Z1553,Z1553⟩,⟨Z2507,(R Z6980 u52 52),Z2507,Z2507⟩,Z3752⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1739,(R Z5864 u117 117),Z1739,Z1739⟩,⟨(R u126 Z2816 126),(R Z7366 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4490,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1106,(R Z5342 u90 90),Z1106,Z1106⟩,⟨Z1956,(R Z6566 u28 28),Z1956,Z1956⟩,⟨Z3321,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z330 71),(R Z4788 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1369,(R Z5495 u117 117),Z1369,Z1369⟩,⟨(R u107 Z2234 107),(R Z6852 u108 108),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3550⟩,⟨⟨Z561,(R (R (R Z5073 u20 20) u84 84) u90 90),Z561,Z561⟩,⟨Z1600,Z5691,Z1600,Z1600⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7026,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3824⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1759,(R Z6014 u108 108),Z1759,Z1759⟩,⟨(R u56 Z2888 56),(R (R Z7529 u28 28) u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R (R Z4186 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4574 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1143 7),(R Z5376 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),Z6670,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3372,(R Z7814 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z366 71),Z4820,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1393,Z5535,Z1393,Z1393⟩,⟨Z2262,Z6887,Z2262,Z2262⟩,Z3614⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z5092 u20 20) u84 84),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1641,(R Z5737 u127 127),Z1641,Z1641⟩,⟨Z2640,(R Z7154 u108 108),Z2640,Z2640⟩,Z3863⟩,⟨⟨Z881,(R Z5203 u90 90),Z881,Z881⟩,⟨(R u107 Z1805 107),(R Z6130 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2962 121),(R Z7596 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4266 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4294 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,Z5215,Z909,Z909⟩,⟨Z1820,Z6166,Z1820,Z1820⟩,⟨Z3018,(R Z7616 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R Z190 u84 84),(R Z4586 u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1158 71),(R Z5397 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),(R Z6698 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3380,(R Z7827 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z387,Z4831,Z387,Z387⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5547 u117 117),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z6892,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3620⟩,⟨⟨(R u109 (R u78 Z635 78) 109),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u109 (R u78 Z635 78) 109),(R u109 (R u78 Z635 78) 109)⟩,⟨(R u80 Z1649 80),(R (R Z5749 u117 117) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2646,(R Z7165 u52 52),Z2646,Z2646⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4366 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z964 u84 84),Z5271,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1856,(R Z6410 u28 28),Z1856,Z1856⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7689 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4751 u20 20) u84 84),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1210,Z5425,Z1210,Z1210⟩,⟨Z2052,Z6755,Z2052,Z2052⟩,Z3428⟩,⟨⟨(R Z462 u14 14),Z4862,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1495 u125 125),Z5601,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2454,(R Z6928 u108 108),Z2454,Z2454⟩,Z3665⟩,⟨⟨(R u7 Z723 7),(R (R Z5122 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1706 u105 105),(R Z5842 u127 127),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7273,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z4024⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4432,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1074 u117 117),(R Z5320 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1924,Z6510,Z1924,Z1924⟩,⟨Z3231,(R (R Z7728 u52 52) u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z318 71),Z4772,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),Z5466,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2141 46),Z6831,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3506⟩,⟨⟨(R Z519 u43 43),(R (R Z5059 u20 20) u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1566,Z5653,Z1566,Z1566⟩,⟨(R u57 Z2518 57),(R Z6990 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3762⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1746,Z5958,Z1746,Z1746⟩,⟨(R u56 Z2827 56),Z7503,(R u56 Z2827 56),(R u56 Z2827 56)⟩,(R (R Z4161 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,Z4531,Z88,Z88⟩,⟨Z1124,(R Z5356 u90 90),Z1124,Z1124⟩,⟨Z1966,Z6610,Z1966,Z1966⟩,⟨Z3333,(R Z7785 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z335 7),Z4800,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1376,(R Z5504 u117 117),Z1376,Z1376⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u108 108),Z6864,(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108)⟩,Z3569⟩,⟨⟨Z575,(R (R (R Z5078 u20 20) u84 84) u90 90),Z575,Z575⟩,⟨(R Z1605 u127 127),(R Z5701 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2598,(R Z7066 u52 52),Z2598,Z2598⟩,Z3830⟩,⟨⟨(R u65 Z843 65),(R (R Z5181 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,Z6046,Z1764,Z1764⟩,⟨(R u57 Z2939 57),(R (R Z7562 u52 52) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4307 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5231 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1827,Z6350,Z1827,Z1827⟩,⟨(R u57 Z3029 57),Z7634,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4666,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5402 u90 90) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2012 71),Z6717,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3386,(R Z7835 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z398 1),Z4838,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1445 u84 84),(R Z5568 u117 117),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6896,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3641⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R (R Z5105 u20 20) u84 84),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1654,Z5772,Z1654,Z1654⟩,⟨Z2655,Z7208,Z2655,Z2655⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4383,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,(R Z5276 u127 127),Z969,Z969⟩,⟨(R Z1866 u108 108),Z6430,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z3118 u108 108),(R Z7696 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4755 u20 20) u84 84),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5436,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2067,Z6772,Z2067,Z2067⟩,Z3441⟩,⟨⟨(R u78 Z473 78),(R Z4867 u127 127),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1499 u125 125),Z5612,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u46 Z2465 46),Z6954,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3691⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5127 u20 20) u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1724,(R (R Z5849 u117 117) u127 127),Z1724,Z1724⟩,⟨Z2732,(R Z7281 u52 52),Z2732,Z2732⟩,(R Z4036 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4462,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R Z5327 u90 90),Z1079,Z1079⟩,⟨(R u46 Z1929 46),Z6530,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7739 u28 28) u52 52),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4779,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5471,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2154 46),(R Z6837 u52 52),(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3524⟩,⟨⟨(R u107 Z535 107),(R (R Z5063 u20 20) u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1580,(R Z5662 u127 127),Z1580,Z1580⟩,⟨(R u121 Z2547 121),Z7016,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3780⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R (R Z5151 u20 20) u84 84),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1752,Z5986,Z1752,Z1752⟩,⟨Z2836,Z7513,Z2836,Z2836⟩,(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4547,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1128,(R Z5363 u90 90),Z1128,Z1128⟩,⟨(R Z1974 u110 110),Z6634,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3341,(R Z7799 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z341 7),Z4806,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1384,Z5510,Z1384,Z1384⟩,⟨Z2255,(R Z6870 u108 108),Z2255,Z2255⟩,Z3589⟩,⟨⟨(R u80 Z583 80),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5711,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2608,(R Z7124 u108 108),Z2608,Z2608⟩,Z3835⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1789 u43 43),Z6074,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2947 57),(R Z7589 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4322,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z938 u20 20),Z5251,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1836,Z6370,Z1836,Z1836⟩,⟨(R u121 Z3048 121),(R (R Z7650 u28 28) u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4688,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5407 u90 90) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),(R Z6727 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3413,(R Z7845 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z424 65),(R Z4845 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R Z5586 u127 127),Z1461,Z1461⟩,⟨(R (R Z2423 u43 43) u45 45),Z6900,(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,Z3647⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R u1 Z1668 1),(R Z5778 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2661,(R Z7244 u108 108),Z2661,Z2661⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4415,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R Z5297 u127 127),Z1046,Z1046⟩,⟨Z1871,Z6450,Z1871,Z1871⟩,⟨(R Z3123 u108 108),Z7711,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4761 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1239 57),Z5447,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2077 u120 120),(R Z6808 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3447⟩,⟨⟨(R u78 Z484 78),(R Z4890 u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u126 Z1541 126),Z5632,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u80 Z2490 80),Z6965,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3729⟩,⟨⟨(R u71 Z746 71),(R (R Z5133 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1734,(R Z5858 u117 117),Z1734,Z1734⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7288 u52 52) u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4471,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5335 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1951,(R Z6550 u28 28),Z1951,Z1951⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7752 u28 28) u52 52),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4784 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1363 u28 28),(R Z5490 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2187 u105 105) u110 110),(R (R Z6844 u28 28) u108 108),(R (R Z2187 u105 105) u110 110),(R (R Z2187 u105 105) u110 110)⟩,Z3545⟩,⟨⟨Z548,(R (R (R Z5069 u20 20) u84 84) u117 117),Z548,Z548⟩,⟨Z1585,(R Z5671 u127 127),Z1585,Z1585⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7020 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3805⟩,⟨⟨(R u80 Z804 80),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1756,Z6002,Z1756,Z1756⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7518 u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4567,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5371 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),Z6650,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3355,(R Z7808 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z363 71),Z4813,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1390,Z5519,Z1390,Z1390⟩,⟨Z2259,(R (R Z6879 u52 52) u108 108),Z2259,Z2259⟩,Z3596⟩,⟨⟨(R Z596 u108 108),(R (R Z5089 u20 20) u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1637,Z5732,Z1637,Z1637⟩,⟨Z2613,(R Z7141 u108 108),Z2613,Z2613⟩,Z3860⟩,⟨⟨Z859,(R Z5194 u90 90),Z859,Z859⟩,⟨Z1794,Z6114,Z1794,Z1794⟩,⟨(R u121 Z2953 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4346,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,Z5261,Z943,Z943⟩,⟨Z1848,(R Z6394 u52 52),Z1848,Z1848⟩,⟨Z3071,(R Z7671 u52 52),Z3071,Z3071⟩⟩,⟨⟨Z247,(R Z4715 u117 117),Z247,Z247⟩,⟨(R u56 Z1191 56),Z5419,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2030,Z6743,Z2030,Z2030⟩,Z3422⟩,⟨⟨Z440,Z4852,Z440,Z440⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5594 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2432 107),Z6920,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3658⟩,⟨⟨(R u7 Z716 7),(R (R Z5116 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R (R Z5785 u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2695,(R (R Z7253 u28 28) u108 108),Z2695,Z2695⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4423,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1060,(R (R Z5309 u117 117) u127 127),Z1060,Z1060⟩,⟨(R Z1897 u45 45),(R Z6486 u52 52),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 Z3204 126),(R Z7716 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4766 u20 20) u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 Z1274 121),(R Z5453 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2081 u120 120),Z6818,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3500⟩,⟨⟨Z514,(R (R Z4900 u117 117) u127 127),Z514,Z514⟩,⟨Z1554,Z5638,Z1554,Z1554⟩,⟨(R u57 Z2509 57),(R Z6982 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3754⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R (R Z5138 u20 20) u84 84),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨Z1740,(R (R Z5865 u117 117) u127 127),Z1740,Z1740⟩,⟨(R u126 Z2818 126),(R Z7381 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4494,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R Z5346 u90 90),Z1108,Z1108⟩,⟨Z1957,Z6574,Z1957,Z1957⟩,⟨Z3322,(R (R Z7765 u28 28) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z331 71),(R Z4789 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1370,Z5497,Z1370,Z1370⟩,⟨(R u107 Z2235 107),Z6856,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3563⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R (R Z5074 u20 20) u84 84) u90 90),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R Z1601 u127 127),(R Z5692 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2589,(R (R Z7032 u52 52) u108 108),Z2589,Z2589⟩,Z3826⟩,⟨⟨(R u1 Z817 1),(R (R Z5176 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,Z6018,Z1760,Z1760⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7539,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4575 u117 117),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1145 7),(R Z5377 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),(R Z6674 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3373,(R Z7821 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z367 71),(R Z4822 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1426,(R Z5538 u117 117),Z1426,Z1426⟩,⟨(R Z2264 u43 43),Z6888,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3615⟩,⟨⟨(R Z625 u45 45),(R (R Z5095 u20 20) u84 84),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u80 Z1642 80),(R Z5739 u117 117),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2642,Z7155,Z2642,Z2642⟩,Z3864⟩,⟨⟨Z882,(R Z5206 u90 90),Z882,Z882⟩,⟨(R u107 Z1808 107),Z6142,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u125 125),(R Z7608 u108 108),(R (R u121 (R Z2964 u105 105) 121) u125 125),(R (R u121 (R Z2964 u105 105) 121) u125 125)⟩,(R Z4274 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4298 u90 90) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5218 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1822,Z6214,Z1822,Z1822⟩,⟨(R u57 Z3019 57),(R Z7619 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4587 u127 127),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1161 71),(R Z5398 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),(R Z6702 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3382,(R (R Z7828 u52 52) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z389 1),Z4832,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5549,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6893,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3632⟩,⟨⟨(R u109 Z644 109),(R (R Z5102 u20 20) u84 84),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1650,(R Z5752 u127 127),Z1650,Z1650⟩,⟨Z2647,(R Z7167 u108 108),Z2647,Z2647⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4371,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),Z5272,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1857,Z6418,Z1857,Z1857⟩,⟨Z3102,(R Z7690 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1222,Z5429,Z1222,Z1222⟩,⟨Z2057,Z6757,Z2057,Z2057⟩,Z3430⟩,⟨⟨(R Z466 u14 14),Z4863,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1496 u125 125),(R Z5604 u117 117),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u46 Z2455 46),(R Z6930 u52 52),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3668⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R Z5843 u117 117),Z1712,Z1712⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7274 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z4026⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4444,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1075 u117 117),(R Z5321 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1925,Z6514,Z1925,Z1925⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7729 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4774,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1282 u90 90),Z5467,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u46 Z2147 46),Z6832,(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3517⟩,⟨⟨Z522,(R (R Z5060 u20 20) u84 84),Z522,Z522⟩,⟨Z1571,Z5656,Z1571,Z1571⟩,⟨(R u121 Z2535 121),(R (R Z6999 u28 28) u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3763⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R (R Z5146 u20 20) u84 84),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1749,Z5966,Z1749,Z1749⟩,⟨(R u56 Z2828 56),Z7507,(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R (R Z4162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4534,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1125,(R Z5357 u90 90),Z1125,Z1125⟩,⟨Z1969,(R Z6614 u108 108),Z1969,Z1969⟩,⟨Z3335,(R Z7787 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z337 7),Z4801,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1377,(R (R Z5505 u117 117) u127 127),Z1377,Z1377⟩,⟨(R u107 (R Z2241 u105 105) 107),(R Z6865 u108 108),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z3570⟩,⟨⟨(R u80 Z577 80),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1606,(R Z5703 u117 117),Z1606,Z1606⟩,⟨Z2602,Z7084,Z2602,Z2602⟩,Z3831⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z6054,Z1765,Z1765⟩,⟨(R u57 Z2941 57),(R Z7568 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4308 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z915 u90 90),Z5237,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1829,Z6354,Z1829,Z1829⟩,⟨(R u57 Z3031 57),(R Z7641 u52 52),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4667,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5403 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2013 71),Z6719,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3388,(R (R Z7838 u52 52) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z404 1),Z4839,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5570,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6897 u108 108),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3642⟩,⟨⟨(R u78 Z683 78),(R (R Z5108 u20 20) u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1659,(R Z5773 u127 127),Z1659,Z1659⟩,⟨Z2657,(R Z7217 u28 28),Z2657,Z2657⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4384,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5292,Z1023,Z1023⟩,⟨Z1867,(R Z6434 u108 108),Z1867,Z1867⟩,⟨Z3119,Z7705,Z3119,Z3119⟩⟩,⟨⟨Z296,(R (R Z4756 u20 20) u84 84),Z296,Z296⟩,⟨(R (R Z1233 u84 84) u120 120),Z5437,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2069,(R Z6775 u108 108),Z2069,Z2069⟩,Z3443⟩,⟨⟨(R u78 Z477 78),Z4883,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u126 Z1530 126),(R Z5613 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6957 u52 52),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3696⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5128 u20 20) u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1726,(R Z5852 u127 127),Z1726,Z1726⟩,⟨Z2735,(R Z7283 u108 108),Z2735,Z2735⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4464,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R Z5330 u90 90),Z1082,Z1082⟩,⟨Z1931,(R Z6534 u28 28),Z1931,Z1931⟩,⟨(R u126 Z3302 126),(R Z7740 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4780 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5472 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2160 u58 58),(R Z6839 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3528⟩,⟨⟨(R u107 Z538 107),(R (R Z5066 u20 20) u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1581,Z5665,Z1581,Z1581⟩,⟨(R u121 Z2548 121),Z7017,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3783⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R (R Z5152 u20 20) u84 84),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1753,(R Z5990 u28 28),Z1753,Z1753⟩,⟨Z2851,Z7514,Z2851,Z2851⟩,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4549 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,(R Z5366 u90 90),Z1129,Z1129⟩,⟨(R Z1975 u110 110),(R Z6638 u108 108),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3351,Z7800,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z344 7),Z4807,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1386,Z5511,Z1386,Z1386⟩,⟨Z2256,(R Z6874 u108 108),Z2256,Z2256⟩,Z3591⟩,⟨⟨(R u80 Z584 80),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5713 u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2610,(R Z7126 u52 52),Z2610,Z2610⟩,Z3854⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1790 u43 43),Z6082,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7590 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4330,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z940 u20 20),Z5256,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1839 u52 52),Z6374,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7660,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4702,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5408 u90 90) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2021 71),(R Z6738 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3415,(R Z7848 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z427 65),Z4847,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5588,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2427 u43 43) u45 45),Z6910,(R (R Z2427 u43 43) u45 45),(R (R Z2427 u43 43) u45 45)⟩,Z3649⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R (R Z5113 u20 20) u84 84),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R u1 Z1672 1),(R Z5779 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2663,(R Z7246 u52 52),Z2663,Z2663⟩,(R (R Z3978 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4416,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1049,(R Z5302 u127 127),Z1049,Z1049⟩,⟨(R Z1893 u45 45),Z6462,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u126 Z3200 126),Z7713,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4762 u20 20) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1242 57),Z5448,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,Z6811,Z2078,Z2078⟩,Z3449⟩,⟨⟨(R Z490 u90 90),(R Z4893 u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5634 u117 117),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u80 Z2500 80),Z6973,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3732⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1735,(R (R Z5859 u117 117) u127 127),Z1735,Z1735⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7322 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4130 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4475,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,(R (R Z5339 u90 90) u127 127),Z1103,Z1103⟩,⟨Z1953,(R (R Z6554 u28 28) u108 108),Z1953,Z1953⟩,⟨Z3318,(R (R Z7759 u28 28) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z328 71),(R Z4786 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1364 u28 28),Z5492,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2232 107),(R (R Z6846 u28 28) u52 52),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3546⟩,⟨⟨Z550,(R (R Z5071 u20 20) u84 84),Z550,Z550⟩,⟨Z1590,Z5687,Z1590,Z1590⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7022,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3806⟩,⟨⟨(R u80 Z809 80),(R (R Z5172 u20 20) u84 84),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1757,Z6006,Z1757,Z1757⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7520 u52 52),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z4182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4568,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1139 7),(R (R Z5372 u90 90) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),Z6654,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3357,(R Z7812 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z364 71),Z4816,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1391,(R Z5531 u127 127),Z1391,Z1391⟩,⟨Z2260,Z6884,Z2260,Z2260⟩,Z3611⟩,⟨⟨Z599,(R (R Z5090 u20 20) u84 84),Z599,Z599⟩,⟨(R u80 Z1638 80),(R Z5734 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2632,(R Z7143 u52 52),Z2632,Z2632⟩,Z3861⟩,⟨⟨Z864,(R Z5198 u90 90),Z864,Z864⟩,⟨(R u107 Z1796 107),Z6118,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 Z2955 121),(R Z7594 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4362,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z956,Z5266,Z956,Z956⟩,⟨Z1850,Z6398,Z1850,Z1850⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7676 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4716 u117 117),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u56 Z1197 56),Z5420,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 Z2042 56),(R Z6744 u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3424⟩,⟨⟨Z444,Z4853,Z444,Z444⟩,⟨Z1475,Z5596,Z1475,Z1475⟩,⟨(R u107 Z2434 107),Z6924,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3660⟩,⟨⟨(R u7 Z719 7),(R (R Z5117 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R Z5788 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2700,(R (R Z7255 u28 28) u52 52),Z2700,Z2700⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4427,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1070,(R Z5315 u90 90),Z1070,Z1070⟩,⟨(R u109 Z1899 109),(R Z6494 u28 28),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u126 Z3206 126),(R Z7721 u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4767 u20 20) u84 84) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),Z5454,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2082 u120 120),Z6824,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3501⟩,⟨⟨(R Z515 u43 43),(R Z4903 u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1556,(R Z5639 u117 117),Z1556,Z1556⟩,⟨(R u57 Z2512 57),Z6983,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3756⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R (R Z5141 u20 20) u84 84),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨Z1741,(R Z5868 u127 127),Z1741,Z1741⟩,⟨(R (R Z2821 u117 117) u120 120),Z7490,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R Z4144 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4506,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1113,(R Z5350 u90 90),Z1113,Z1113⟩,⟨Z1960,Z6582,Z1960,Z1960⟩,⟨Z3323,(R (R Z7768 u28 28) u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z332 71),(R Z4792 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1372,(R Z5498 u127 127),Z1372,Z1372⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),Z6858,(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,Z3564⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R Z5075 u20 20) u84 84) u90 90),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R Z1602 u127 127),(R Z5694 u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2590,(R Z7043 u28 28),Z2590,Z2590⟩,Z3827⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1761,(R Z6022 u52 52),Z1761,Z1761⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7547,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4576 u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1146 7),(R (R Z5378 u90 90) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),(R Z6682 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3375,(R Z7823 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4826,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1427,(R Z5541 u127 127),Z1427,Z1427⟩,⟨(R Z2266 u43 43),Z6889,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3616⟩,⟨⟨(R u109 (R u78 Z629 78) 109),(R (R Z5096 u20 20) u84 84),(R u109 (R u78 Z629 78) 109),(R u109 (R u78 Z629 78) 109)⟩,⟨Z1643,(R Z5743 u117 117),Z1643,Z1643⟩,⟨Z2643,(R Z7156 u52 52),Z2643,Z2643⟩,Z3866⟩,⟨⟨(R Z885 u20 20),(R (R Z5207 u90 90) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1814,Z6150,Z1814,Z1814⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7613,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4286 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4300 u90 90) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5225,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1823,(R Z6226 u52 52),Z1823,Z1823⟩,⟨(R u57 Z3020 57),(R Z7623 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z192 u84 84),Z4650,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1163 71),(R (R Z5399 u90 90) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2007 71),(R Z6710 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3384,(R Z7830 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z392 1),(R Z4834 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1443 u90 90),(R Z5550 u127 127),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z6894,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3633⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R (R Z5103 u20 20) u84 84),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u80 Z1651 80),Z5768,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2649,(R (R Z7168 u52 52) u108 108),Z2649,Z2649⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4377,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z5273 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1860,Z6422,Z1860,Z1860⟩,⟨Z3106,(R Z7692 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4753 u20 20) u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1229 u84 84),Z5431,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2058,Z6759,Z2058,Z2058⟩,Z3437⟩,⟨⟨(R u78 Z467 78),(R Z4864 u117 117),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1497 u125 125),Z5610,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u46 Z2456 46),Z6931,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3670⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5125 u20 20) u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1720,(R Z5846 u127 127),Z1720,Z1720⟩,⟨(R (R Z2717 u84 84) u120 120),Z7275,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4448,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R Z5325 u90 90),Z1076,Z1076⟩,⟨(R u46 Z1926 46),(R Z6518 u108 108),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7734 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4777,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5468,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2149 46),Z6834,(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3519⟩,⟨⟨(R u107 Z523 107),(R (R Z5061 u20 20) u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1572,(R Z5659 u117 117),Z1572,Z1572⟩,⟨(R u121 Z2541 121),(R Z7000 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3776⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1750,Z5974,Z1750,Z1750⟩,⟨(R u56 Z2830 56),(R Z7510 u52 52),(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R (R Z4164 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4539 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1126,(R Z5361 u90 90),Z1126,Z1126⟩,⟨(R Z1971 u110 110),(R Z6622 u52 52),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3337,(R Z7789 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z338 7),Z4802,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1378,(R Z5508 u127 127),Z1378,Z1378⟩,⟨Z2253,Z6866,Z2253,Z2253⟩,Z3572⟩,⟨⟨(R u80 Z578 80),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5704 u117 117) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2605,(R Z7097 u28 28),Z2605,Z2605⟩,Z3832⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1787 u43 43),Z6058,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2945 57),(R Z7578 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4312 u90 90) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5240,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1831,Z6358,Z1831,Z1831⟩,⟨(R u121 Z3046 121),(R Z7643 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4668,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5404 u90 90) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),Z6720,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3390,(R Z7843 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z415 65),Z4842,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,(R Z5571 u127 127),Z1447,Z1447⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6898,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3644⟩,⟨⟨(R u78 Z684 78),(R (R Z5109 u20 20) u84 84),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u1 Z1663 1),(R Z5775 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,(R Z7236 u52 52),Z2658,Z2658⟩,Z3895⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4396,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,(R Z5294 u117 117),Z1032,Z1032⟩,⟨(R Z1868 u108 108),(R Z6442 u52 52),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z3120 u108 108),Z7707,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4757 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5441,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2071,Z6794,Z2071,Z2071⟩,Z3445⟩,⟨⟨(R u78 Z479 78),Z4887,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u126 Z1535 126),Z5615,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2488,(R Z6961 u28 28),Z2488,Z2488⟩,Z3703⟩,⟨⟨(R u71 Z742 71),(R (R Z5131 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,(R Z5853 u117 117),Z1729,Z1729⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7285 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4466 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,(R Z5333 u90 90),Z1088,Z1088⟩,⟨(R u46 Z1935 46),(R Z6538 u28 28),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u126 Z3303 126),(R Z7749 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4782,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,Z5488,Z1341,Z1341⟩,⟨(R (R (R Z2183 u105 105) u108 108) u110 110),(R Z6841 u28 28),(R (R (R Z2183 u105 105) u108 108) u110 110),(R (R (R Z2183 u105 105) u108 108) u110 110)⟩,Z3531⟩,⟨⟨Z540,(R (R Z5067 u20 20) u84 84),Z540,Z540⟩,⟨Z1582,(R Z5668 u117 117),Z1582,Z1582⟩,⟨(R Z2556 u117 117),(R Z7018 u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3789⟩,⟨⟨(R u80 Z801 80),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1754,Z5994,Z1754,Z1754⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7515,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z4172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4562,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5367 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1976 u110 110),Z6642,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3352,(R Z7801 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z361 71),(R Z4809 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1388,Z5514,Z1388,Z1388⟩,⟨Z2257,(R Z6876 u52 52),Z2257,Z2257⟩,Z3593⟩,⟨⟨Z586,(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),Z586,Z586⟩,⟨Z1634,Z5715,Z1634,Z1634⟩,⟨Z2611,(R Z7130 u28 28),Z2611,Z2611⟩,Z3858⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1791 u43 43),(R Z6094 u52 52),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2949 121),(R Z7591 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4332,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),(R Z5257 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1845,Z6382,Z1845,Z1845⟩,⟨(R u121 Z3059 121),Z7662,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4708 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1177,(R (R Z5411 u90 90) u127 127),Z1177,Z1177⟩,⟨(R u71 Z2022 71),Z6739,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3417,(R (R Z7851 u52 52) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z430 65),(R Z4848 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5591,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u109 (R u107 Z2428 107) 109),(R Z6915 u52 52),(R u109 (R u107 Z2428 107) 109),(R u109 (R u107 Z2428 107) 109)⟩,Z3651⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R (R Z5114 u20 20) u84 84) u127 127),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u65 Z1689 65),(R Z5782 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,(R Z7248 u28 28),Z2665,Z2665⟩,(R (R Z3980 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4418 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1051,(R Z5303 u117 117),Z1051,Z1051⟩,⟨Z1894,Z6466,Z1894,Z1894⟩,⟨(R u126 Z3201 126),(R Z7714 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4763 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1245 57),(R Z5450 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2079 u120 120),Z6813,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3489⟩,⟨⟨Z493,(R Z4897 u127 127),Z493,Z493⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5636,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6976,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3750⟩,⟨⟨(R u71 Z749 71),(R (R Z5136 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1736,(R Z5862 u127 127),Z1736,Z1736⟩,⟨(R u126 Z2815 126),(R (R Z7358 u28 28) u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4138 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4488,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R Z5340 u90 90),Z1105,Z1105⟩,⟨Z1954,(R (R Z6562 u28 28) u52 52),Z1954,Z1954⟩,⟨Z3319,(R (R Z7761 u28 28) u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z329 71),(R Z4787 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1365 u28 28),(R Z5493 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2233 107),(R Z6847 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3547⟩,⟨⟨Z555,(R (R (R Z5072 u20 20) u84 84) u127 127),Z555,Z555⟩,⟨Z1591,(R Z5689 u117 117),Z1591,Z1591⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7025 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3823⟩,⟨⟨Z811,(R (R Z5173 u20 20) u84 84),Z811,Z811⟩,⟨Z1758,Z6010,Z1758,Z1758⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7522 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨Z163,Z4570,Z163,Z163⟩,⟨(R u7 Z1141 7),(R Z5375 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),(R Z6666 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3359,(R (R Z7813 u52 52) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4819,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1392,Z5532,Z1392,Z1392⟩,⟨Z2261,Z6885,Z2261,Z2261⟩,Z3613⟩,⟨⟨(R Z620 u14 14),(R (R Z5091 u20 20) u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u80 Z1640 80),Z5736,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2635 u52 52),Z7153,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3862⟩,⟨⟨Z873,(R Z5201 u90 90),Z873,Z873⟩,⟨(R u107 Z1799 107),Z6126,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2957 121),(R (R Z7595 u28 28) u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4264 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4363,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R Z5267 u127 127),Z958,Z958⟩,⟨Z1851,Z6402,Z1851,Z1851⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7683 u52 52) u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4730 u127 127),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u56 Z1202 56),Z5421,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u56 Z2044 56),Z6745,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3425⟩,⟨⟨Z455,Z4857,Z455,Z455⟩,⟨Z1485,(R Z5597 u127 127),Z1485,Z1485⟩,⟨(R u109 (R u107 Z2438 107) 109),Z6925,(R u109 (R u107 Z2438 107) 109),(R u109 (R u107 Z2438 107) 109)⟩,Z3661⟩,⟨⟨(R u7 Z720 7),(R (R Z5120 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R Z5839 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2706,(R Z7256 u28 28),Z2706,Z2706⟩,Z4004⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4430,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1072 u117 117),(R Z5316 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u109 Z1902 109),Z6502,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u126 Z3208 126),(R Z7723 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4768 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),Z5457,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2105 u43 43) u45 45),(R Z6825 u108 108),(R (R Z2105 u43 43) u45 45),(R (R Z2105 u43 43) u45 45)⟩,Z3503⟩,⟨⟨(R Z517 u43 43),(R (R (R Z5057 u20 20) u84 84) u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1557,(R Z5642 u127 127),Z1557,Z1557⟩,⟨(R u57 Z2515 57),Z6985,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3757⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R (R Z5142 u20 20) u84 84),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1743,(R (R Z5871 u117 117) u127 127),Z1743,Z1743⟩,⟨Z2825,(R Z7491 u28 28),Z2825,Z2825⟩,(R (R Z4145 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4510 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1118,(R Z5352 u90 90),Z1118,Z1118⟩,⟨Z1962,(R Z6594 u52 52),Z1962,Z1962⟩,⟨Z3326,(R Z7772 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z333 71),(R Z4793 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1373,(R Z5499 u117 117),Z1373,Z1373⟩,⟨(R (R u107 (R Z2237 u105 105) 107) u108 108),(R Z6859 u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108)⟩,Z3566⟩,⟨⟨(R u80 Z573 80),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R Z1603 u127 127),(R Z5697 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2592,Z7044,Z2592,Z2592⟩,Z3828⟩,⟨⟨(R u1 Z823 1),(R (R Z5178 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1762,Z6026,Z1762,Z1762⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7548 u108 108),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4582,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1148 7),(R Z5380 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),Z6686,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3376,Z7824,Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4827,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1430,Z5544,Z1430,Z1430⟩,⟨(R u109 Z2336 109),Z6890,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3617⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u80 Z1644 80),(R Z5746 u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2644,Z7158,Z2644,Z2644⟩,Z3868⟩,⟨⟨(R Z887 u20 20),Z5211,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1818,(R Z6154 u108 108),Z1818,Z1818⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7614 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4288 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27431 ok27431)
