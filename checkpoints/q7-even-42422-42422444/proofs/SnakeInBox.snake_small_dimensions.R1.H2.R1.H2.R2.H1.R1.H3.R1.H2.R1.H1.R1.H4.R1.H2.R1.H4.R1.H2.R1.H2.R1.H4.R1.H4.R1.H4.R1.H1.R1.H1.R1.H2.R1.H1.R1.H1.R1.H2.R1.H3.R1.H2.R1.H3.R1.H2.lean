import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s25135 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033171979) (lf 57349) (lf 57349)) (node (lf 6862972516324592599178) (lf 14227898452) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192781) (lf 792716001010778134) (lf 62128917192781) (lf 62128917192781)) (lf 2023635)) (node (node (lf 221195) (lf 963856088204754972) (lf 221195) (lf 221195)) (node (lf 12819308695) (lf 666607517010395144) (lf 12819308695) (lf 12819308695)) (node (lf 9076798001593970114710) (lf 999895880608120864) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260687)) (node (node (lf 14161191059) (lf 954857685043019820) (lf 14161191059) (lf 14161191059)) (node (lf 1597507) (lf 5682263784414951669772) (lf 1597507) (lf 1597507)) (node (lf 53332690034719) (lf 7453340386469849055280) (lf 53332690034719) (lf 53332690034719)) (lf 3375437)) (node (node (lf 120956816359564) (lf 9150593972437638709312) (lf 120956816359564) (lf 120956816359564)) (node (lf 12101460469257547055112) (lf 8781559983183671934988) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16108011720) (lf 123154362793995))) (node (node (node (lf 1335429) (lf 16643981323) (lf 1335429) (lf 1335429)) (node (lf 3288719399) (lf 136353804124246) (lf 3288719399) (lf 3288719399)) (node (lf 14430134419) (lf 891813891356016662) (lf 14430134419) (lf 14430134419)) (lf 1693419988264583256)) (node (node (lf 95118293049477) (lf 963864884028997672) (lf 95118293049477) (lf 95118293049477)) (node (lf 16711688377) (lf 7453178234893030866952) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769417) (lf 909835981346619424) (lf 66526963769417) (lf 66526963769417)) (lf 3178785)) (node (node (lf 1237015) (lf 1116987273641754668) (lf 1237015) (lf 1237015)) (node (lf 55530505183301) (lf 6272568601973985820684) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332689952801) (lf 909834889216999492) (lf 53332689952801) (lf 53332689952801)) (lf 3440987)) (node (node (lf 14966579351) (lf 117661166649416) (lf 14966579351) (lf 14966579351)) (node (lf 12175256455500754599946) (lf 7305604288900155785236) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7584194661) (lf 112155286634503))) (node (node (node (lf 4630618117) (lf 8855211860285916020764) (lf 4630618117) (lf 4630618117)) (node (lf 12819226791) (lf 131956831289446) (lf 12819226791) (lf 12819226791)) (node (lf 990910679573217476) (lf 972859988790345750) (lf 990910679573217476) (lf 990910679573217476)) (lf 892989)) (node (node (lf 1695889) (lf 737320) (lf 1695889) (lf 1695889)) (node (lf 4094124077) (lf 8191102041038283653128) (lf 4094124077) (lf 4094124077)) (node (lf 1117012018962530504) (lf 855785095410728998) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3457325)) (node (node (lf 1261056276323024916) (lf 9150539925943575281722) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 954873085387358340) (lf 792710503452639244) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15504007363) (lf 7969876249829001691198) (lf 15504007363) (lf 15504007363)) (lf 3506533)) (node (node (lf 1859747) (lf 117661435084876) (lf 1859747) (lf 1859747)) (node (lf 100344827939109294114897932) (lf 747678907372978196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1648379043718479918) (lf 900825483422728203))) (node (node (node (lf 581639) (lf 8486367050803601473564) (lf 581639) (lf 581639)) (node (lf 106114751783085) (lf 5460866824533992112136) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804653084887) (lf 8191147086930162090010) (lf 135804653084887) (lf 135804653084887)) (lf 3227907)) (node (node (lf 2214731785) (lf 8265006130714777223212) (lf 2214731785) (lf 2214731785)) (node (lf 1581121) (lf 7453367386077380771848) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 828759099868315690) (lf 6510321749) (lf 6510321749)) (lf 3547567)) (node (node (lf 1286173) (lf 7896161332227578953792) (lf 1286173) (lf 1286173)) (node (lf 7896134315035445444742) (lf 7010555458514021908492) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911047) (lf 7969903275824812474438) (lf 16040911047) (lf 16040911047)) (lf 3424633)) (node (node (lf 162730942472230) (lf 136353133035596) (lf 162730942472230) (lf 162730942472230)) (node (lf 7449747535) (lf 7305793440084505690132) (lf 7449747535) (lf 7449747535)) (lf 17248952559) (lf 14228185172)))) (node (node (node (node (lf 548869) (lf 1106020) (lf 548869) (lf 548869)) (node (lf 11068532865974057410602) (lf 131955623329876) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 101553901283135817486237712) (lf 891795194289324054) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 958565)) (node (node (lf 1269899) (lf 1116978477548650524) (lf 1269899) (lf 1269899)) (node (lf 16577405079) (lf 5682272789415183171592) (lf 16577405079) (lf 16577405079)) (node (lf 66526426882133) (lf 111063023042592) (lf 66526426882133) (lf 66526426882133)) (lf 3277079)) (node (node (lf 945840594210685075) (lf 9150539918246993887276) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 5570617411) (lf 6493920523659648335884) (lf 5570617411) (lf 5570617411)) (node (lf 12913148743045081579550) (lf 8191237171017337569328) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3211601)) (node (node (lf 4228128799) (lf 12885721152) (lf 4228128799) (lf 4228128799)) (node (lf 14564270279) (lf 675621310113693716) (lf 14564270279) (lf 14564270279)) (lf 16040960227) (lf 918820095219302428))) (node (node (node (lf 1597575) (lf 954848888546983964) (lf 1597575) (lf 1597575)) (node (lf 4228243499) (lf 1117019159478976602) (lf 4228243499) (lf 4228243499)) (node (lf 51133264076869) (lf 1071957876451164182) (lf 51133264076869) (lf 51133264076869)) (lf 16712130777)) (node (node (lf 6346382602072256233604) (lf 105559827677224) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638576115739) (lf 792708304429383688) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709622509781) (lf 972888576092618784) (lf 123709622509781) (lf 123709622509781)) (lf 3227943)) (node (node (lf 14429708439) (lf 131952938975276) (lf 14429708439) (lf 14429708439)) (node (lf 97926681079912863791333380) (lf 675616915288408076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944727638820388896) (lf 108863999836230) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3277151)) (node (node (lf 6509830173) (lf 1035937872303915080) (lf 6509830173) (lf 6509830173)) (node (lf 1679437) (lf 101165002129428) (lf 1679437) (lf 1679437)) (lf 7315693613) (lf 837764092583575563))) (node (node (node (lf 1122437) (lf 7527109337371195686940) (lf 1122437) (lf 1122437)) (node (lf 35737416622121) (lf 666607519896076296) (lf 35737416622121) (lf 35737416622121)) (node (lf 990910679573102740) (lf 882790193923620890) (lf 990910679573102740) (lf 990910679573102740)) (lf 2105565)) (node (node (lf 1302663) (lf 15435874344) (lf 1302663) (lf 1302663)) (node (lf 4094009373) (lf 855785093397463048) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905947) (lf 101166210482214) (lf 52232909905947) (lf 52232909905947)) (lf 3309873)) (node (node (lf 50031738724379) (lf 123157785346106) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630687899719) (lf 909804095509102604) (lf 56630687899719) (lf 56630687899719)) (node (lf 13134604257418382426180) (lf 909831583702794302) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3285391)) (node (node (lf 1417379) (lf 13690945612) (lf 1417379) (lf 1417379)) (node (lf 121509793800333) (lf 7453277320681902964756) (lf 121509793800333) (lf 121509793800333)) (lf 16175194319) (lf 954873077803057163))) (node (node (node (lf 1630343) (lf 7822338307344378200092) (lf 1630343) (lf 1630343)) (node (lf 132504104607917) (lf 7453115184498247565320) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804250415255) (lf 7453340374375221149722) (lf 135804250415255) (lf 135804250415255)) (lf 3482023)) (node (node (lf 5436088337) (lf 9150449846254446313516) (lf 5436088337) (lf 5436088337)) (node (lf 1441187619047702560) (lf 7453376393276635529224) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6241820701) (lf 1071957877793341482) (lf 6241820701) (lf 6241820701)) (lf 3162439)) (node (node (lf 18143888187405) (lf 8855392024062220468288) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466157489704943750) (lf 855785093665898508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 8191327255104513048646) (lf 15503777959) (lf 15503777959)) (lf 3539321)) (node (node (lf 1400875) (lf 8855401042256591503444) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 891794095449096212) (lf 6375989319) (lf 6375989319)) (lf 1153054011731837104) (lf 1117010364392734806)))) (node (node (node (node (lf 548875) (lf 15435874315) (lf 548875) (lf 548875)) (node (lf 11611234445) (lf 1008923970986836054) (lf 11611234445) (lf 11611234445)) (node (lf 5839167571) (lf 999881586956828694) (lf 5839167571) (lf 5839167571)) (lf 8121147479)) (node (node (lf 42334217805837) (lf 9150593952646429409308) (lf 42334217805837) (lf 42334217805837)) (node (lf 16577257623) (lf 7010438362724686807048) (lf 16577257623) (lf 16577257623)) (node (lf 5973401673) (lf 882809985133166624) (lf 5973401673) (lf 5973401673)) (lf 3195163)) (node (node (lf 10537312403) (lf 9150548925446248644652) (lf 10537312403) (lf 10537312403)) (node (lf 15235326147) (lf 7305577262904345001996) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926440472734) (lf 972874282441506864) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3375445)) (node (node (lf 6375596059) (lf 136352327729216) (lf 6375596059) (lf 6375596059)) (node (lf 119310502109321) (lf 7231799298206673846292) (lf 119310502109321) (lf 119310502109321)) (lf 16040681643) (lf 85770967482396))) (node (node (node (lf 1335443) (lf 6862963500321660567580) (lf 1335443) (lf 1335443)) (node (lf 7449600047) (lf 15033204832) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726246480931749908) (lf 7453367393773962166294) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16711884985)) (node (node (lf 385055) (lf 954875276826345512) (lf 385055) (lf 385055)) (node (lf 94905178115550791936065562) (lf 891787497707929608) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136904298930391) (lf 130849266335776) (lf 136904298930391) (lf 136904298930391)) (lf 3457321)) (node (node (lf 5972877333) (lf 7896071256936496496698) (lf 5972877333) (lf 5972877333)) (node (lf 117111747289283) (lf 828747003226963980) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709958095064) (lf 999910180299456586) (lf 123709958095064) (lf 123709958095064)) (lf 3440993)) (node (node (lf 53330676293649) (lf 954875277229064268) (lf 53330676293649) (lf 53330676293649)) (node (lf 42336231399437) (lf 909808493555613716) (lf 42336231399437) (lf 42336231399437)) (lf 1941677) (lf 11543085063))) (node (node (node (lf 13221601413) (lf 9150422815860589019164) (lf 13221601413) (lf 13221601413)) (node (lf 62125695672361) (lf 101166210834470) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641470535) (lf 999883785980084250) (lf 52232641470535) (lf 52232641470535)) (lf 17249018081)) (node (node (lf 1695903) (lf 7084387488397454164012) (lf 1695903) (lf 1695903)) (node (lf 11732417495893935505438) (lf 101164197216264) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 104576584825608357357895706) (lf 7453340380972290916390) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3277119)) (node (node (lf 87421711769747) (lf 131953878499386) (lf 87421711769747) (lf 87421711769747)) (node (lf 98531217821735768159698950) (lf 828753600296828940) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 999903577189777470) (lf 1892455) (lf 1892455)) (lf 3441009)) (node (node (lf 10846892702916925472774) (lf 123158993305676) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1062962225558880396) (lf 891813891221798932) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1080995317645164718) (lf 1117002668079775816))) (node (node (node (lf 79791760605864921497911300) (lf 8855355975473992138780) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1080969475564880044) (lf 666607513789169672) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122609976533143) (lf 101166210138144) (lf 122609976533143) (lf 122609976533143)) (lf 3178765)) (node (node (lf 11879456905) (lf 7896125292435443646508) (lf 11879456905) (lf 11879456905)) (node (lf 106115691389105) (lf 909801896888844296) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101304989) (lf 7969903260431649685546) (lf 15101304989) (lf 15101304989)) (lf 3293511)) (node (node (lf 85837127663781805736230924) (lf 9150548936441364922432) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 40136939708425) (lf 7453340366678639755276) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941383) (lf 8781650096957661364312) (lf 135805726941383) (lf 135805726941383)) (lf 3391869)) (node (node (lf 11745468587) (lf 1080980466318393428) (lf 11745468587) (lf 11745468587)) (node (lf 14966972619) (lf 7969903248337021779988) (lf 14966972619) (lf 14966972619)) (lf 974899) (lf 6711623691)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16107044875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15906218125) (lf 14362116182) (lf 15906218125) (lf 15906218125)) (node (lf 14430150867) (lf 7010555464011580047382) (lf 14430150867) (lf 14430150867)) (lf 16577781975)) (node (node (lf 81000834017453136398098442) (lf 126454307012636) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 135252279607446) (lf 675614716265152520) (lf 135252279607446) (lf 135252279607446)) (node (lf 6510288981) (lf 999903577189629984) (lf 6510288981) (lf 6510288981)) (lf 3391773)) (node (node (lf 117108525670533) (lf 1008900881242652716) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161633475) (lf 8191020978444014092300) (lf 14161633475) (lf 14161633475)) (node (lf 122609909481630) (lf 909831590682116158) (lf 122609909481630) (lf 122609909481630)) (lf 3490133)) (node (node (lf 10671579287) (lf 8486457146985404858440) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 7969669061156398088212) (lf 1663051) (lf 1663051)) (lf 130857723052202) (lf 1116978478823964700))) (node (node (node (lf 1089541) (lf 774704903854850076) (lf 1089541) (lf 1089541)) (node (lf 16040468655) (lf 15435874404) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237829) (lf 7969885235038023893014) (lf 121510599237829) (lf 121510599237829)) (lf 1007725)) (node (node (lf 1187979) (lf 14227767336) (lf 1187979) (lf 1187979)) (node (lf 12752216218) (lf 999873890375434248) (lf 12752216218) (lf 12752216218)) (node (lf 136903762026697) (lf 7231889380094826070054) (lf 136903762026697) (lf 136903762026697)) (lf 3260715)) (node (node (lf 2214764553) (lf 8855355991966666555450) (lf 2214764553) (lf 2214764553)) (node (lf 117111747289221) (lf 7453178237092054122508) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 1071975470918910040) (lf 1859683) (lf 1859683)) (lf 3375461)) (node (node (lf 3422871587) (lf 8855392030659290234956) (lf 3422871587) (lf 3422871587)) (node (lf 59928551661581) (lf 828753600833699860) (lf 59928551661581) (lf 59928551661581)) (lf 1957999) (lf 1035930177937129530))) (node (node (node (lf 1105927) (lf 7896071240443822080028) (lf 1105927) (lf 1105927)) (node (lf 62126769446929) (lf 111063023444042) (lf 62126769446929) (lf 62126769446929)) (node (lf 65426780905495) (lf 7453250302382673575962) (lf 65426780905495) (lf 65426780905495)) (lf 17248821441)) (node (node (lf 1140957193) (lf 7379562415175108132908) (lf 1140957193) (lf 1140957193)) (node (lf 12953575583) (lf 7231979435594699227144) (lf 12953575583) (lf 12953575583)) (node (lf 6510321755) (lf 7453376409769309945894) (lf 6510321755) (lf 6510321755)) (lf 3440961)) (node (node (lf 711654513434574986) (lf 918839883811356736) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 127007486189767) (lf 828755799320117260) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911075) (lf 7969903274725300846660) (lf 16040911075) (lf 16040911075)) (lf 3424627)) (node (node (lf 11745419427) (lf 9150621000632472748108) (lf 11745419427) (lf 11745419427)) (node (lf 1695823) (lf 7305766418486741418004) (lf 1695823) (lf 1695823)) (lf 1657386792662171696) (lf 963882479503720524))) (node (node (node (lf 109960357789828) (lf 8486457122796149047324) (lf 109960357789828) (lf 109960357789828)) (node (lf 1080969475564863632) (lf 7010429355525432049672) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8191327264458147414166) (lf 101166881308704) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326221)) (node (node (lf 1812111379) (lf 8855355984270085161004) (lf 1812111379) (lf 1812111379)) (node (lf 1153027620231119024) (lf 972852292208951304) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1008927826794610844) (lf 972878686393663536) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3195211)) (node (node (lf 86321998758028) (lf 1116998268757950528) (lf 86321998758028) (lf 86321998758028)) (node (lf 48933703852101) (lf 8191246158425383026700) (lf 48933703852101) (lf 48933703852101)) (lf 16175128777) (lf 3506557)) (node (node (lf 102816082649251) (lf 8486511196778003169364) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040845519) (lf 1071938082557263892) (lf 16040845519) (lf 16040845519)) (lf 811059) (lf 737291))))) (node (node (node (node (node (lf 90117) (lf 126452897726564) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 9150621005030519259220) (lf 1417261) (lf 1417261)) (node (lf 62128917192777) (lf 101165136347158) (lf 62128917192777) (lf 62128917192777)) (lf 1859795)) (node (node (lf 352267) (lf 9150548916650155622428) (lf 352267) (lf 352267)) (node (lf 16577454265) (lf 7969660047360073564168) (lf 16577454265) (lf 16577454265)) (node (lf 1777753) (lf 104465953177632) (lf 1777753) (lf 1777753)) (lf 3293455)) (node (node (lf 10403111059) (lf 8265096202707324796972) (lf 10403111059) (lf 10403111059)) (node (lf 4765294659) (lf 666609712812425228) (lf 4765294659) (lf 4765294659)) (node (lf 52232909938767) (lf 855780691592855600) (lf 52232909938767) (lf 52232909938767)) (lf 3440973)) (node (node (lf 1302559) (lf 123158187999296) (lf 1302559) (lf 1302559)) (node (lf 119310502125765) (lf 999876089399083020) (lf 119310502125765) (lf 119310502125765)) (lf 16644882632) (lf 774704900767711243))) (node (node (node (lf 1597573) (lf 16644137080) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 1117015860944044122) (lf 4228259887) (lf 4228259887)) (node (lf 963886882651390098) (lf 909828289865531414) (lf 963886882651390098) (lf 963886882651390098)) (lf 206716307161204)) (node (node (lf 112710479093893) (lf 94564711235624) (lf 112710479093893) (lf 112710479093893)) (node (lf 16711688377) (lf 7969687068957837836296) (lf 16711688377) (lf 16711688377)) (node (lf 6510288969) (lf 108857020432416) (lf 6510288969) (lf 6510288969)) (lf 3277089)) (node (node (lf 5838725143) (lf 11543543852) (lf 5838725143) (lf 5838725143)) (node (lf 55531042054213) (lf 828744804203675660) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332287299617) (lf 107764488208452) (lf 53332287299617) (lf 53332287299617)) (lf 3473755)) (node (node (lf 14966841503) (lf 13422510152) (lf 14966841503) (lf 14966841503)) (node (lf 13893214411) (lf 7453178241490100633620) (lf 13893214411) (lf 13893214411)) (lf 7584194637) (lf 327687))) (node (node (node (lf 4630683653) (lf 9150359765465805717532) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 136354877866086) (lf 16040452263) (lf 16040452263)) (node (lf 990910679573217428) (lf 8191327228716233981974) (lf 990910679573217428) (lf 990910679573217428)) (lf 761917)) (node (node (lf 1302667) (lf 15033172008) (lf 1302667) (lf 1302667)) (node (lf 4094124061) (lf 7453250292487068925960) (lf 4094124061) (lf 4094124061)) (node (lf 1117015867454570696) (lf 882806693175001126) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3522861)) (node (node (lf 1261056276323024904) (lf 116560715481146) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 954875284410613892) (lf 855760899175350284) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504007331) (lf 7453376422963449479230) (lf 15504007331) (lf 15504007331)) (lf 3539301)) (node (node (lf 11476983971) (lf 1008918473160212556) (lf 11476983971) (lf 11476983971)) (node (lf 121509793849541) (lf 7453250299084138692628) (lf 121509793849541) (lf 121509793849541)) (lf 13503521126143398363182) (lf 12886007872))) (node (node (node (lf 1122439) (lf 9150449837458353291292) (lf 1122439) (lf 1122439)) (node (lf 132503030849709) (lf 5682227753418909384712) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881943) (lf 855785094605422618) (lf 122610110881943) (lf 122610110881943)) (lf 3318163)) (node (node (lf 3288473609) (lf 864785693166534700) (lf 3288473609) (lf 3288473609)) (node (lf 35738356260913) (lf 882780299124572168) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510321741) (lf 7453277332776530870314) (lf 6510321741) (lf 6510321741)) (lf 3178821)) (node (node (lf 18143888236565) (lf 954868680159297600) (lf 18143888236565) (lf 18143888236565)) (node (lf 8486430125394151096454) (lf 7453277316283856453644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 8191264204709729747014) (lf 16040911015) (lf 16040911015)) (lf 3449251)) (node (node (lf 162730472685576) (lf 963886874530332756) (lf 162730472685576) (lf 162730472685576)) (node (lf 5302214727) (lf 7453367392674450538516) (lf 5302214727) (lf 5302214727)) (lf 16175194289) (lf 14227767307)))) (node (node (node (node (lf 548871) (lf 819211) (lf 548871) (lf 548871)) (node (lf 90673421238059478307651596) (lf 136353669906516) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 101553901350691461298487312) (lf 909809593067241494) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 958549)) (node (node (lf 1400971) (lf 10469720092) (lf 1400971) (lf 1400971)) (node (lf 12819161239) (lf 675614713043927048) (lf 12819161239) (lf 12819161239)) (node (lf 5973401685) (lf 118759604551712) (lf 5973401685) (lf 5973401685)) (lf 3293463)) (node (node (lf 1220629) (lf 116559775957036) (lf 1220629) (lf 1220629)) (node (lf 13356277955) (lf 828743704692031500) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162959) (lf 7453376415266868084784) (lf 123710025162959) (lf 123710025162959)) (lf 3244369)) (node (node (lf 6375612447) (lf 126456722931776) (lf 6375612447) (lf 6375612447)) (node (lf 119310502125705) (lf 6493929535256949604372) (lf 119310502125705) (lf 119310502125705)) (lf 15906463915) (lf 954848891969896476))) (node (node (node (lf 1204363) (lf 85767947091996) (lf 1204363) (lf 1204363)) (node (lf 7449468971) (lf 15435874394) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 7453340372176197894166) (lf 48933972254741) (lf 48933972254741)) (lf 17249018073)) (node (node (lf 7526974222789667537028) (lf 1116998268757737512) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34638576050203) (lf 101164196823048) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441764553) (lf 999910174259494944) (lf 119311441764553) (lf 119311441764553)) (lf 3260711)) (node (node (lf 963857191810515078) (lf 136350985551916) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97926681115941660810297348) (lf 7969669056758351577100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025212121) (lf 972886383511928902) (lf 123710025212121) (lf 123710025212121)) (lf 3318163)) (node (node (lf 53330676293661) (lf 13422592072) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535388921925) (lf 855765297221861396) (lf 44535388921925) (lf 44535388921925)) (lf 7315497005) (lf 900814488306286603))) (node (node (node (lf 13221568645) (lf 7822257242551085383708) (lf 13221568645) (lf 13221568645)) (node (lf 62125695688745) (lf 765688910721662988) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 891797393312579610) (lf 1761367) (lf 1761367)) (lf 1941725)) (node (node (lf 1433735) (lf 1117024657037197352) (lf 1433735) (lf 1433735)) (node (lf 1564735) (lf 882806691161735176) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 972878685722574886) (lf 52232909840411) (lf 52232909840411)) (lf 3359035)) (node (node (lf 50031738740763) (lf 12483067962) (lf 50031738740763) (lf 50031738740763)) (node (lf 98530627489893313900199942) (lf 76971182915596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1603345246266892386) (lf 7969903271426765963326) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3309935)) (node (node (lf 1417349) (lf 1008918473428697164) (lf 1417349) (lf 1417349)) (node (lf 130305886822541) (lf 792714903646765076) (lf 130305886822541) (lf 130305886822541)) (lf 16175194287) (lf 963880277192015879))) (node (node (node (lf 1122313) (lf 8265060165114212745244) (lf 1122313) (lf 1122313)) (node (lf 132503030833297) (lf 630578719991365640) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631495) (lf 972862187813601306) (lf 122609976631495) (lf 122609976631495)) (lf 3514795)) (node (node (lf 5436219409) (lf 105564659515436) (lf 5436219409) (lf 5436219409)) (node (lf 11806208975238779502624) (lf 891787498379329544) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6241755165) (lf 7453367404769078444074) (lf 6241755165) (lf 6241755165)) (lf 3211591)) (node (node (lf 51129505521677) (lf 9150539929242110165056) (lf 51129505521677) (lf 51129505521677)) (node (lf 1646665) (lf 882806691430170636) (lf 1646665) (lf 1646665)) (node (lf 131407143526599) (lf 972888576092667978) (lf 131407143526599) (lf 131407143526599)) (lf 3187075)) (node (node (lf 10994466657705893576714) (lf 9150548947436481200212) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731143) (lf 7969885233938512265236) (lf 7449731143) (lf 7449731143)) (lf 1007735) (lf 14362402902)))) (node (node (node (node (lf 286739) (lf 15436177510) (lf 286739) (lf 286739)) (node (lf 15906218155) (lf 9150593984532266614870) (lf 15906218155) (lf 15906218155)) (node (lf 6107603027) (lf 828753600967917590) (lf 6107603027) (lf 6107603027)) (lf 16712130791)) (node (node (lf 80999653353768227677749252) (lf 123155772080156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 104465954029718) (lf 7231799291609604079624) (lf 104465954029718) (lf 104465954029718)) (node (lf 8120901719) (lf 909831583300042784) (lf 8120901719) (lf 8120901719)) (lf 3277083)) (node (node (lf 117108525670547) (lf 117659287601196) (lf 117108525670547) (lf 117108525670547)) (node (lf 13624729795) (lf 7453151215494289850380) (lf 13624729795) (lf 13624729795)) (node (lf 123160269340830) (lf 8191327243009885143088) (lf 123160269340830) (lf 123160269340830)) (lf 3391829)) (node (node (lf 4228112407) (lf 8486421118188385828936) (lf 4228112407) (lf 4228112407)) (node (lf 13490495625) (lf 7305586274501646270484) (lf 13490495625) (lf 13490495625)) (lf 15235375275) (lf 85771235917852))) (node (node (node (lf 1597587) (lf 7084324429206577840156) (lf 1597587) (lf 1597587)) (node (lf 11879702699) (lf 126458870415456) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400518164) (lf 882787995705966614) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1153058410315055288)) (node (node (lf 647199) (lf 13690830888) (lf 647199) (lf 647199)) (node (lf 94905178124557991190806554) (lf 909801896485847048) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136903762043081) (lf 999917870841004064) (lf 136903762043081) (lf 136903762043081)) (lf 3522857)) (node (node (lf 2214780937) (lf 864793389747929146) (lf 2214780937) (lf 2214780937)) (node (lf 117111747322053) (lf 7010456379322219577356) (lf 117111747322053) (lf 117111747322053)) (node (lf 140752589668572) (lf 118759604551760) (lf 140752589668572) (lf 140752589668572)) (lf 3490145)) (node (node (lf 87046201075363972919820304) (lf 8265096220299510841420) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 59928820162629) (lf 81369229426708) (lf 59928820162629) (lf 59928820162629)) (lf 16175177933) (lf 11543085067))) (node (node (node (lf 1220741) (lf 102265050841116) (lf 1220741) (lf 1220741)) (node (lf 62126769446957) (lf 101166881873968) (lf 62126769446957) (lf 62126769446957)) (node (lf 47834326425623) (lf 828753601236353050) (lf 47834326425623) (lf 47834326425623)) (lf 17249018049)) (node (node (lf 1695919) (lf 837764095402262572) (lf 1695919) (lf 1695919)) (node (lf 1432179870104141854) (lf 972878683709308936) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 104576584816600607743361050) (lf 7969849215037097885734) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3309887)) (node (node (lf 102815008792731) (lf 136351925076026) (lf 102815008792731) (lf 102815008792731)) (node (lf 118210990497987) (lf 7453232280287582666764) (lf 118210990497987) (lf 118210990497987)) (node (lf 61029808136231) (lf 8191327250706466537534) (lf 61029808136231) (lf 61029808136231)) (lf 3457393)) (node (node (lf 88859811084653856798556166) (lf 1080976068271964236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472097464460) (lf 909828289731313684) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1974385) (lf 13422878792))) (node (node (node (lf 110510650499205) (lf 9150503880653881835548) (lf 110510650499205) (lf 110510650499205)) (node (lf 1080961229026328720) (lf 6124985639985762959368) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804653068439) (lf 909818389160312864) (lf 135804653068439) (lf 135804653068439)) (lf 3195149)) (node (node (lf 96766755176584) (lf 918828888023990316) (lf 96766755176584) (lf 96766755176584)) (node (lf 141300197744825) (lf 7969903241739952013320) (lf 141300197744825) (lf 141300197744825)) (node (lf 14832804045) (lf 882806693846089776) (lf 14832804045) (lf 14832804045)) (lf 3342663)) (node (node (lf 86322065875085) (lf 117660629778496) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933703852103) (lf 855760900383555596) (lf 48933703852103) (lf 48933703852103)) (lf 135805726941351) (lf 3416479)) (node (node (lf 102815948431523) (lf 1117009263874228308) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714443) (lf 8191264177221939052564) (lf 16040714443) (lf 16040714443)) (lf 1007715) (lf 126452897726554)))) (node (node (node (node (lf 1106053) (lf 16107266160) (lf 1106053) (lf 1106053)) (node (lf 1062946280693907596) (lf 126458199326806) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916739) (lf 7453277321781414592534) (lf 14295916739) (lf 14295916739)) (lf 2023655)) (node (node (lf 95118293082253) (lf 131951865233436) (lf 95118293082253) (lf 95118293082253)) (node (lf 135252682260630) (lf 7969669054559328321544) (lf 135252682260630) (lf 135252682260630)) (node (lf 66526426865737) (lf 891820483057057824) (lf 66526426865737) (lf 66526426865737)) (lf 3440925)) (node (node (lf 14295474325) (lf 9150593961442522431532) (lf 14295474325) (lf 14295474325)) (node (lf 15235375299) (lf 8781316788803793485836) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 104465953325118) (lf 1843297) (lf 1843297)) (lf 3539285)) (node (node (lf 12819095707) (lf 9150539933640156676168) (lf 12819095707) (lf 12819095707)) (node (lf 99739700883462732043010058) (lf 8191029990041315360788) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 129757540335786) (lf 10470088732))) (node (node (node (lf 872488965) (lf 8264916049926136627228) (lf 872488965) (lf 872488965)) (node (lf 11745452199) (lf 1117024657037197412) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237781) (lf 909809593470238742) (lf 121510599237781) (lf 121510599237781)) (lf 1007709)) (node (node (lf 1187975) (lf 1117010363385823272) (lf 1187975) (lf 1187975)) (node (lf 104466155389082) (lf 1071931485487104008) (lf 104466155389082) (lf 104466155389082)) (node (lf 136904298930377) (lf 7453250308979743342630) (lf 136904298930377) (lf 136904298930377)) (lf 3309867)) (node (node (lf 5972959253) (lf 112162668904506) (lf 5972959253) (lf 5972959253)) (node (lf 954875284611965122) (lf 693631313797922828) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6913040483) (lf 7305793463174249873470) (lf 6913040483) (lf 6913040483)) (lf 3391845)) (node (node (lf 6644097059) (lf 9150539935839179931724) (lf 6644097059) (lf 6644097059)) (node (lf 100344827939109294114947140) (lf 7010510426915794632724) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129856897071) (lf 1116994971498381370))) (node (node (node (lf 73735) (lf 864776896402423836) (lf 73735) (lf 73735)) (node (lf 91882494582086001678942224) (lf 909831586185822270) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441748167) (lf 765696604417376282) (lf 119311441748167) (lf 119311441748167)) (lf 1157561459784024256)) (node (node (lf 2214731789) (lf 7527136367765052981292) (lf 2214731789) (lf 2214731789)) (node (lf 12819325103) (lf 7453340364479616499720) (lf 12819325103) (lf 12819325103)) (node (lf 6241869909) (lf 909818389563260966) (lf 6241869909) (lf 6241869909)) (lf 3473729)) (node (node (lf 837756402579759242) (lf 8855355995265201438784) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 127008023060679) (lf 7453250294686092181516) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504007367) (lf 972885277557784644) (lf 15504007367) (lf 15504007367)) (lf 3252619)) (node (node (lf 15503515811) (lf 126457528238156) (lf 15503515811) (lf 15503515811)) (node (lf 5436465227) (lf 7453340371076686266388) (lf 5436465227) (lf 5436465227)) (lf 1657386792527724592) (lf 13690830855))) (node (node (node (lf 109960827576452) (lf 8855392004271011168284) (lf 109960827576452) (lf 109960827576452)) (node (lf 1515669) (lf 7231790284410349322248) (lf 1515669) (lf 1515669)) (node (lf 9076798002144061571222) (lf 909823886718533664) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162383)) (node (node (lf 1812127763) (lf 9150503889449974857772) (lf 1812127763) (lf 1812127763)) (node (lf 140750441922744) (lf 8191327221019652587528) (lf 140750441922744) (lf 140750441922744)) (node (lf 1826911) (lf 1071957878195994672) (lf 1826911) (lf 1826911)) (lf 3244363)) (node (node (lf 120956816408724) (lf 12885639232) (lf 120956816408724) (lf 120956816408724)) (node (lf 44535120437257) (lf 909804095912099852) (lf 44535120437257) (lf 44535120437257)) (lf 16711999689) (lf 3539325)) (node (node (lf 11745452195) (lf 9150593983432754987092) (lf 11745452195) (lf 11745452195)) (node (lf 1071978770998051014) (lf 8191327227616722354196) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 679987) (lf 1138778))))) (node (node (node (node (node (lf 155653) (lf 136348502524004) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 126458065109076) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750363153) (lf 855766396733489174) (lf 53331750363153) (lf 53331750363153)) (lf 16510632146)) (node (node (lf 614411) (lf 85768618590236) (lf 614411) (lf 614411)) (node (lf 12416508055) (lf 8191020976244990836744) (lf 12416508055) (lf 12416508055)) (node (lf 53332287348821) (lf 107764488110112) (lf 53332287348821) (lf 53332287348821)) (lf 3326223)) (node (node (lf 14161207443) (lf 954857685714108460) (lf 14161207443) (lf 14161207443)) (node (lf 5033730115) (lf 6124985642184786214924) (lf 5033730115) (lf 5033730115)) (node (lf 105784551419033653416149022) (lf 7969849220534656024624) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3457357)) (node (node (lf 2214846491) (lf 1080969471202197568) (lf 2214846491) (lf 2214846491)) (node (lf 13490512069) (lf 1071933684510752780) (lf 13490512069) (lf 13490512069)) (lf 136355549855944) (lf 900805696441352220))) (node (node (node (lf 1204359) (lf 774704900767809564) (lf 1204359) (lf 1204359)) (node (lf 7449485359) (lf 15033172058) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 972878684648833046) (lf 1744981) (lf 1744981)) (lf 1693419988264583256)) (node (node (lf 112711552835717) (lf 1116987273641295912) (lf 112711552835717) (lf 112711552835717)) (node (lf 1531963) (lf 8191047997842755108872) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 972886377069330464) (lf 8120967257) (lf 8120967257)) (lf 3162407)) (node (node (lf 10256777031044682629126) (lf 126455380754476) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 55531042086981) (lf 7231799293808627335180) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600517712) (lf 1071964475802632260) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3539291)) (node (node (lf 999903581552459926) (lf 9150593976835685220424) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13758980291) (lf 693635711844433940) (lf 13758980291) (lf 13758980291)) (lf 7584194605) (lf 1105960))) (node (node (node (lf 9463472261) (lf 94568469331996) (lf 9463472261) (lf 9463472261)) (node (lf 16040583343) (lf 136355548954736) (lf 16040583343) (lf 16040583343)) (node (lf 972894631594852500) (lf 765696601867157530) (lf 972894631594852500) (lf 972894631594852500)) (lf 14020074998952721350716)) (node (node (lf 1433739) (lf 131948912345128) (lf 1433739) (lf 1433739)) (node (lf 4362575917) (lf 828759097586614280) (lf 4362575917) (lf 4362575917)) (node (lf 1117015867454554312) (lf 891813892429758502) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3178801)) (node (node (lf 1261056276323008520) (lf 9150548933142830039098) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 954875284611965060) (lf 882782497342226444) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1859779) (lf 891817185193279550) (lf 1859779) (lf 1859779)) (lf 3457383)) (node (node (lf 15235080355) (lf 112156897656908) (lf 15235080355) (lf 15235080355)) (node (lf 130305886871749) (lf 7010555462912068419604) (lf 130305886871749) (lf 130305886871749)) (lf 1648378493358686254) (lf 12885426187))) (node (node (node (lf 1237127) (lf 105563585773596) (lf 1237127) (lf 1237127)) (node (lf 132504104607919) (lf 630578716770140168) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804250415303) (lf 909828290133966874) (lf 135804250415303) (lf 135804250415303)) (lf 3350935)) (node (node (lf 5435957257) (lf 8486367059599694495788) (lf 5435957257) (lf 5435957257)) (node (lf 35738356162593) (lf 7969876220142187741192) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510321693) (lf 891813892698193962) (lf 6510321693) (lf 6510321693)) (lf 3195205)) (node (node (lf 18143888236557) (lf 8265096213702441074752) (lf 18143888236557) (lf 18143888236557)) (node (lf 8486466154191170060422) (lf 792710505600253964) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 8781560015069509140550) (lf 16577781959) (lf 16577781959)) (lf 3473785)) (node (node (lf 1333091880732508168) (lf 8265105231896812109908) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 6375989323) (lf 882786896194338836) (lf 6375989323) (lf 6375989323)) (lf 16175177905) (lf 14228217940)))) (node (node (node (node (lf 155659) (lf 1138788) (lf 155659) (lf 155659)) (node (lf 11068532865974057410572) (lf 1117010363385856086) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 101553901350691461298454544) (lf 82468741054486) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2023543)) (node (node (lf 1663115) (lf 1008892085149630492) (lf 1663115) (lf 1663115)) (node (lf 16577454247) (lf 6493929528659879837704) (lf 16577454247) (lf 16577454247)) (node (lf 66526963769431) (lf 122058139484192) (lf 66526963769431) (lf 66526963769431)) (lf 3408153)) (node (node (lf 5704425491) (lf 8265105209906579554348) (lf 5704425491) (lf 5704425491)) (node (lf 13624713411) (lf 7010429357724455305228) (lf 13624713411) (lf 13624713411)) (node (lf 123710025162911) (lf 909823887121399856) (lf 123710025162911) (lf 123710025162911)) (lf 3293521)) (node (node (lf 2080595991) (lf 9150666030031676768320) (lf 2080595991) (lf 2080595991)) (node (lf 13490512009) (lf 828744804740546580) (lf 13490512009) (lf 13490512009)) (lf 16040878283) (lf 954848892238331932))) (node (node (node (lf 1335435) (lf 1008892084880736284) (lf 1335435) (lf 1335435)) (node (lf 4228243495) (lf 16107044954) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400632900) (lf 7969849206241004863510) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17249018041)) (node (node (lf 7527046280383705464964) (lf 12885426216) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 32439015923739) (lf 855758700152094728) (lf 32439015923739) (lf 32439015923739)) (node (lf 136903762043093) (lf 1071967769371164704) (lf 136903762043093) (lf 136903762043093)) (lf 3309863)) (node (node (lf 2214780949) (lf 7527136375461634375738) (lf 2214780949) (lf 2214780949)) (node (lf 112713432342723) (lf 693631310576697356) (lf 112713432342723) (lf 112713432342723)) (node (lf 141302345490649) (lf 111063023091786) (lf 141302345490649) (lf 141302345490649)) (lf 3342687)) (node (node (lf 4362346513) (lf 131954818023496) (lf 4362346513) (lf 4362346513)) (node (lf 44535388921869) (lf 882786895388737556) (lf 44535388921869) (lf 44535388921869)) (lf 1974509) (lf 1008900880973791243))) (node (node (node (lf 10000375941) (lf 7896044218846057807900) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446959) (lf 81372115107860) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232775721031) (lf 909811792090497050) (lf 52232775721031) (lf 52232775721031)) (lf 17181802716)) (node (node (lf 1695879) (lf 16107044904) (lf 1695879) (lf 1695879)) (node (lf 35738356244527) (lf 891813890416492552) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584825608357357961290) (lf 999900283486847014) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3391803)) (node (node (lf 85231410240267290920763402) (lf 126456320278586) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98531217785703672605851654) (lf 972854491231813644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603345245797105732) (lf 8191264200311683235902) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3342703)) (node (node (lf 11544051844) (lf 8855446073854818779212) (lf 11544051844) (lf 11544051844)) (node (lf 1062970472097464516) (lf 7969786154746709934100) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16040911055) (lf 1008916274136809479))) (node (node (node (lf 2751537157) (lf 918820092602056732) (lf 2751537157) (lf 2751537157)) (node (lf 132504104607889) (lf 5534689829625983565832) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976631447) (lf 999883785980477466) (lf 122609976631447) (lf 122609976631447)) (lf 3178761)) (node (node (lf 9731940489) (lf 109962706092076) (lf 9731940489) (lf 9731940489)) (node (lf 1441187619047604256) (lf 7969885227341442498568) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101305045) (lf 7453376411968333201450) (lf 15101305045) (lf 15101305045)) (lf 3227975)) (node (node (lf 85837127663781805736280084) (lf 116561118134336) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 44535120453701) (lf 909828289194442764) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526567) (lf 999910174259544138) (lf 131407143526567) (lf 131407143526567)) (lf 3219847)) (node (node (lf 10994520702001000833034) (lf 117661971955796) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7449862223) (lf 8781541973183208931348) (lf 7449862223) (lf 7449862223)) (lf 974947) (lf 14362001419)))) (node (node (node (node (lf 548883) (lf 1117024658312331376) (lf 548883) (lf 548883)) (node (lf 11879686285) (lf 123159664394326) (lf 11879686285) (lf 11879686285)) (node (lf 5704933443) (lf 7453232285785140805654) (lf 5704933443) (lf 5704933443)) (lf 16712130775)) (node (node (lf 81000833945388945089052676) (lf 1080949679992897564) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135252682408102) (lf 7305586267904576503816) (lf 135252682408102) (lf 135252682408102)) (node (lf 53332287332425) (lf 104458973855776) (lf 53332287332425) (lf 53332287332425)) (lf 3326235)) (node (node (lf 14295408787) (lf 1116987273641672748) (lf 14295408787) (lf 14295408787)) (node (lf 14161600707) (lf 666609716033650700) (lf 14161600707) (lf 14161600707)) (node (lf 123160269275294) (lf 882809992917844030) (lf 123160269275294) (lf 123160269275294)) (lf 3424597)) (node (node (lf 6375596055) (lf 112163608428616) (lf 6375596055) (lf 6375596055)) (node (lf 14564270217) (lf 7453160227091591118868) (lf 14564270217) (lf 14564270217)) (lf 130857723248842) (lf 1035913685262712860))) (node (node (node (lf 1597603) (lf 7527046286976412385308) (lf 1597603) (lf 1597603)) (node (lf 11879702695) (lf 131956428636256) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530389) (lf 7453376400973216923670) (lf 119311307530389) (lf 119311307530389)) (lf 1007707)) (node (node (lf 647215) (lf 963886874261880872) (lf 647215) (lf 647215)) (node (lf 105015911211163) (lf 74772159660040) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622493385) (lf 1071975465952673824) (lf 123709622493385) (lf 123709622493385)) (lf 3195179)) (node (node (lf 5972959255) (lf 9150449853951027707962) (lf 5972959255) (lf 5972959255)) (node (lf 112713432342661) (lf 7231817308207136849932) (lf 112713432342661) (lf 112713432342661)) (node (lf 140752589668568) (lf 122058139484240) (lf 140752589668568) (lf 140752589668568)) (lf 3514795)) (node (node (lf 1335331) (lf 954875277900152908) (lf 1335331) (lf 1335331)) (node (lf 44535388872717) (lf 972858889278324756) (lf 44535388872717) (lf 44535388872717)) (lf 16175177901) (lf 11543863340))) (node (node (node (lf 13221666949) (lf 7527136358968959959068) (lf 13221666949) (lf 13221666949)) (node (lf 35737416572945) (lf 101166881923120) (lf 35737416572945) (lf 35737416572945)) (node (lf 65427317907527) (lf 7453232287984164061210) (lf 65427317907527) (lf 65427317907527)) (lf 17248952545)) (node (node (lf 7600842271574581133446) (lf 9150422824656682041388) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1432179320012783646) (lf 999900281473581064) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 104576584825607806998102042) (lf 7453367402570055188518) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3350935)) (node (node (lf 102814874558611) (lf 109964048269376) (lf 102814874558611) (lf 102814874558611)) (node (lf 127007083520195) (lf 8191102043237306908684) (lf 127007083520195) (lf 127007083520195)) (node (lf 65427854647335) (lf 891820483728162884) (lf 65427854647335) (lf 65427854647335)) (lf 3482023)) (node (node (lf 10847144904496058220550) (lf 1117004865827799116) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854107422429315212) (lf 101165002522644) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129856716849) (lf 13422911560))) (node (node (node (lf 79174032212100) (lf 112160655638556) (lf 79174032212100) (lf 79174032212100)) (node (lf 8855301943827497320592) (lf 6493920521460625080328) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 135804116066455) (lf 972868784883023904) (lf 135804116066455) (lf 135804116066455)) (lf 3244301)) (node (node (lf 1204243) (lf 8265060173910305767468) (lf 1204243) (lf 1204243)) (node (lf 141300197744817) (lf 8191264170624869285896) (lf 141300197744817) (lf 141300197744817)) (node (lf 14832803997) (lf 891813893100847152) (lf 14832803997) (lf 14832803997)) (lf 3490121)) (node (node (lf 121506572230805) (lf 1008911876090445888) (lf 121506572230805) (lf 121506572230805)) (node (lf 44535120453641) (lf 7969849200743446724620) (lf 44535120453641) (lf 44535120453641)) (lf 9076870067985174806694) (lf 3441021)) (node (node (lf 11611234467) (lf 14227816532) (lf 11611234467) (lf 11611234467)) (node (lf 14966972615) (lf 8781559987581718446100) (lf 14966972615) (lf 14966972615)) (lf 1007699) (lf 737287)))) (node (node (node (node (lf 1138821) (lf 16643981319) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 9150666042126304673878) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 855785094336987158) (lf 14295916691) (lf 14295916691)) (lf 2023639)) (node (node (lf 112710479126669) (lf 136349911810076) (lf 112710479126669) (lf 112710479126669)) (node (lf 1581241) (lf 8191029983444245594120) (lf 1581241) (lf 1581241)) (node (lf 5973385289) (lf 107757508788256) (lf 5973385289) (lf 5973385289)) (lf 3490077)) (node (node (lf 14295408773) (lf 123156845821996) (lf 14295408773) (lf 14295408773)) (node (lf 8338874188302428700867) (lf 5682272791614206427148) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018385) (lf 972881985465417790) (lf 53332690018385) (lf 53332690018385)) (lf 3359067)) (node (node (lf 14966579355) (lf 116561655005256) (lf 14966579355) (lf 14966579355)) (node (lf 12175202411205714526218) (lf 7010456383720266088468) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 130857051963562) (lf 10469212171))) (node (node (node (lf 4630585349) (lf 774704904525938716) (lf 4630585349) (lf 4630585349)) (node (lf 12819226795) (lf 16107044964) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 7969903249436533407766) (lf 119311307415701) (lf 119311307415701)) (lf 1007677)) (node (node (lf 1302673) (lf 14362001448) (lf 1302673) (lf 1302673)) (node (lf 12550750362) (lf 828753600028393480) (lf 12550750362) (lf 12550750362)) (node (lf 1008925627905638600) (lf 828759099599880230) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3326251)) (node (node (lf 5972860937) (lf 8265096210403906191418) (lf 5972860937) (lf 5972860937)) (node (lf 7822338331541218279556) (lf 8191048000041778364428) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778806339) (lf 7453367415764194721854) (lf 6778806339) (lf 6778806339)) (lf 3424613)) (node (node (lf 1368227) (lf 116561923440716) (lf 1368227) (lf 1368227)) (node (lf 100344827939109294114947084) (lf 7305658332095684329492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1648379043718676526) (lf 12482723851))) (node (node (node (lf 188423) (lf 8265006121918684200988) (lf 188423) (lf 188423)) (node (lf 91882494649641645491191824) (lf 909831586588475454) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311441748119) (lf 8191120065332397817882) (lf 119311441748119) (lf 119311441748119)) (lf 3187075)) (node (node (lf 3288473613) (lf 7822284272944942678060) (lf 3288473613) (lf 3288473613)) (node (lf 12819325087) (lf 7969849198544423469064) (lf 12819325087) (lf 12819325087)) (node (lf 6241869901) (lf 7969903258232626429990) (lf 6241869901) (lf 6241869901)) (lf 3506497)) (node (node (lf 837755303000948874) (lf 9150503900445091135552) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 127008023044291) (lf 7969759128750899150860) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504007335) (lf 8191327254005001420868) (lf 15504007335) (lf 15504007335)) (lf 3375481)) (node (node (lf 1035923583015338118) (lf 9150666036628746534988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465223) (lf 855765298430066708) (lf 5436465223) (lf 5436465223)) (lf 16175194349) (lf 13690830859))) (node (node (node (lf 1138699) (lf 9150539909450900865052) (lf 1138699) (lf 1138699)) (node (lf 1507476) (lf 7305577260705321746440) (lf 1507476) (lf 1507476)) (node (lf 9076770979996205891734) (lf 96762392346656) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211535)) (node (node (lf 10134659219) (lf 112161729380396) (lf 10134659219) (lf 10134659219)) (node (lf 140750441922736) (lf 8781650052977196253192) (lf 140750441922736) (lf 140750441922736)) (node (lf 53332690034775) (lf 7231979457584931782704) (lf 53332690034775) (lf 53332690034775)) (lf 3293515)) (node (node (lf 120956816408716) (lf 1008911876358930496) (lf 120956816408716) (lf 120956816408716)) (node (lf 48933166948361) (lf 7969903243938975268876) (lf 48933166948361) (lf 48933166948361)) (lf 16712081609) (lf 3383707)) (node (node (lf 12550791339) (lf 123159530176596) (lf 12550791339) (lf 12550791339)) (node (lf 53331750412361) (lf 8781623037976501747732) (lf 53331750412361) (lf 53331750412361)) (lf 111830139851395718072385586) (lf 1080987063388209163))))) (node (node (node (node (node (lf 286725) (lf 136348770959460) (lf 286725) (lf 286725)) (node (lf 11068316686594672508940) (lf 9150666041026793046100) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 101553310987325458780586000) (lf 882787994900365334) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 991349)) (node (node (lf 1155211) (lf 1080949679992815644) (lf 1155211) (lf 1155211)) (node (lf 16577405095) (lf 8781316786604770230280) (lf 16577405095) (lf 16577405095)) (node (lf 48934106603593) (lf 108863999754272) (lf 48934106603593) (lf 48934106603593)) (lf 3227927)) (node (node (lf 14161240211) (lf 8855392013067104190508) (lf 14161240211) (lf 14161240211)) (node (lf 5033746499) (lf 6272559594774731063308) (lf 5033746499) (lf 5033746499)) (node (lf 12913153249393488019486) (lf 7453367408067613327408) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3178833)) (node (node (lf 2214846487) (lf 1116998268758032448) (lf 2214846487) (lf 2214846487)) (node (lf 110514274869385) (lf 8781650055176219508748) (lf 110514274869385) (lf 110514274869385)) (lf 16644964552) (lf 918820094950866972))) (node (node (node (lf 1335431) (lf 918820090991149084) (lf 1335431) (lf 1335431)) (node (lf 3154468903) (lf 819290) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 999900282413105174) (lf 46734814781461) (lf 46734814781461)) (lf 206716307144792)) (node (node (lf 112711552966797) (lf 11543085096) (lf 112711552966797) (lf 112711552966797)) (node (lf 33539064422427) (lf 747672307484590088) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120901705) (lf 111056043720736) (lf 8120901705) (lf 8120901705)) (lf 3211559)) (node (node (lf 14429642899) (lf 9150666019036560490540) (lf 14429642899) (lf 14429642899)) (node (lf 97926090784102505085681668) (lf 7453160222693544607756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12986944728738600517664) (lf 909835988728627270) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3162463)) (node (node (lf 4362346525) (lf 123158724870216) (lf 4362346525) (lf 4362346525)) (node (lf 927853687049044106) (lf 792714901499150356) (lf 927853687049044106) (lf 927853687049044106)) (lf 7315693645) (lf 327691))) (node (node (node (lf 10000343173) (lf 7084387479601361141788) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 666607519493423112) (lf 1450033) (lf 1450033)) (node (lf 990909030104334484) (lf 855768595756744730) (lf 990909030104334484) (lf 990909030104334484)) (lf 2105581)) (node (node (lf 1695883) (lf 819240) (lf 1695883) (lf 1695883)) (node (lf 4362575901) (lf 7453277314084833198088) (lf 4362575901) (lf 4362575901)) (node (lf 52233044189211) (lf 909828290939273254) (lf 52233044189211) (lf 52233044189211)) (lf 3244337)) (node (node (lf 1269787) (lf 12482986042) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 891789696731185164) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 7969885257028256448574) (lf 1859747) (lf 1859747)) (lf 3260783)) (node (node (lf 15235113123) (lf 1117004865827717196) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 7305703368091958116372) (lf 112713566560397) (lf 112713566560397)) (lf 16175194343) (lf 918844280247222283))) (node (node (node (lf 1368199) (lf 109961632350236) (lf 1368199) (lf 1368199)) (node (lf 106114751766673) (lf 7231754255613330292744) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311441649815) (lf 101165405175834) (lf 119311441649815) (lf 119311441649815)) (lf 3449251)) (node (node (lf 3288604689) (lf 8855301941074556616748) (lf 3288604689) (lf 3288604689)) (node (lf 1441187619047702576) (lf 8191237149027105013768) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820749) (lf 909828291207708714) (lf 6241820749) (lf 6241820749)) (lf 3227973)) (node (node (lf 15944730714125) (lf 954868680830386240) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489772093574) (lf 8191147079233580695564) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16577781927) (lf 972886377069412422) (lf 16577781927) (lf 16577781927)) (lf 3506553)) (node (node (lf 162730942472200) (lf 963886875201421396) (lf 162730942472200) (lf 162730942472200)) (node (lf 7449731147) (lf 7453376399873705295892) (lf 7449731147) (lf 7449731147)) (lf 17248952497) (lf 1035945571099918422)))) (node (node (node (node (lf 286731) (lf 15436144742) (lf 286731) (lf 286731)) (node (lf 11879686315) (lf 14362034262) (lf 11879686315) (lf 11879686315)) (node (lf 1728595) (lf 972859988789952534) (lf 1728595) (lf 1728595)) (lf 8121147495)) (node (node (lf 1155085) (lf 8486511165991677591580) (lf 1155085) (lf 1155085)) (node (lf 16577454231) (lf 828744803935240200) (lf 16577454231) (lf 16577454231)) (node (lf 6510288983) (lf 130854232637472) (lf 6510288983) (lf 6510288983)) (lf 3490073)) (node (node (lf 5704491029) (lf 8855401020266358947884) (lf 5704491029) (lf 5704491029)) (node (lf 14161584323) (lf 7231790286609372577804) (lf 14161584323) (lf 14161584323)) (node (lf 123160269340878) (lf 7969903263730184568880) (lf 123160269340878) (lf 123160269340878)) (lf 3342673)) (node (node (lf 4228112411) (lf 131954281152576) (lf 4228112411) (lf 4228112411)) (node (lf 14564270277) (lf 7010438369321756573716) (lf 14564270277) (lf 14564270277)) (lf 16040878251) (lf 963856091224653852))) (node (node (node (lf 1597579) (lf 10469310492) (lf 1597579) (lf 1597579)) (node (lf 7449468967) (lf 16643981402) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632852) (lf 7305793441184017317910) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303956054201)) (node (node (lf 7527046286980775231620) (lf 13422362664) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 94905178124558541550600218) (lf 882780298318970888) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709622509769) (lf 118753162035232) (lf 123709622509769) (lf 123709622509769)) (lf 3326247)) (node (node (lf 1543675913) (lf 7822284280641524072506) (lf 1543675913) (lf 1543675913)) (node (lf 117111478853827) (lf 6272586616372495335436) (lf 117111478853827) (lf 117111478853827)) (node (lf 1153045214564942040) (lf 972888582535184458) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3408225)) (node (node (lf 6510092321) (lf 136352864600136) (lf 6510092321) (lf 6510092321)) (node (lf 59928551710789) (lf 891794094777696276) (lf 59928551710789) (lf 59928551710789)) (lf 1941709) (lf 1080958476085461003))) (node (node (node (lf 1155205) (lf 837755299309240348) (lf 1155205) (lf 1155205)) (node (lf 35737416605737) (lf 792714906532446228) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106488855) (lf 84667764310042) (lf 48934106488855) (lf 48934106488855)) (lf 17249018097)) (node (node (lf 1433759) (lf 16643981352) (lf 1433759) (lf 1433759)) (node (lf 35738356244511) (lf 909828288926007304) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608357357961242) (lf 1071957877524906022) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211583)) (node (node (lf 85232590957989897410068490) (lf 9150666026733141884986) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98531217821735768226848774) (lf 1071933684510359564) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1603345246266892356) (lf 972881979022901310) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3408241)) (node (node (lf 1368103) (lf 9150593979034708475980) (lf 1368103) (lf 1368103)) (node (lf 990904631520952460) (lf 855785094202769428) (lf 990904631520952460) (lf 990904631520952460)) (lf 16040911023) (lf 1008916276754251848))) (node (node (node (lf 4899282953) (lf 8486421093999130017820) (lf 4899282953) (lf 4899282953)) (node (lf 864788446912544912) (lf 5682263782215928414216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 118211661586583) (lf 8781650062872800903194) (lf 118211661586583) (lf 118211661586583)) (lf 3227913)) (node (node (lf 11879456909) (lf 7822338316140471222316) (lf 11879456909) (lf 11879456909)) (node (lf 1441187618913386528) (lf 8191246156226359771144) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101305037) (lf 909820588586516522) (lf 15101305037) (lf 15101305037)) (lf 3260743)) (node (node (lf 85837127663781805736280076) (lf 963875879414054976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 48933166964805) (lf 101164465651724) (lf 48933166964805) (lf 48933166964805)) (node (lf 127008828350631) (lf 1071975465952673872) (lf 127008828350631) (lf 127008828350631)) (lf 3375485)) (node (node (lf 10994520702000933650442) (lf 1008922871206723668) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893198023) (lf 909808493958610964) (lf 13893198023) (lf 13893198023)) (lf 974931) (lf 14362435670)))) (node (node (node (node (lf 548899) (lf 16107233392) (lf 548899) (lf 548899)) (node (lf 15906250925) (lf 1117010363385938006) (lf 15906250925) (lf 15906250925)) (node (lf 6107619411) (lf 7453250300183650320406) (lf 6107619411) (lf 6107619411)) (lf 2040055)) (node (node (lf 81000834017446539126980612) (lf 10469802012) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135252682408086) (lf 7453160220494521352200) (lf 135252682408086) (lf 135252682408086)) (node (lf 66526963769429) (lf 972881979022753824) (lf 66526963769429) (lf 66526963769429)) (lf 3375389)) (node (node (lf 10537312389) (lf 11543461932) (lf 10537312389) (lf 10537312389)) (node (lf 15235342531) (lf 7969660049559096819724) (lf 15235342531) (lf 15235342531)) (node (lf 1008928926440472734) (lf 891817192172601406) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3473749)) (node (node (lf 6375858207) (lf 7896161336625625464904) (lf 6375858207) (lf 6375858207)) (node (lf 972888033719779464) (lf 675621313334919188) (lf 972888033719779464) (lf 972888033719779464)) (lf 130857723248810) (lf 1116978478555529244))) (node (node (node (lf 7158066364012550996100) (lf 7822194192156302082076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819243183) (lf 136354475212896) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 891795194960723990) (lf 117112149942421) (lf 117112149942421)) (lf 1007675)) (node (node (lf 81605370723245044590002182) (lf 1117009263874179112) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12752216234) (lf 972852292208558088) (lf 12752216234) (lf 12752216234)) (node (lf 136904298930389) (lf 828755801064947750) (lf 136904298930389) (lf 136904298930389)) (lf 3244331)) (node (node (lf 5972877321) (lf 105565599039546) (lf 5972877321) (lf 5972877321)) (node (lf 117111478853765) (lf 7305604284502109274124) (lf 117111478853765) (lf 117111478853765)) (node (lf 140752589652184) (lf 999917876880851032) (lf 140752589652184) (lf 140752589652184)) (lf 3539297)) (node (node (lf 2886000675) (lf 8486457149184428113996) (lf 2886000675) (lf 2886000675)) (node (lf 51132458639373) (lf 999880487445200916) (lf 51132458639373) (lf 51132458639373)) (lf 15906480301) (lf 102263641899066))) (node (node (node (lf 1613957) (lf 7822284264148849655836) (lf 1613957) (lf 1613957)) (node (lf 62126769446953) (lf 111063023394890) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232641372183) (lf 828755800259641370) (lf 52232641372183) (lf 52232641372183)) (lf 17248952513)) (node (node (lf 1187857) (lf 102266124582956) (lf 1187857) (lf 1187857)) (node (lf 12953575611) (lf 1071957875511640072) (lf 12953575611) (lf 12953575611)) (node (lf 1810525) (lf 8191237165519779430438) (lf 1810525) (lf 1810525)) (lf 3408193)) (node (node (lf 6862900449933387776138) (lf 7822338327135587500096) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 118211393167559) (lf 6494019602851450667020) (lf 118211393167559) (lf 118211393167559)) (node (lf 13208400242012121219142) (lf 7969885260326791331908) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359091)) (node (node (lf 10847144907794593103878) (lf 13691027532) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062970472097415308) (lf 7231979442191768993812) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1657386792662171728) (lf 954875280248963148))) (node (node (node (lf 900799099506311300) (lf 7896161312436369653788) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1080969475564880016) (lf 828743704423596040) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9076798002144061571270) (lf 909820588183601184) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293453)) (node (node (lf 1543675923) (lf 918828888695078956) (lf 1543675923) (lf 1543675923)) (node (lf 141300197695665) (lf 8781559980984648679432) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832738461) (lf 909828291610361904) (lf 14832738461) (lf 14832738461)) (lf 3162443)) (node (node (lf 121506572230797) (lf 105559827890240) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933166964745) (lf 7453376395475658784780) (lf 48933166964745) (lf 48933166964745)) (lf 16712081639) (lf 3473789)) (node (node (lf 12550774955) (lf 1008922871475208276) (lf 12550774955) (lf 12550774955)) (node (lf 16040714439) (lf 972858889278717972) (lf 16040714439) (lf 16040714439)) (lf 811091) (lf 1106010)))) (node (node (node (node (lf 1204357) (lf 16644104312) (lf 1204357) (lf 1204357)) (node (lf 3288719403) (lf 131955757547606) (lf 3288719403) (lf 3288719403)) (node (lf 14430134467) (lf 882806692101259286) (lf 14430134467) (lf 14430134467)) (lf 2039929)) (node (node (lf 112711552868493) (lf 954857684640038952) (lf 112711552868493) (lf 112711552868493)) (node (lf 2039993) (lf 693629111553441800) (lf 2039993) (lf 2039993)) (node (lf 8120901717) (lf 972885277557686304) (lf 8120901717) (lf 8120901717)) (lf 3522845)) (node (node (lf 954848892909928580) (lf 1080958476085919788) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1613893) (lf 675616912067182604) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 891820490707484740) (lf 53332690018337) (lf 53332690018337)) (lf 3391835)) (node (node (lf 12819095703) (lf 8265105225299742343240) (lf 12819095703) (lf 12819095703)) (node (lf 12175256455500821782538) (lf 7231817312605183361044) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 1941613) (lf 102258474024971))) (node (node (node (lf 1409392645) (lf 8486276978811053899804) (lf 1409392645) (lf 1409392645)) (node (lf 16040452267) (lf 16643981412) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 8191264178321450680342) (lf 121510330671253) (lf 121510330671253)) (lf 893021)) (node (node (lf 1433745) (lf 123151745499176) (lf 1433745) (lf 1433745)) (node (lf 4362575931) (lf 7453232278088559411208) (lf 4362575931) (lf 4362575931)) (node (lf 1117015867454570708) (lf 7453277330577507614758) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3391789)) (node (node (lf 5972959241) (lf 8486457139288823463994) (lf 5972959241) (lf 5972959241)) (node (lf 918844288368394372) (lf 765688905285763084) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892579) (lf 882809985938522174) (lf 1892579) (lf 1892579)) (lf 3457381)) (node (node (lf 1400995) (lf 8855401037858544992332) (lf 1400995) (lf 1400995)) (node (lf 100344827939107644646129676) (lf 7453232284685629177876) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 13503521126143398363182) (lf 900825487650652224))) (node (node (node (lf 319495) (lf 864776897073512476) (lf 319495) (lf 319495)) (node (lf 91882494649641645491159056) (lf 107760394567748) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122610110881991) (lf 7453277323980437848090) (lf 122610110881991) (lf 122610110881991)) (lf 3195139)) (node (node (lf 5435957261) (lf 864785692495446060) (lf 5435957261) (lf 5435957261)) (node (lf 864796144299262110) (lf 7305793433487435923464) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6241869853) (lf 8191264187117543702566) (lf 6241869853) (lf 6241869853)) (lf 3522881)) (node (node (lf 837756402512576650) (lf 112163071557696) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 127008023109831) (lf 8191120057635816423436) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577847527) (lf 909835981749305414) (lf 16577847527) (lf 16577847527)) (lf 3408249)) (node (node (lf 26940786663433) (lf 131955086458956) (lf 26940786663433) (lf 26940786663433)) (node (lf 6376005711) (lf 7969849205141493235732) (lf 6376005711) (lf 6376005711)) (lf 132507192107185) (lf 1035944471588290644))) (node (node (node (lf 106507) (lf 116558702215196) (lf 106507) (lf 106507)) (node (lf 12819308711) (lf 7453151213295266594824) (lf 12819308711) (lf 12819308711)) (node (lf 9076798002144061472918) (lf 972874282441244704) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244303)) (node (node (lf 10403094675) (lf 7896161321232462676012) (lf 10403094675) (lf 10403094675)) (node (lf 140750441873584) (lf 5534689831825006821388) (lf 140750441873584) (lf 140750441873584)) (node (lf 53332690034767) (lf 7305766433879904206896) (lf 53332690034767) (lf 53332690034767)) (lf 3342667)) (node (node (lf 990878240020267148) (lf 8486511185782886891584) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933703852041) (lf 8191264172823892541452) (lf 48933703852041) (lf 48933703852041)) (lf 16644964582) (lf 9060024331)) (node (node (lf 12550758563) (lf 1117009263874310228) (lf 12550758563) (lf 12550758563)) (node (lf 62127843418185) (lf 7969687076654419230742) (lf 62127843418185) (lf 62127843418185)) (lf 2023651) (lf 15033491552))))))
set_option maxRecDepth 524288 in
private def p25135 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2341d340af810e02ba056c0870159077603381dc8403022c1004d8d811636321b1c06906c502ae04380aa8153021c054412b80ca04aa03bc06300ed35ee0448d7a82b302240ac41578112055a0aec08902b90d96034836486cf01a41b3436180d20d826d9c3131b6536760248d9c9d2b04e45ed827b1a313a461118ab31d2229a2677cac318ee04e46778bc29d27151401b4cef84f6339a360c7550d8133b66268139174609ec6324ceb8cb2360203ccb5b18ee039c62c808100be2f0c01f8079071a0e4c6778ced19d60f741da86ac9d230374102816500093a3e07a80fd1d121aee35d816502c62c4a35dcb4902ce2ec2002c083055607bc35d872b0cee3a2400280929d13020c0c782ab1d120532746c6591b053a2e040806300f20e441c58cef19d633b41da804107ba1ab272dc27b1761394e2db83cc985730ac0998c928d17020474545038a06049434586d305a9140e2818e5b05a90da603483688d6b394c35a4e8b829e3a2634981ee9c7f16c410d46939c7e1a4a369c72b0da51bfe36a86fe9d0f00cc1a14e85837a090c73fc0671cfd3a0e0de81cc9c4f389c0f7468180c6012403b40b78d0202da03ac04500c601d26f9c0bd019237ca6e3c0491b8d1a96352809680f7012c03d4e4d84723932740c5d5081139fe2b181dc9cfb1ba4336466580b602143328e6a9bf3089c6fc46f98eda1be273dc08b0466035273cc0ef01a919ee02d80b70cf61dac3368071000e37fa73bc26b01a939d625785369ce7019c11a80d49ce30dec2034e6f818209da735c3db00b60c1c7354e6d80b639ae1ba834c8cff19fc05b4e698e0e1022733c6a5012519fe33f866f00e11a1634280b69ccb10f42624d978a42365a456c25104a622b2731c67b016d37fe6ff81d29cb7396c05b4e618236111a363c66f0d8d397e172825e9cbb14842064e5b8d021b463a486d09c13006405b8e090cbd396607e827c9caf1cac35d4e5580ca0684231812a9ca71db436782d48dcf1d6c3734e51871e0cf2379c6d50de5393e1788e4d8bc609da352c6a5016d19f633e80b69c170aac05b8e0b0299365e05b840d1b2e19ea725ce3505dd3926077826e9c8f136420b84fd099d391627e8a309c87078435887649c830b1412782ee8d9b1dcc3664e3f8e921ae271ec24105bd38ee38786d50cf138e635d872b0ced38de077821504dd387604380ef042a387271ac7610db1198e331870e9c67188c718c6450ebe1dcc3b846b18eaa1ac2717c0bd01923852312c6070826127c26d86248cd719ac38c4e2d8e62149a38fc7730e3d38ae12b82e68ec31d8c3b046838d0602da389c7730e2538a61fc85149beb02f40618df49c4f02dc70486b49c4b0a7416f4e2380923712710c1b70aa6075a354c75b0d5119be3ad866e9c3f17542e0407581da01d2343c05d016e1a1c09246cb8efa1b2a339c76d0ce5363e2fe86451b1e1d5a701c54b0bfa380c39c4e1d809e02a270dc6a71c271db435a46ad830a059405b80950d4b19ec3b586708ccb1bcc331c0b70cca1a1232ec6a50d5a1974331866d0de2384a70cc67f016d384e70980709c2f02dc1a6867f0ddb1d6c3764e15808e01d2343c6870eb619fa364c6630d91384e004834c9c231d243494e059c0a1a92707c241053138363b586a48d231db434846e98ed61ba2705c6911c131db433e415b8112056a703c0bd04dd1a2634487490d5538163b5866c9c071df43ab4e018cc61ab26ffc6ad016e198c3414dfd803e00c40e64dfb872237c20afc08902bd37e60db81d082bf040c0af4df7816e1b143b5867a9beb01340544df3809201d26f8c06300f11d4e0338241037a0772334c6690ea537be044815e9bdb034416f4deb866637a627984409bcf12b431941c5838a1812312c42f0e321894335c66b0ecd379627281a90a4d027604e83d69bc7183c3104de1829205b2333c7610cce1b641734ddf8c2e0a7c31942a18c2e194c15086329bbb190c1744ddb9b6a00da6ecc257123d375e0df804f0399374e20c84ad1ba5375620c84f51ba7046c22147598eb217f238ec69b0e2b1d8c38a46978e3a1df434b468f8cd61a3a388c7111ba31df438e4dcf84da099406a45dd8bba19326e6c23d0401096632287750cce1cf42a541ad84b206b417747318ec21d8c39844878c16121c208842c9b9706fc15e4dc988e211ac0844dc780c603c403a4dc580c60e5403c447f862611fa6e1c6510caa161a000c007000208840e9825b0d4a1dac3624dc1817a030428a4dbf86c636f62ad85650c0936ee06380cd006d36e6304854f1b6f191439e87630ee936d60e086049b6701a41f783609b6318542874daf8c6213126d6c3f901a936ae08084229b5313bc1e94da780c601d2393c76b0e4d369607e811e9b4713bc1eb4da18b6e19326cfc5870b02184c3024d9d80c603c403b4d9b80c60e4c03b4d99880e1ba46cbc76b0e0d144e11c85d088ff02341f783a688f311fc30084788a1f144c068850e9b2b191417387710ee61b5a6c9c4f70c993646322871d1b1f1df43b74d8d838608026c5c6070c46152c6c4c75f0e771dcc39d4d878412361632286c10eaa1dda6c1c5b71b0313bc3264d7f8c0206640cd82969afb181c30884930c4935ee08381589af3106c20e80369aef169412985da9aeb136431a84fd082e13326b9c2530b4a0822310c6070c41) (q (ReplayFast.packedGroup 6 0x20c02f80f90cee06140b28c4d0d061de401c8041159e348469683dd1a4e0e1c6f8400581f2319407c8b6d0cee0614073808315e6088402f80f9000a01d456781df027204fc0998d2f17a6308c0cf80fd025639542338d311bf21a4c693414d87ea0d8207cc00501f205346718c7b07222ba4563439184f62d8c65f822718be31ec024808100be2f2401f813b1be2343c1c8838b1a1a341c68583b507ba1ab257ac1a30a311de601d80d90ef1053607c800515e62bd40a6822118b22ce40db8ba301ce05a401f8c1a829b05345e18133182d2f0e11081b7178600ec6264bc3827209ec5894ac38ba616020a6c0e70442017c0a68b5b15862f0c60bc281182d2f0e0968135178633c40238e8a96fb0ed404a414d98ee00e40a68e8919aa01046f88281072630c20a6cc77025a053409a803916fa01046f88e230726356263bc1b7044231345348c7719ab0a045934c77844206dc626813516fb388c5be4c69872637c2626c0e702ca306e102877895eb313433b8c7695e731546348cba81f3001403a80f9158e31ec574c1330502306a367c56106d103e603a80f915861b3c09c8c7688c302fc05e82de81f339a40db8075000a118405f80bd19aa077c5508ab301f2053613d8a7e81f3061410f816301f205341528e248d4300d419f44619cd206dc02f821f010601d4043800519aa077c5508af1009e19dc0c280eb15d21bdc34186a11cae07ac101824f04a202a40568161075206cc6c7851b0a4614841b58af315ea18c426284c308321184748cdb50399335603a8e9119aa2a8409c8ba384f62e8a66ace91000a335413d813902660a045ca4e918cee3132734cc6918a9363e37b8e6899ab0014634867704f6363a57bc2450ba12ba61ec83df07ba0f8457a8ae915ee068c0348cd48b831a0c39585c09b1f363c0768a7f025a3a261408a969ce31a840d94d8f836e087c6c781b7043e1adc736c6a903a1363e0f58203009e363c0544e6386160da272dc2bd05bd37fe15282de99b311bc3b846778cee3222349ce0119b119de00286771cb604bc6058281191105360a6869303dd19de63481b7043e37fc5a4820501ba19da72fc27b159d39760248da69c730f746504e1586060d3233bc1eb1cae19dc70a827b191138565a486bb1c2a2ec2710c6df0c89385601f80929bff01d45594dbf8b421cd26c7c0ad09ee05ea6b9c5af0c9934f66db854899b30fa43414cd5848a0352634c00518e6335455f8c69198d335666380e7030a087c03a8b53040a01246f88cdb0502305402e813519ba0e441c58cd519b201041da83dd0d4931a6099828118291dee72b81ea8ef3024c71c81ea8d73168c6c746ab8c8a1b7c174431186220c3c30241ed83221bda002c1ed000a1de2169c0471b4d01e60b3876c800b1aac0f6800519ce31dc03c8ac302721b3a03cc22100c6012413d8078800b07b411086ab036e1dec35c86d1000a0b4c6344d19871a1a02002c1ed036e0884355877b0d6e1aa40e881df1cae19dc35c86d11a7a00146448d731a3134f67488ada800b36fc06e8205000a324c0b28049012637c402083931a79001606e8205000a09ec35d4dbf96922dc46b9c2e51d2d1dee0f5877b040a2ce2680c77702551df6233838906cd1dee0f781eb055608145b846ab83da1aac3bccd0118be063c67186b5855608a40db86b48d5701d43558cee8b0b18c42c246cf84f62f0a355c1ed00ea1aac56d8e9519251aae0db82210d56077c5598aa105ca0aac74b81ef1c261b3a355c1b7044237e435386ab1c261b440f782ab05a73134172818905a51dde30e82948d6b1ad40f7476d81f21db20f6cc5519a232ec65f82ab0452063c3bb8b53040a1ad40f6477780ea2afc6398139177e09ec6634503832e140a002c22900091a9603f86a48ee7017c6ff46ad81b61ab23b8c0691b7d19961f186648cbb018432e476d84523a223b5c0e51ce11d8e1ef8e5c8eb7088c72f475980c238823aac3dd1cd901c602d807089ab18d426a44d18c6a1342266c63509991536304854c829b02040a641d180be074204bc07f012d07ae04181ea829f02040a7434d80c20d32049c07f01250e76042839c869701841a5435180c20d421a7c061069d075602f81d483af017c0eb41d380be074a092c05d02490e6e042839a873f02141cf409580fe025204cc07f013110ce30584328863182c218442f8c1610ba0f7c08303dd0e8604283a08c47181c31144d38c6a134a267c635099d0ace31b82b2856318dc15842af8c6e0aba313c6070c4d10b6305842c83db020c0f6474d858a35ca2a7c6090a9d152630485488a9718242a5474b80ca38523a4c7630eb11cf63b1873c8e6b1dcc3b846bf8ee61afa34cc7730d3100663ad80188def1dac73146e18ed61bda36fc6e10dbd1b0e37086c28d671b84359469f8dc21a7a399c7350e651c6639a87188deb1cd437a469d8e6a1a723a2c7550e891c163aa87048e7f1d5439f45fd8efa17f236ac6d50e991cb636a872c8e1f1b54387472b8e561d2a394c7490e511a8e3a486a28cbf1db432f46e58eda1b92322c77b0c891dd63bc86448ee31dc4322476f8ede19123abc7770c8919863ba86448bfb1d5c2fe40198cc2006232fc65f00313a5e155818f04520b426fcc05f1bf1391e31a8e469ba713d46e94de78c2a379a6e6c08b1b99366e02b8d9a874f) (ReplayFast.packedGroup 6 0xda274ec51d0a0d2dc61d583b516e13a6e0cd82b502ad3a6627783c50c990d9e1fb83669d2b08cc74a4e978406073274ac20f1d2706fc1004e8f806635b46bc811e9d1716846a14e898a9e36243114e7d80ae1ab273cc3ad07562c3a73bc2c504a63652736c5d91cd319a43b24e5f962e04dc57f4e398b3a16bc1d34e3589960e6a35ec6d50d7938c639987749c07022c11e80d49bf311fc6d6c5af0b2d366e02b80369adb15046b5c61b0c09358e04f821a9ac3034c06081dd004201da66dc3ef19b5357e5cc8b9b08be2e4a6acc2b51b9909e607780ac84e309e405f82709a9b0b5c15b4d4b89ee029c0c0492f87f2144a425c84b058e24ba6a1c53b0a9534c62088485085d34be29d8e029a4f194c3264d0789da1932677c4ed14b533b6276844099cf03fc0ab4cdf8666112266ec5ad0c99336e1898362868b193c326433b8676008c1a24cd58eae19a42ed4cd18e321dd265fc6510c9932b626c852699571c4c39d85490bee10b2654c61d0901329e30e8296888b10642224ca18cb214ba649c6550a6d322620c844298ef07dc15e4c73987a10ba62ac65905f530fe34e8774987b1c643b38620986b1c542174c2b847a0b7a611c6e50e11306e32b864c982b06bc29443bd8802168c1de4c0b863e15225fac119088d2dde2728b7697e7125c216831f07ad2fc61318e7694b3136c52c4bdb9c6a0ba25e9c25304152f0e0fb8596977f38c43104bb18e0a1c8a5cac1f7056d2e06042807f08020ef25bbc08100fe2afe1638aa1835605ba52ece470e421d843104a5b8cb2193252cc41309a5295e043817c87070c2c1c183608edb19cc375474981ca03640718b648d770d3473e807085a3088c17282d08d7314fc2ca46b584460b9434186d305a11a2e27881808ad72e042a98b768aab011405545358b6e0f52298c0c10a7e2bda264c5350c9214c2263c0f11b350536185847102990c2606f8041076a025a03cc049072a01da002c00500f2371c677407980f236b43b640798eda33b43b686bb00f20012156c1a30a2d0a9e2a38e9280f3089c0db805f0106132411b8079017a060c0cf81a3055a04cc6118aa1054d0ab611b808317623224153c68305e22efa03cc4c900f2089c0db805f010615ac35a80fd050204ac6988c891a5a296452b868b051e112c22e818b07be148423386050d06386437b80b71a4e14e472b86ed0e0e1ca41ba834f0aaa0d2c0f785050ec6101c18482ad054e131c35c46b5846e089c0db805f0106335435a81331876308c5508c3f05e21a0c37b8cbf1cae1c1c03781eb0ec6080c2e982708d6b08dc11381b700be020c5d88c890d060bc4683456b899201e42b580fd05023954345cc89027e34ba2b5c4c9046e089c0db805f010633542b586831cae07bc15286b502661a2c61146b5836e089c041805f0d06395c0f782a5046e3224345c2f105bd15ae11b8abf0266308c1788e5a899301e411381b700be020c60d84c9019e02f42b581a10d6a35246498d4d07be148434186f71c02395c38381eb040637e403782730ba610322b8c57107be0fa46af45719ada0f746b1456b98361ad461545038ad615c430244c99836089c0db805f0106091c28180fd0256112c30e868b0d6a35246498a5b14ba353409f83df0a42352c34186f7016e11742338e011cae1c1c39486051a86075c0f785050a720dd43ac8555055a13243a4840d080e1d442d185d88d17306c72a84710d163894649813f1a951a2e673813f1ad60f746b045039836089c0db805f010630ac1558e25172a2a8407d81330d16140c6554b95836e30ac60d805f1c4a0f6455f813f026630f461d83dd17292afe1ec8ca718160f7409b8ca1157e32a25cacc35157f117c28c407980be06dc1138bd3172a0a045ca8c1b1786389403c81a1157e04e45d8cca707be32aa03cc3d9172a01945d8813900f2329c5a483e1010e03bc656823901a92ec61ec8b9500ca2ec45f78abf027e0f845f88bf51caa08e40158e791d1d2f4e5e9813919112afe55f8bee97872f6c09c8c92972b2f0c605813917292f0e097813317612efe72b8c76957f0f7c5f94aa198760f7c61f476d8d7606dc5e18aa11cbe1db254bc4f50c991db65598a7f1ab204b454b876c8d77001462a8bc3157e016c63980e1027204fc0998cc7177e337460a80fd050239546688cdf0d760f7c66d4e0b85120c5e18b83150c091aee63981851c4a004c70581611c3a1aea713c6f30695382e04182291c15389604182290556389a702c4ef079937fe70281d29b5b03940708ca695b713d40be42f785ee19323b6cadb0eda29fa6acca7f02c62aca687c2730cae0bea686c3f506d1342e1c283629a0f395c6ff81ee99ef0f7c37b4ce380ca067c06a46bb8d7609ec6718b6c99e3179c3264acf8b5e166a54bca9705022b3a63bcc7704dd339e71c8ca699c705946444cd5830a06346054cbf844e06dc041805f18f739b470c4c77840607aa62fc4d90cc1316611c85e304e531361f08d8e9837063c0c28c92982f16cc3264bc989e619325e1cdc7000908160d1820497471744579c53f0b352ba625584191bd52b1e29184068ef30c0c1a540f98b920352002c0f919ee03e40028ce68d5b0c441a0469389ce191233bc3f915ed0e461478604840b09146d640398b5a166a002c0f918ca2bcc0db8221000a08140f58e5701ba))) (q (ReplayFast.packedGroup 6 0x29cc00a825b14f12a1e0db877294f30ddc1ba827b1a6529ce00a825b14d601a4539837f04f634a2539c06904f634aa535c25b002a09ec3ae480589de0cf23aec06900c62b34569837315a114b62da864c84b71d7400a806304b609ec56a4459819602ec13b425b802a096c3ae880506d614ac2968a6b06da018c014801b14e611645654a738c9a18c42d6858694d71d74031801504f62b42524caf1076229aa402c75d100a0052523c4db1d792016031806904f62b323aec06900ca1d741bd8371186e04cc651478186d63caa3aec01506d601a4014801b0eba11647968d228ebb09ec00a45fd99360dd464e4459887a0d0212dc25b0ffd114e1b58586802b0054031806914fa01945c98133175d0d261b581b98052006c19f4015802a0dd40328f1b1765005679181b904b6112c031836b002a3b2c55c401580c60dac54083dd0692114c00a85510b0500563c0801488a7018c0748a70869301940318a6d030e29c200ac06314ee1ce40328a6d00b200520dcc06300ce29cc0328a6d14ee033402c8a71026a2a0479783dd06da03a43f5834908a611640dc87390bfa01fc0428a611e1e29fa39cc06300ce29cc06580bb045e08b41108a8714f2393c53a45fd830e1a0c0ddce0103ad06e60318a8314ee18c4524806714e6291c0dd81b90e721d742a68621100906e60dd81b90bf9005670c86ed06a200543434c1f95060dcc5404ab995023cac797425b80c6146c1fe825b1502146c13d83fd04b62ae25a3c6030bfe11f259bc5e50b0d2bee110805918f5096e12d827b15f52bf60348be884b70ff40348be907fa0dac791806700ca0164014801b004e0dc41bb8b9717822f945fb8afd08720cfc0e68587040616dc2e9864d0bce17845e58bf91766038c0ef822104b60fac0c3877f1bed2bf61b583711e562f9257dc3fd17aa0ff457d83fd1a6601a41fe83771a512bee1b58f2300d2131421e8ac095df307c0998c84958334a4552c3711a4510162028c4b02ce2d1a202c16902c62cda1fec3fd080a0dfc1b58f23019a032426185171e4d0ff6202837b06fe0ff41b58f2300d201945528f251cca30bc0998c9a954b10141bf83fd00ca2a7409c81331abd2a760348065181204bc5d7440587fa018c0348f1f15dd100e2db80a707ad0ff62018817080a0ff41b983751e5217841b584030c8e0334064806700ca018c02c851515f62b0454e8afd045e154c79c8aa5010206347644f39819a032428a8f23098601a40328f391952019c0328f3d8c020a6a79cc025019237bc0348065056a187424086030b2d3ca61b68375019a03240318f290a2a2b9a730c4f51cc13ca61b58f391e523c8c2624f2986e63ca279cc3731e520dac79d8f3894df3cf45388a6102ca29ba79ecf3d14ca059c54f4f3d82d2058c5314f3b8052006c2d9833e9e7310e43264f379e5a2b3279ac4e10a4d1aee00b80070d753cce2d4854e9e6309a417f4f2f80d23cbc1ba837b17c13cbe034806314f729f41b68a7a971b01940318b8c9e5b0dd41bd8d1e9e5700a400d83409c6316847184f299e3e3c9e034806315f60dd46b44f2580d201941ba8c3902663292791c617053e1972790c25705dd1b1e363825a9e3f03340648514951f2b4c09a8a8e971b1a245c68a7700ca018c5d4c12d151d2e36032868900c62aaa344c689026604e45c64689975204bc601412583ae1a240924f1d953204b45404ab980c62b42542c13319191f3e0328063153a2ae40968a848f7f1f3c0d787be9e3704cc09c8b969e33083c1374c2180d201940318c21159a04cc643465d80ce019414c42d183120b420e9c65d03a53c5e0cc8f1588ce04aa781c30306de0d2a022c0451e0537ee0258dfa9e270fdc1b14f118a7e1672787c3c71e1b0c341d346fd873a16fc39586fc9e17132c0a74f09883e3c1e18d86049e0b089c0eb4ce782e6339a781c0ed00ed3c060d78eff97b6189a77ec17d0d1603fc6f74efb80ce077401680d49df31d7c39d85489def1a5c0b74ef588323bce30e86049ddb169c7764ef1808e37c26f5c4b91bd53bbe27885329ddb0c842a44eeb864632aa213c5f7084e1522774c2c90b5602443ab870507813b9e2db80a704353a1e00f8e869dcb16a4162824f04192bce046808b15e53b8e59485809dc32af4661837119891d4639e87509bff37fc0384ebb89d2043c75d4edf89de19646b94edd821610ba76dc3ff0bad2ca62598eb6964b3b6c59483ab16493b6e1d683b1186538c671885269db312c475b4ed78e3210b276ac4f707a53b4e2cd859d0b5a1742768c087011638fa767c4b508813b36043808b04d22eaa56dc08701122b6a761c08701123b0a765c4ed09523222764c5c30e561a0a763c01d03993b16046808707a538ce3038e329d8713c40be4ec1803a3afe01681cc9d7b104c2174ebb8822122c2174eb98056007408f4eaf8c9605f2623c5590c092eae2da821a9747086c06280b904ed2d0e5d1859896672ccc7578bab02ce2d0a599cb33188d3ade30a8632967705a40b18b3a9d6b19a43ab4c35986a1982759ccd108593ac630386210ebe2e7639d87350be6152a599cb9d02d22cca757c16302ca2c32756c23b03860772755c2351d4d3aa6041821f0d053a9e0de81dc9a170c2c6854ea58aa60d3a751c08507ca1bda750c22d032e386206ec0dd01ce299274fc46f062a) (q (ReplayFast.packedGroup 6 0x8f40cd82de95632ac41774f018b423af277ec0311bdd3be620f80369c97392c3104bf389ee1d7c3898bf29dd310c476cc7190e8136466c88a589d9f066408181589d7b1cd4752c75f0c4d11de30a84b308ed3a8601b8e9d88421812388c41314b21c442164e9b8842049c6544e9999561d7a74bc10f0c49399632a85329c9f374452c47318e62189a71cc05707ad389619a83d69c1316843224cd584ae33526fbc75f0c411e1600a87849bc31c740b64daf976a2fdc2908bfa9b1b13c477e4d5f89d63ba2698c4a51e01347e0c78e2499e3017c7504c9d87be3a72332c0e50cc92a7e1618a9e8cbf017c32f419183223c2a64dc3eb1d492df606f8b7c9703168c5c0476381d21d8a3adc0e70eb51d661158758989713b47674c2380ae2aca535c3db14d5307e0ce878081b706740ac403f807e036a201c4f708052fe632b8f3097db040c78b4beb89c234c25f4c19d1009114e2ae845297cf194476c4be1847636320e9c55303a52f562fb84d297a30fd422f83828a4b10042924bcb856a0bf2335c66b1af92f1e25a852e97831d843114bbd8e7a152a5cbc4ab08812cde2d48d4295fb1bdc008834a95f738e42cb46bb8bb639a431341d38d76074a578c3f903461452566c1b71e09212e42582bf0586215a42cc2bf05862162560c4ed0885280e30e861b06c92766501832513b1155607685549577011c6d24ab3841e2a9e0df81cc953f137c6f04a9d8a8600da54cc6570bd129ae18283ab073527ee2b08f12900b041c6f7478187e2145237ec5af0a8a0e942ca46e584de16d413b46a589e2198e32a852c88a717fc30181c5046a07721fec379076a010406f83dd06060ff478186eb0dda1b9438583270932101a1fec379076a010406f848b091e0c9c611840681f7020407d818d1c110f4e245848f092627ea091c30307ba0ed402083090d4a19d409186ed06950f2e078807887931a046f880c1078f008c1b041b98b4e1522065c60f0a763be431140298b4e362a00ac06514d600a400a80cb06ee0dd462040cb80ca018c54d8373153100560328063005229ac00a8a8b06ea01946064015802a04e406540f789ee0602065c063005201940658a9907fa1ffa065c029079229ac1b580cb0c6203dc535802901960dac4028dc30c99032e032866306e20dd4619402994d601a401480cb06e206e42fe433d89e6111a065c029002a04b40654029802a04b400a802906790f1626d841308590cf6031812f156906e60968014817716842eb4029802a04b453583dd06ea0dac54e83c900ce018c0148aa714ca18c419e80bb155208840dc83a9078e0f2c55983070b06161c32685510ba6178437e8aba81ef3cec2c34029953a0f243c0802901ed0d26318858681ef10e43188349011e0dac1e98f3b08a500a654e801514d60f243c0843906d603dc0858ac10052037c047807f07ba0dd41b5806700ca018c012801b004e193431784c308962a9c0c080bb155208840e6861d04361a1c14d818d1d362a7a014c02900360f1419f4ac180520dac00d833f06d6370c74c46678cce189a54ec015025e2a7255cc51508f12a7654e813100292ac639986dc953b018c00a812d156d0f2600a810b17190cf6014801b07920cf253fc253058a0bba535c01514d629fc0858a9c94ff005409c8a6a87fb146c1fe433d88720cf2049c67301250ff629083fc81b705a406d465f810606dc32f40db81b6025253ec61d05352016014801b09da2012535c06300d200540328a95025a2ac239cc4f30832111a065c06900c601665578ab506da2ac200ac059002a01a403180cb159a2b2c1b68ad08cc701940318a9304b70db454c40cb802a016413d80631e5e2a0202cc25b06f60164065827b15f9032e12d837b0195096e02c801500d2347c13d8be081b31d9431340cb802a01a4560405986ea0dc400a8be506ea0dc400a827b1a4500561b5802900360cfc535827b0e72018c540825b14d618c400a8a7d0e72016406c8457032a13bc1f4836b00ce02ec3318b15078e2f045e580cb17dd198e1b583e9075213bc06c81950c6202ec53f8bca81772cdc05d40d980ca2e5a02cc73914fa0054032805908ae2e5a02cc739002a29f41f48a6b04b6019c0328663172e2f040ca8059162a0f241e383cb17de02ec5e580cb810a08840ef80e315f6004c34340bb85ee33c422c405986d618c41d4803b01b229fc5e58b3715720bdc0338bc1019602ec02c845904de178c1018bf9045e1a9255cc4391b5d29fe06c803b00ce2f0402c801b004e088474b86a48cc7018c540440b8cc6102a39cca7d06ea29ac12d8631002a0ea41f4836b15722f1c031873900ca29b40ca80cd00b229c4074840b0e0e3a8c37b8a7f00fe3c3c5304ab994fa018c1ba80150a4229c253eca6b04b600540348ab917d229f42908bae94fb01a40318a7d177a18c40328b93032a0f7c072836b00b200a400d8af10d0a1c3c19f83a908162f1e2e98586977b019c0348bbd044208b41178bc717b22fb417885e308b12bc6066806900fe02145888f0f17cd2ae613d8a6a94f301a403286030bfe1202539c4fd0fd529ae12d806900c61e0421e8a7717a20dd45ea475d8c22188212dc25b04f601a43ae8a6b17d60dfc5f44a6b86ee0dd45fb475d80d2018c60f8a7c84b701a43ae825b06ee0dd4699425b9a560dfc694401594d6) (ReplayFast.packedGroup 6 0xc9a5c5c13902662e2a817c0e300e12ede16682e6973714fc5e147cf80ca1f3c8178bb702662e6a817c12f02723042816c4e30e691fae30e87eaa0570e642ca452589c61492814c1491c8d36de6db81b89cd339a431150278b520362812c06700ca17fc14c5023871e111a800c61b0cb92f0e2d88bc29d1f16b48004535814e14d25c0c4e3170138c601a8e8e8247017409146b58c1238c21e8c1890d690f3e1e8864b079d40860248dda9eaf18247ab4b9d8c122e7280fc4dd0cc140760238076a0371cec2a7501984ae36525edcbdb0c451c7626f8413021e10bc38e8a9ea02f06ac2728526a02b353416b820f05f9404e2cb8be10ae9295e0448a56a023021c04683d4a01f049c14c4e5b8112022c06180c51cb60aea546c139025a2a32806c5ff052d15ce2b98604a017104c218411389ea044c01b5009806e055415c5007811237bc06480369f0f18747c35005851218125d4c5cb1fee17a2488c911123529de3448aab175229da801c6350c6e251a800c5c70b2d3a7630c8e9c9fff022404582bc9dfb3bf41004a9b811a2a6a7fec515183e068c15c4ffb82aa04440bf4ff989c214a25ccc0d317313fde11982390b2d3fd60258df09fe706640954d119a2231fa7f8c24f03cd381e0678e06984b0afc46b4bb5826630925ccc0c104dd2df60208b7c8337066c6f74a9b861a00da541ca9b176a2a0c0998b9895373fbc54d8139181d3fbe096812f156d3fb618c83a69fd70a6414a819f02553f861628fe09eef0b147bb4fbb817a3eea7f4c423020209f275ec24103b9354e3038ebc9a0334041494d139966354c1728d129fcf13dc1d283cc941b3ee450689f28227044c0aa817a9fcb0b0416289369fc716ac106499f894a267a7f0c24f040d3e867cf8fa09fbf0a647eec1050c093f6e08880369fb311a422e86049f8f247448b84fd1225309e12181dc950b2b545428c26936313844d84a738ffe29cc3fb4f7d9f8e3df27bdc61d1d3929f627a8d79006e044c2214495892a127c7bd49af95e2145428781a114f912564d78a0b092a28da4cbc499132d3b560538ed49faf0afc1584fd589e232fa7e9c1010c0914d627b85349fa33e5c1d34d1f836e347a7e7c0d5013636327e6c6110c1e286a7e5c5b114b713c452d4f599ea23d627becf7d12d53f1e24f8fc69f93013c0564fc789262582503ca07091628727bec48b12e130ce24f890a985f129c24f899c91ff127c24988fe9337104c26d8f7c893b266c24e848b1341266e4f5849113352a4e6198a9306ea30ba4b7c413082225ba780c6091e013f1627885369efb3df43b74edd8e263b727e1cf9504193f0632a84f10c993efe37c87089f7b15ec51544bb89e2194425d85369f77030428c4fb98826105c4f54fb789ea110a508c49314213ed624689e6953b186430285418a822a727d9cf6f006d3ec602b833f1f5f00d40e640d981b2152a46cc48d11b13eb62558c889f57015c748497992f20b1448a4fa98b660f5a7d3c6bf0dad3e9620f8d6c9c7738ec2034fa39db20f12338c6e10ce1036639f80d89f43289426d89fc9f3f138426c89f49f2f13dc7cb4f9d823609f27cdc0531d053e6616289c29f2f16cc1a24f958d861d0a7c9c49506460f123a8c7510bb52ef65de87209f2300d42114f8f864a0f1452eced90a9d0eee1ff83ba8e23051c38849978946123c4cb48d98c222972104c24f0c8a365436182cb11b208227c6c2570d753e2e16588d983d20ada1a9c25711b10c7620f835306393d0616281af1e8219127c4c2510bb13e1e20f86049f0b10047c1c2510d753e061cc8a589eff0a7c13e4f7d9ba2133a61ec27f056d27be12985d8890f184461e8486938706bc17749b3938626cc4d8c4e309b226c24d9c9b309ba27ba7bdc9fd094226727bcc4a513f93dde12782e68e23136c3884d518e3e134a488c48f12210aee044808b0575267e24984a7133d32660608510992b32546a885231931325628f851d192934462908d109eeb325c6a785211aa53dce6dd80c30a293dc60a384d29447105c26649cf9446137426c89ce9447288c27189c69edf186c2a186049ed3180c3008f689ed73dac26c84e313913db62d984f318353dae4e884dd144920ae26c882a90bb216c26c885c9ed3076c2ba4bbf8c0e2efa7b3c31f088d36266c486209ecb183c4ed4f638c3218127b0c2db056d3d7e7af84e309ca21b27afc9cb09d622327aecf5d13a213ac4494f5d89c6139443a4f5b80ae014c2234f5993ea13744de486989ba21a27abc5a90e693b5e76b87409eab13c47934a0d8822283204ec4f701393d4e2d383251d653d4626d84e713913d3e39e86d89e9b015c1a04f4b864a32aa4e1c4db09ce13844e14f4989de14ba79ccf390e813d1e27387569e8b14ec3078d8a8aaf16e41a385569e87186c14c4f418dbe3902759c60b1d653cfe3078622815f013c0574f0786323c1a4d4c5770afa26a279dc489092e2842550c2d7057126ee02780aa92af21f427589ba90af255c27588568d5706ac35542eb8d3e1b7c0d582c7057a0adc0a382cb15420bac047824704353ce638c84329e6318444b94f2f87e617a2795c3250b4e032a668ccd108653ca66a78d4706da3502793c15905793c9616e82b69e3f0adc0cd81589e2f09142f44f0f8c3215d2785c1a910bd2fd6279833917e93c1600a87d2847b)))) (q (q (ReplayFast.packedGroup 6 0x2c04040818321de2c1402f8b0301d2067c586822d1c321bb40d08b1901a2033c1b58d970ba60e5458b844d21a30d3c64d855121a1439e581813321ce298287cc135160543de05e8680a1eb067c879cb0321e304cc57f50efa18a43bc57f90e7817a439c58150ef95fe43b658190eb82662982874c0d1017a0e2c1e3c3c700ed439e09a8681072a2c5a872c77d1be737cc5304f03889a3c0c28387290ddd0f2e1e5877d962e04fc58143cb960604cc57f8b0b0796034486f813315fe03840c1805b033e2c34118819916020204341872b03422c643be9050a1930e3c864834c8efb15442a9877d1621438e22b834e993b15447554747841e09ca343c3f706d1170e1f88b1881cb0dd407283dd00c23fcc58080811d5615442b1834d16361bb41458b0d0462063c70c435d87b60c141ce423b993a2c52092cb1b0baa0f840758551043a034c225835b06ba2bfc02e8193001a2c1411d8b070b863aa2006c19300ba003470c86870d52004c0eb400d801a003c092435d86ba1d1a870c4711631365e1ef8d96a1bf0f8458a50dd871a15a46b08362a1b7018c07880d4a1b3062411186f6a1af2c041528156a1a7020c1148e189b372c2c1e5c285160906161888d9a80f74334074806107b602141e58b09154601ec3858e190312062c0c38185161a2c6457f8b010206434c8518e55162d434e2ea8b1b1d9e1a2c57843cba1a62c642638e79161e03c407483db0796369c58b801f158e1c2c37683e32066112c57f90d5834204aa869c4c71cf203a41ed8521080e1c2c37683e3089a0f2c58b50d18ba22c6a03dc6ed07c6112c03d8187030a2bfc7f98b0080f72a8c030808507b603a437b8707060e1bb41a685511c4603a41ed8b17158e428c73c85d30baa0e4c03d8b1b219f02fc06085d09547087410f8221044a2c1c5828aa3163543361b68b0f00960dac6f850cb85e22c2a864c303161d431e0728070a18b0a1458546bd845607ac35e85be9e3308cc78c50c384fe2c2a543c083150d430658a90bf845e154c1f580eb0baa074c5308e23162e2c0c85190bd8b861c320e9c0eb045e077c1ba81d2a1770f7458a4dff81d62c52001c003001e37fa06dc187030a2bfc58080f701b5170e39585c2a1730fac2a9834d0de238043ac474784620f841b08363089611c4233855116322c5c0cb85c3193a1ca43a34c478aa60c0c1f583508abf157c62350b7870a27ea6adc09b03012b9685b8ae506ea356a85bc36d06e22be285ac27d2167014c08f50af8b5242ba858c8971402252c38e8a26a15f169c47e50ad893e12944fb50ab88ca116c3024c11981a14746084b8999162aac09b8c02827b04dc09e813f171141161118d8e9207240c82250a988ea1812853c129214b187423d4aef95de2b2a5f2ce7917c92fbe8528bef07622c52852c3b507562c4a851c3dd0a460dcc20650a180460d8a84fc0570685427684c8408a1370eac82790998e121be41ce504f8756413a0b5c16b1dc92ac60d78ab10a4d0f0e1e18bfe936f13a427589b6a12f06ac54f4f6388323d8a84ac6c10415424e046808b007112262088489085d42463ba869d02d9423e209810f085d341e32a8d06a11b12d46494ac1896a2b02845c64914ad42262d88af29e2316dc6c94e77811a022c78848078b42201a641c5a51ced2eae043808b1755307664181331839421e06280c3210d2e8620b84ce880b10145d050879ffe0b7a769c0c7018a02340458ed2a10b1bb41a64cdf8972337a605c40f0bee302c83443458b6a0d124bac88b09ca289242ec85d09ca137c4ba4bcb9796086a841c3f3074d02ae07780aaa10309f40299076a0ff16842ec4f958b5208347ca85489d13168474449f9894a27e2818c043206141f630d829a9e1f3c3c1ad8586a0f716c483cc53f0b2d41de0fb81ff039941d622f8db2a0e73f4c01b4df7852a0a640cf8fdf1dea04aa655ccab1bed1a8601086a0a0e30b14173506f9ef600da3a8c7510a9d41b602d805d00c22a5263ec0e501c231f2820c4f5208141ae76584ed095201542204e8f8a7e3a3a834c4f5088d2e5e20c8b96a0cf171c35c50658c020a520e9c3eb03a5418e0c480e90d0931262798448968b182c2748734966b2cd40b3816316892cd659a816918912e865d08b10a0c3008c03b4e69973e05945d64ba1975e05945d04bb59cd2176a547ca8f027e2ed2143c1dd050e071273fc02f067d07ee2e781fb0b2d2ffe1f88f0c9547070c73f4a8995122a8c0998bfe951304fc09a8a889717007c8304a8d8066056253acb8b151a29d2597c08301022cba830c033067d417e0968b0a9eeb16c47ea488f911e06bc4304c95992a3dd282ec0bf1b4d3fce0818ff286270fbc1898368a0b73a0c82cc29d20af014c13e5055a0aa260c0d48864a0ab06bc0d38892a0a708e47378512958f0dcc563505187da1712363c0e30d8e01c2656c4fd1959413e1ed8408a09b13b432a8bc6886713a40878432a0971684824c6091d6217b42f58258a08f0fc41d350459212126448d4903894a127c481504389e60f5a820cd7908813cbe79785c90b2940fe210847ca07b0a7413e503b85861cd281cc057153540de03282b9020600da740c0eb1d0140d60b981588cff016c33f4f0387d23c0a819c3dd089e3c0a1f1c3e3060e0d2a0e3c201038e165206dc10301b540c6181836f0856) (q (ReplayFast.packedGroup 6 0x38640d982d10102058486b407987ba0db470a407196222c14110806121a20f6406090bf16360fcc1fc8b13163202141838267125e1a0c37b8e191c0219b4376834b089a2c5c038807914c111d62388e5e87db2c0c1cfcb0b050a43c20c8c2210cde1aa40c8421d83be08846ff805b0aa2000c10e86f686a33f6409542438486158c77d42ab861642da00bc01715fe007c1558a61160604d46e28b168557005c879428f9cd62c4a11dcb1507be2c6210ec3e10ac22c6a038c00700e106460ef865f000f001c0e84187830e2c0a0c7c45f1cbd040e1fa83ef1632132c58940f58d4e384c0f740b18e52142200bc017161a0a045854017a18a2c1402f810316020204058818f002e087407a83d907ee0fe41f9868516222c6458986ff09960c1c1d040f5802e04142af8033002e03d410e8103160243145828105051e017c00681910c0a163c1a8419188e6146207ac017043a040c58080810162063c8628b0500be00cc082828f0d0a1bfc11d8e1101ea2c641cf8b13099606441558b070b1e18141d08307162211d4343439f9602017c2c883519a3e2c1a147c28f16320fa41f28b1116261a1c2c690a8851f0a3c85d8b10851f11c4343423b802e08740818b01031e4314582805f0102041405880b704762c6458a83dd07b62c4458984710a060c4a11dc3df1629005e00b821da1a22c5200bcb1b02062c040c790c5160a017c04080b1043a0a3c05b8e190e521bb41cf844b04762c442a98c4719360d44587836b002e1dcc7fa806f14c108ee22581031602063c2388467163208ec58b439f82062c0404080b1031e4314582805f051e1a1437f86830e5600cc1cf8b1907da154c588831306ca2c4c1c28b15099629ac58743ed816241421cfc28f0066343458890c5160a154c02f810316020204058818f0d06380400f8acd160e43045598b08851f040c1f683eb07ce2c645888b131b920c4a10ec61b020a14fc30240b1851e2c6c05885630162087401881dc851f08c458690c30161099e1ba90cd14c102d62b6857281632c141138b07045a2c3413382b5006600ac012801f051e08bc58d80310b1e02c458c8af508423a84239810881632c141138b07045e2c6c2c88b13045a2c3413382b516020a941108b09001a00ac10e828f21b629845818b15016a02c407a85210996064434a86ff0e5a0e841cf8505060e39e42258b110706417e09f8b1684cf2c141108b09001a00ac10e828f045a2c3401280d5044e2c1c0188dcd04ce30aa147cb05044e2c1c1108b09045a2c341178b1b043a003484282df16060bc42c78fdf051e417c57f5085845e2c6c1f98b1307ee2c4418383f91632089c583822d161a02d407a82a5056a2c0426581910d2a1bfc1d05075832e0a045864d9b801a04aa1e3c05b0a3a0f7c86886f70e0e1dac1e38d9aa0c30f845898bef1b360c1484c502f87de16727b7c18b1b2d3da67b48f6ea00b2c340c48b029e070fac2a9834c8cbf077c81743cb8a42062c58883dd072a3c0c58b40e5961e2c4418183dd00c202341b590d1001a0fc432f8b1b1606039403180f121b639cc73d8237160a2c1c58685530312421486940e5811a197c58d8b0316222c3c1b58a61072e03942a883ca81cb0c0c1ee8061069a04cc3798b0b15fe118c0728ff3160a0a04580822f161a0204831465f87e22c44587800d0472436c1cb8b030bc600341f8823921b6298432f813315fe3954082855e8cbf00f418183dd00c243442c88677160e2c340418189045219f40998aff1d56395458280f50cbd37ce08290049b3743445898bef07b6101a115c22b125f062c58143cb8aa60f2a115c08304560fac497806121a21a0c7008eab0eb22c12497c06121a21a0c70086850de60dd42a8875521c6005c57f81d71b35161611581ea871715441c583cb9d562c121c5c5510aa624bc58d400d9be6003458a90c9162203441bd8b0f1a1615841e58b1a801b2c5400683df1632068457f8b0321d62c5400683db16260f7c58c90c91622161458b838b20e9161658a800d07be2c640d090f915fd0f1e1d4847e801b2c0c2c28a61001a2c340cf8aff21922c4405e8135162e0e2c340400d962a4344830858514c22c0c8648b1101a202f40068aff21ca0e2c23383c6801b43bc5828b1521a208b48648b11001a112c8748135162d1616581858501022c040cc90f08b0b43bc58290e70b0919ee38784068b0b432458883cb1636158458a90d120c243bc58281830cf6077c5848b0b0efa178c1c48584a1a303a458150618aa2432458890d114c20e348648b1101a202f48308362a1a315448648b11162a43bc582805f0306034487a90d106c6336c1858b13010a39e43be8d8f0ba643fa87ad0ef160a439e11690f5161943463be90c907122c42864cb1521de2c1402f818301a2033c1ee90e715fe067c0cc81a1161a2c0458c8b03045a02040748e190dda43dc53083751b2e174c8689101089a2c5c8818b1b21f64322881d0f707962982880d0ef160a439c57f819f161a08b40c181991602020458a8b0301d2068458c805f21ee29841ba8d970ba6439487fc349161543ee2a885d0a1a343bc58290e715fe067c586822d030606645808081162a2c0c07481a11632017c87b8a6106ea365c2e983dd1c321bb406880cf21a143de87d90f6a1fb0db43bc50fb962a0f748738aff0332) (ReplayFast.packedGroup 6 0x380c06a8361161a08fc09240138d5201ec530805b01b637fc0388261160a08840038b1107de2c4c042867d0d22077c1fa8b191d461b1458a83f71636175412f82e102962c1c0068191161a30ac15282b503a22c040098103029d064606d8261160a08846ff807b14c2016c0038b1107de2c4c0ef83f516323a8c3628b1507ee2c6c2ea875b1605052e58a8071000e2c4406d8261160a088403d8a6103be37fc02d8083150e3aa470c85510e5619bc0598b0f061603ec7898e1f163503ee03d8a6101b60984582836b032102ce01e837b218d01c603d8a6100e2397c11d800716222f4422f8b0f162a01ec530803d0166001c58880db04c22c140ef83db06f6431c589866d043a0c4a038c0071622005c006812b08e208ea003cb15068e036c1308b05044201ec53081df1bfe00340e9807106ea0f7458d80fb160e022c11f80d500ca2bfc0c3877f00b6386433f86a9000d03ee1308b0500f6298406d81df04420f741ba81d316360d1c03881b701f62c3412281b3030e2bfc6718089011a2c04589830703221adc37d81ef02960e820d9c261160a06dc04183dd00f6298406d822103be37fc02d8c7a81f7098458281b701060f7403d8a6101b608840ef8dff00b631ec1ee807b14c20dd406d8261160a08840ef8017001a064c57f81d10d5e3834336865f001204ac2258e2681b72c2406d80fb160a15a475540fb962a2c2406d8069001a08ac07d83e107b62c6c5898239011a035207dc23303662c1c113808300f6298458a90d1161203ec02d82d11c3108ce0d98b07036e2c2c58480fb0166401411b82f11c9a09dc1378b1b0ba6080c35e422b83662c1c0db822700f629845858b1521a22c2406d80fb00b6034c1ec83f507ee2c6458d822b20ea065457f422b81061a1434186d51cae16fc2c285d3040609ca0d9c07b14c22c2c58a90d11612036c034805b001a39ec1158f1918460fd41f783f70ba60bc45878b1916262c6c5818b0d06f6021411781891b2d036e06d8b1101f601ec530800d162a43441ba83dd03662c4c73586ed0e1608cc583808b1cf639cc582824305ee174c2048c231cf1090e0328aff00f629840c38665045a0a3a119cb1101f601ec5308b1503662c4c73586f11c0208cc5668b04846707a40d980db001a114c121859c83672c4458a83dd00f6298486880db00b600340468e73160a06cc13282f7160e09dc726823716362c34802823285ef003422c8e7a84cb036c006808d1ce62c1458880fb04ca2c6c17b8591160d0bde1ee807b14c2434402d8b0b05e22c3480290d305a31aa4566426587ba01ec53090d100b62c2c1788b03161a06241158b070467434c3548758845708cc3a341b381b600340468e73160a2c440d982691b9e0716013801b039906ce2f18b1b162a17942f3864d00f6298478c8b0704562c641ba83c3161e0c0c85c40db962203ec03d8a6101a60f640d981c501b6393413b8b1b162a174c1328b051d5615e41688b1307e22c641158f19160d0b4603d8a6106ea434473586ed0e16413c2048b0f07520cec21c8b1721462c0a132c20307b2083c58381b70d79036e0e283d901f601ec5308261160a2c0c0708b1501b62c6c1fc83f304ca2c6458986ed010a33c4147d0cb1619036e03d8a61045e2c2c10782f1160e4014115866501b5099603d8a6107e60a3c58a426180f60fb453041c581f6034c62c827316362c542e98b99038a416c58241c580f629841ba83d9045e2c2c1788b03161a06243328b1307e22c6485e87628367034c0e28273173217940d941c5842e034c32685e704ee06ce17b8b0a81f72c5407d8f1921a203ec7268b1b193a2c142a98b110aa206cc66d8b1300f629840e28b0f1a16034c3728598838b0f9c1bd83051586426a0d9c36b193a2c1407d8e4d163608bc006806907120e1458a8b0f038a39ec0d98b071632020c1c541b380f6298458b8551036611d418941b384c22c5207dcc9d160a154400680fb0ba6178c1328b1b162a08bc2a98b1100d206cc1b58389070a2c5c58781c501aa0234130d0610a462c0a0e2c3f507de2c645898085071506ce868800d21be01ec530805b0366336c1fa8b13163202148658b0d032e170207dcc9d160a154407d8c591636154c588858100f629841c4877c81f73274582855100f6298402d800d04c22c5486881c505a22c440348385161e00f41078b070106089c0db838b16320fd406a8089005e02345808369162611c41ed830501f62bfa1c5c385161e0e2458b836b00f6298449783c685a332745828b1504060f741c582d1041e2c1a168cb1921a201ec530805b0106089c0db90cb161a065c3bd8682838b15442c041b380d20354017836281cb07140ee407780ee358485040db8b862c4a03dc07b15fe43e47118b1680f72c542268b0301ca062c58c847108e62c4403d8b1307e2036c78483a681cb11340d98b09098e0f241688b1908e203946ce43c996062c4c03d83c916210b460d98b0905a206cc58484c7161e03c458183cb0d01113600b8d9a879306cc58482d181e234620d9c1b316220e3434083c91be2030423780230ee106ce0d98b0f04cf012c63441b387ba2a8c58190d1002e0db418182671caa2c6429081b284cf0c0c1b68b0307ba2a8c8688b170a4606ce58580611606005c006812b0502112c586834b05ca1bbc37686a30da2))) (q (q (ReplayFast.packedGroup 6 0x67c6878e068337066c0bd49a58106087c70c499f8896267c24789a4873f0b142d4824f073d2bb627383251e720d42575c2c721211c7638e89d50b56248238ec5a90b4e23ea1e9c1a909321c7207dc413029218dc07d8c350a3e0f4a348c5a10d21176e20085da95cb125c5234ae3806e151c77a401d803a39fa570c893092e21fa286c50d214d2b7e09e813b14db04d45364ad785be08dc78b4ac9824e0422561c47f1fda11f255fc61d1c1e329a559c41919d91aae27286aa954729144678257132108b62c98604845308b41148cb68f7f00543df4a8f875e0ecc1dc8b7a950f16b441886870b2929ae2798c1694c3184450749ef8b4a27ba351c5a70d45287e26d908e93f70fa487149f987c23a024f5c5ad1e5d27962728abe86bb0eac1ae49af87ba43f24cdc51b04c924be1088dd6913713cc66f45438b6638120fdc54303f5211e0718c7c906316b483347f780fe2cba3bfc41920d5057e0cc815e8efb00bc718477b80c64082091c36d02451dce1f88ffc8eb70fe44d747598b563e121e8c0e707a11d1e2d38f8e8e8316947c1472d82623fba395c5ad17511276617849c8e5313bc73a43bd89c60ef2381c0531bb50f961f283ab0a4229ac7df876a820713bc081853683a3019404581bf01fa014c01b819f03a204aa37fc2b5017a02fc0cd8efd01fe356a17ac2f50c990df6300829886ef065c76441d383a62b941bb837306de2b8a0e9c1d30dfe0df41bc8aea8dff35541bf8ade83a7074c6ab46fb9e6e34a237ac6551e911bbe2718325092e32aa374c4a50e623792372ce990c4d1b462da8a968d8b0e244fd46bd9c5a1d7235bcb371e9e3902359c1af09323cd2356c60b18691aa632c8fc48d4f39b431146a389ce3d2a121c60b04851a5616390188d230b1c330468589d2043c335c66b0911074e0e98d668cff28b40a4889a8cfb30745644677991e30a40998ad68cdf0b2404884eb1b0a0832120c49f13d9039614b829904820392336cc71182604cc55e465f8b5e364a2efc65305462ca22e5c05d00b6050a2e0c2a7007103ce2e0817d01e6060407f82d7033516fe32b8cdc81e7068c2e083f90302146430e80f300ca019c32f40f38b822bc40798531878e19da079c5bf07f2068c12285c102fa0b7c28c861d0302055404485cb01e619b430240f38a8214c402385df01e519b62e08245034605f404482df02aa06041fc85191f4a1874236866d022e00da336c1db0cbf09ec14c45cb848a068c2e0817d05be0fe428c8181056a055429f859b0b860f5c02a8a9b03b609ec30e829908da157a2e1cfed1ada0e9a2e0c4f115e116fe0d182051d8638a22cec59d10660afc418459d858a0b04423458585920b0c46a45738c1633422b6cae3075a2b82285cb251861141e18b83608a0b0084018811e8a07045c0888540898f01543564475876a0ec46a444738c6e40ea22fc47f072d11661f28e3488a719842f98548889b040477c44398a161322204c5b11a4d0fb66b68fb287b3193c6f343d3858630fc54f43cb81fe05621e4c7030e7a3bb21e3c65519b90f0e6c4854e874301246f8439f9f86152a1c5c5b30caa36021c0c62304ae390a1b4c5c7173503e62e580f886a30c940dc43478be6362a17bc64907ad0bc665381cb024e00da137c1a71dfd0996132826f14490b4631381410d1e1d9a147c5a9049e152c06c87430dbe1acc720813f03cd09be3068611141e183c5158a271f4a17b430f88c105a214fc78785750af20d1c4d184a700de0bc4191828f04dd0bc62a687410dea0e02168c60f14561574513860f1456076c3fd8611141e1fdc2f68ef51ef627d401b849f0396409c48b428f883227d2132c265144909be18f832313ea12a467642658c1e28ac13285c7145909962dc88c10c22283c3078a2b0a7e3bd44fa82651ef6127c31387650cd209842ec825704a225ec48b86590b62193427890b484cb0a744bd88c104ae127c31387650cd21764130c5a1144d090e274824284bf094c8384243821e30d211cc3d30472127c25289e48477127c4fc423987a6284c119c3d3093227aa115c4fd143d0876613859683df033c0ee41d395ca0dec57641d18a8a3e1a0d9ca8f171106461998c48831f104419284e70859061e18f854e829f0b147ab414b8b6207dc2cd4125806e35e419890688207191c1e640fb8c6a182c4cd40db8b6e3b52059c5ff052901ee07f903480e319240c0401781d233da009c5d107e6166a006c3a30b5e1ae2001c00315fe01ec87640038006035c03d8a6100b611342258b15160600343748013027e0e7c5858b17160a0a042338b0d16220624116837515f9004e58a844d07ba0f7c8708b10801f1484283400d8e0e2c0c03d8a611616417c5818b15089a01ec5308017001a119c231863106a22c4458c83750ec6174c003c53f0afd000e0018007030e2bfa003c44d0006001c588807b14c2003c57f8195031e2c62007c007162201ec53084670ef9000e58a807101b60984582822100f629840ef8dff00062c3c01e837b016619fc336800f1c1a0742001c14b160e022c58a8071000e2c4403480db04c22c14110807b14c2077c6ff805b001a0c2c0098e19010a2c4c1f78e0301aa2c3411f80fb0aa20494001836b1b6503ee0038b11010a2c4c1f78d0a8027052c583808b162a001c588806901b6003407d801306c6) (ReplayFast.packedGroup 6 0x1e5453c80668f2b13ec3c581c50ffe1e6c374881e80cf00540338065053a0df47794791821640f2179c2f30c991e2e0e2801500ca018c81e829d0cba187454281b2838b005432c878b038a14b400a85b51a0e009400d84f1023e40f23c5c015053a40042bf47858cb20bfa156c4d708e5059e1b88ca2802b0ab456f8631103e2b7c0b388cb0596120c00a87c30c4e1da436f878505da1f4c3e187a504ae059c2bc88168f0b006c01381cd02ce2b7c24186270eca19a429f87c30f0a059c3d2861b00d2019c2ba85b9102e20243c3c25720fd1e160b385790f09059e1568adf0c621f0c5888583038a059c0d381af0ffe12d4352838b0f161e5c3ca87911e561e1a0b3c2ad15be18c440f8b11002a059c30787f282cf2b7c24187c30f6e2c5477f82ad15be18c4033806505960a6c30e827b0906189c3af871316221f7c3f384bf0716059c2d3880882cf1f5c3ec81670f0d1f9e1568adf0c62160c58886eb16251f7e1568adf0c62019c03282cb053618743008b150b0609ec24186270ebe1c4c1c78b1710061e543f38eb102ce135c22387de962f3d144044b158f86190416387951e8a1e42589cadf019a032458947b79622071456f82ad0c62160c06680c90d4a09ec3db8b1389561efe2888a730f9d1ede1568adf0c62160c0338b11038a1a943ff838f0806120c31387690dbe1d9c39987c3019a01a403284bf0c3a0a6c1658eff1bba190415f852709f629e46548fed02961eda3dcc6490bd11ede3db8f450f711e163e181a70f7e1a943c24b11855a2b7c318857e95bf0ab4032806315be2c3e13d8a8295bf0ab4032806304f62b7c3f44af787ba0d2a542c11b097d1fce3e98579101d1fa60328063027a2a2c0988a708f1f046c1f746ef8b62193233ec635203d14c62d386ee8a2f169c29d8db6855b0ab43f0806300ca145c5428025055a006c5c6811f03663084033866d1e461e3c33e837d204a4004779880f097e154c27885310ced1e3e033806505960a4a28bc025055a006c5c6811f00ca018c0d98f2309f61e3c25f84f11cca145c5c6810b1842019403380630cda0334149865d2002183457b86250cee154c3f9478f89f601a4033806506fa32a228bcf23103d0ab67828f230f860334064806500c606cc5c68c21095612d408d87ff035e300c15687e908ae145c54242ad80ca1ffc0d78c0300c606cc2418c2100ce0334149865d0596183431082ad0ed22a1436f845705d20b1c3c74b0d8caa17a2584c4ed178d232e033806520f91bae276908c89130b04161884287df13d422443198b463b6a0b3c4e9021e12220b1c16302ce05945d941638006058c5a5430987de3fb2023c0470741048e03f8085167102fe15b8dee813335fc1e540779252093c4c74047824609ec0248da7017e3a9c30d80d7018202e40918e2f00ea371c1ca809902420e4c1b581bd00c601dc2bd855d11563a0c30280471af20c6418083091f761322184c2030ac615742a88511047216541098b091a6633e43758d691ae235742ea83088dd7065469c8d2b044a232a184c0790dd61bb4339870b0612413c5bf43eb87d60d3a455cb4706ed048e0de812311552c2e1278257124d27fe304860b13fd2c26041807f010a2d6a55cc61f0471258e25a84ed08911ff66bc84468acf0c0c465412384fa09fc2a88099072601240de806300ee0e542b3857b0af215742b18e830406371c6d38075017202f406080d70c0a35e41bb85190246132411c8bf7025a32ba1bbcf8720dd048e28c84c90472258c0918cb5025a2ff2091c05d07c217541128377025a329464f812316990dde2648bdf17f636bc3fe837692c731fc0968bcc919701841f58e168dff105c4b140fb858603ea285c6470a6d026602481bd1b4e02e405f8ea70c360264142855d04fa2c0c7d28046813301246d380bf1d4e15ec04c4355863235b204cc3550092369c05f8ea70c36035c06080bd017201d41c9836b037a018c71180770aba158c741827b04060a7404c86051af21bfc323864b0a6e2ae40bc850a8dff186c3028d7902f21ae418c80371ef63fb46d1850b8472415460740998c36026408386048133154401b83011f4a35b420d831902b20584345844d04720264595444d964a142c4658b2686ab01246d380bf1d4e186c2a880d7018202f405c80751b8e0e4c1b581bd00c60d5471180770aba158c741820304fa0a5c07f8605006e35e422683010efa0c640b081750dfe086c3238b230a323bbc58543558092369c05f8ea70ac60d540248da7017e3a9c2a880d700ea0e4c1b580631d06080c13e8b0906023e946b6877d08360c640b0817d1c4613c45918b0b81322c9428588cb876a30ea04cc0990472310446586750cf21bb4387834d080e30e42918c08961301246d380bf1d4e186c05c81bd0aba011a1aac0491b4e02fc753861b017206f42b78355008e09f2582c5b71b45232e1ee83e107b63592455c0491609229646588a504a622aa049c0930dd52c1e1f085d508192c1682e81dc960703f4717812a886f10dc6d543f382960fcc5e14b018c6e254a0f5c1b7044e07aa3b6c5b10a8e07d42cb46c783ee38fa03bc38d21ba15a401a8077017e07720f6c9af0eda0c22071c08103d9000611080e300021b1a57fc4fd1341011e031804720e5255e4ab84e909ce21ca57eca0b093228da57ac0cf017a)) (q (ReplayFast.packedGroup 6 0x36922b7c56f053121ee4f884df10f5342e43f84df13e933e641b84eb11dd324e2768c92917f2194274896c905b20b426f88be92cb129424f896488a7188c3af87610e76114a67bc08b1747021c5d14cf1882213823e1ca47078a042c3e1485b89d2216a66fc211079d216e26d885a92df0c4c1cb46ff92de1bfa647c2bd1e4a0f2a4b1c96303922b025f9c49f1ef12c1e24f896c91c306a44704ac780de3fc24ffc0e71ce1259e3af871312ce217a4bbc4f71013029c0e58ffb0806036c0e48808808b0114778818084df0b1c137496792ce287c4bb49318806202406d48db89ca354a013c10f09d2009c5a2485990b2069c785897c8373125c0dc488d81d62c1a1a3c5eb068d08ce2528232801f0f7c007443781d22232187c30f086d048e04081228c73181c4ff44e189c22fca229c60908a50bae27282ea868f18e41a342338a3608ca073c0e721b1005e0c58016801f062c007488d87ba2b1a15dc2bb206d216642f81af1119213642c884d10b224c242acc8f10aa0b2446d4c8f858a0b1c41a492d991e219416488ea9093212449682c310a9334615f894290930b1c15f8848995716d46834ca9912e0b1c4c44c9f865a368a597c27b0029278e5978a0092eb09ec7b3854e92c325d426c84df112521de43b84df13c51bfe37f896095830cdc1978b470fd62b02508c4410892234e20d8b468f870c7c3e1484f9422213c16488d294230b04161883c9267284442782c71265284615f82c310bd27a62528a10938b13d464f4279842a09e24dbc9df09ce2822442c88509d62712472c493093e27a2437c8e5136e21ba62ccc59137213ac43d4ca589561112651c33700a61122624c15303fa0352610cc49184127de79d89f6993f046c7d64c69893e2802611c49f140923964db887890c3308c634885e907f239441f82c510c1239616382c911c9327616488d69937275c2738a009933033413e4c259fca3094475485790ae13a42738854991f0b1c16288449913014c01b4c7f84fa37f48594c7d8bee1522414c32512bd209e41484e9104d31ee0d58e40979316dc5e449519f7614ca33fc67f12a1221644284dd10d931a616488e2938b137c4e24c5989d2139c43849bb8b6a086c35289ba98930afc16288d2988f03f486a4c419fa6047a458c04f00a60602414c8b109d620a2413c4e7104d142e325850a987f033c05e8272987717fc14d41a58a56069261ccc3112fd0876756821c986b18dc4a14c31834e223a143c9bb043508d611a82869853124c24f89e698470b14163883c90df139c4374c2191c60b044994b89865e200a468c5a7205916762ce8b8905860b244684c1d806a008c0e64c17924a0b044a641c7838e1662604c29d20b60a52601d05903992ff65c6829897ef02f464c484d858e21325f8c7eb1ad527de7da89f697a337f42114bcd85b60b7406a477d80461df25e3cb2721692f0e7f982b897533e6c13e4b8d850239640954b47823a2d1a3ebc7d705712e26163859c96df0b1c0d38de08483124c1204b6b8926129450a46bd89b21af25adc29d1f3922ae09388aa969b0cb41e6466f8b5619ba5a3c115006d2ce62088242965f13a426d888496570ae47f9829a964f03f414c4b259fbe3faa591c2c71689232e20f88ca96371cec7454ab3864a153a254c4a915652c6632a8b1789de14da58ac0a709ee05f2589c65b1b251f0e27b87c28b9f17342e780d495bb30b456e8133192d14c629886b896230c5c3b846bd891a1af2575cef709a52b8e20c88ca95bf1fac2214ad5888e2a7620e841b03962a6e0e4803694d3158c2ac8df694932a6c52483ad07562daa524cd21076a2db2033c06714920eac1da8a6895372dbc69683b11a452a1622383ef0832130a53ecff302f529e6034829a8ffb37f40ac4015802a1ff2455c01511550dde00a837694e700545714703802a1c0a2e0c0150b810bc600a82f08a8300542a048cb802a2a72281c0150a050fb600a83ec81f3005407c4185802a061240fc0152071049600a8124902f0054820480f802a4022089c0150225202600a8a9a9007005453e47ff802a3f3a3bec0150ef91fce00a8bf0840b005410240d5802a035201bc015006d1fae00a8d788fd306ac65647e789e20f1a3f0c1ab1e411f7e12b87d9858e069c17747d79fe60a5a3e9c2a717851af627e86bc8a6336cc2ba41b989ce0c9429885ed0bde3b5c0dc47cf863e100a3cbc49f0f2d1f0e053853502fe0e647b847bf9062160a3dbc53f20251e96053817e8f3700c47c847978d463a923c5c1a715d519763078e328adb18d44d142759fee03bc13a4511861a0cfa193c605054f0054153418f86a23b640c741c5866237a2066c015022e3f6a064c0fd025501a67ee812a80cf15b453340159e460052032c303064d009e2f585f518e500962d3867c8037192417f40159e0a005414e865d0fd6207c00a829d200240f400d81c50ffe1234085880f1bc61d7c3898beb0fc210ec21f80268037009400d4063a0361d7a00dd001003615fa013c06900c60e5a012c025004e2e5c0e2827b019203343df4027804a07143ff80cd01920194031827b071e322428880271506147c3e74027819203342888a730fd232ca00dc0150cae006c013852d039900960e28067097e071403382390f16019403180250036047c541479595562b542908ad080cf) (ReplayFast.packedGroup 6 0x40aa6aac635122d35260698dec83b7076c14d4537896a14da699c60301c934ae27a811903010dd62878d371a5634cc569837515fd07660ec80128a5f0e3c2974bc18bd62f026a2c4af0d5130f67568c3c9a7f127c43f4c9d9a7e32744294901920238ca69fc2c105862112298c5ad0a6134ee2178942950f117c54383969a7304440e480cd030a0d5429a4ba38116295c3258ba291d3046c27a8c02914b23a4452465d8cba354a693cef50a8e2d1a32ec65d0475244605c80c504ee3b42486c90d1221346603a8dc70435336e188909e83d7386c0f540b5816a309a585ccdb1e261662355c2c70d5523a6585898d161623a2685c3a301a9324618986870b311ff615e8f250ff9301656d811b15aa0cdc1978a9a980737f413cc1811f9202f46f7817a821b013c13c4019821a00624e3c4970eb123a612888e884c716d413185e890e7271c44484dd10e5271e27584df138d30061b5821697fb169c4dc4517864a145a5f2c1c91a3d2436252849312192b8e6fe8d54926b047457140ad830202b40bd486397ca218c161893497df07dc6474b35966a39a40014b1f9e363c72532c00314ca04bc58f4be5858e0afc4284ba78b2e16642a283a695533f4c01b4a7594ea2e9c554812f18012f8e07c859693e742bc4f94a238b5220d2493cf4510dd20ee0d7883a920317b412c48879a1613a4493487b90f613a426d8886906f20dc27484df120125be4b783cc93cf133451188398826279a056c051015920de41b84db107120ee0d3883a91cf239c2d285a91309239e47385a111c524de0d781a71121219649b82c310c92e4e2d385a911e927ce4eb85ab124525ae31a8a2e921325ac16289088f73043c43641679726059c47445fd8f720f320b3cb9313e5016602c85fd06f6059a582c5b315b30ccc8214aad864a3ba41a84a919e8a20fa503c4e71ea52756053832d160904de09b813f026a2a4209bcaad026e3012493c4db111523964728a0692432f5c56c81391921194e32989270b4224822e8c9d50ba12aae2d5886c8b13151c2c4488189b613a444048418b4216a4420436f9e520dbc69f83731a750dbe1b783791a891626153858901163482056c0ad03010dc65558371190902b605680bd1bdd28ee19685af1fcd277651784db1415275616082c5126923560d789888ba3235415f88e88ae727544ee8a3a884f1d5c2b98eb30e7e109a2c4c2a70b1e162406285d094d729ac5194baf90de3d144ab49f3858e210a482c9050b4e16a447749dd8b42169c4ee4905920a16ac4da487d9a3227cc26f887c973f16bc5678d270b292e4e16482c510c526060d481a7130127562d185a113a92e4684980f91a410dc61b88c8684b3182412c41c786c63c4c66d80d3038d158e2b1859695a339145134883891613a44414aa5945e278451f874714152a0676983768ba315146908dbb0ba129ee1d28ace94df0fc42cc49d38c6e252a48fc91f0b4a168c2d088f6923f29bc48f85ab13a529be2d385a911f129ae51584fd1435194e2d285a9147518a651b8a2f09fa288223dc47b0712120210bc3a1053a085c5fc86528683117414c42178682085c8448580842f085c314829d0682232c7d285809197072464c46538ca60a741a0865705fd194e7608341183a18a414e827d019a070408b8aa70bc617942cb4341919618a414e821704fa045c0e683410382161c3298eb7090642ac37d865f15a1232e5ad86288b0b2bcc15144898912161442847b78b6e3b12314c29d042e40f482c861d0f6e194c6f38c4113e20a642ae86288adf31044f8856e8f6f161c14e82170f6e09a482c8c7f0c3a106474846198c3215042ba47b78cae1e1614e82fe889b106473042fd859202447f142a38a7e09ca150c40514de0dc459a8003054205945cf42739d3a232c01b425b84b60a8c097827305410a8e02c812d05f9019e2268067025e0a8a17eca7b15010a8e5f78be517c50a865d68371175d09ce09c813317220dc45c942378a7e3d8a10bc2fd14d60a841518c550f0a08dc27886530f6e193410b827285430bf453582a1097a0a8c7ce42a1854229aa54ac29d20b62ff2535c7b70b0d25467cb833a8f6f195c66e829d04fa0a7417e864b0cae044408b82ff17f2178c6aa433f94d60cfa17ec29d05f914c62e387b684e7254413944098b5a171c29842fd952a0bf4204827d023a2fe42c18aa71d1d102620482fc952b0bf42c38409a07a0a8430b843b086a36d42048c029527352455e425b95262a9412d46298ea63aac17c425b84b62a5224ec50f1a710bf61d086290cae355c151827b0982127417e86291aae0a8c24e84c104f6356c74a8bc31505356e74785829aaf2fe463f4d55954e34826a4ccc506ea3322009c0130b2d2f0e1408bc29a732bfc69b4d27847e0802289cd210a26004c2a28dba9a43165c2cc808d054d0bf669082fc8c53161c15186530c5218cc30085ff1b3d18a615189f10a0a18a415181cb0b0214fc6208a769a4701546204d2185022a0a687c2110579141681e90590a0a07321a0cfaf068130de0198023023d2ff630d829505b2186c5fe40fb8c1603ea57fc9a315fe269a568c99d135626543a389a2954b0dec1b88c368df71bec6878aa515a108ae1158a349a3f2d1c13e4d1989d2136c444422b845628b2687cf2d06da2b2a686c087011a0f3a4f8c27d00a6))))) (q (q (q (ReplayFast.packedGroup 6 0x223c61881a912fd0fbe1f7812d026a2f7a1f7cb8f027630b2056c4f51f6e0fbc20e80ac866f17842ee423f9d1e08fc0fb8070847f15e467c861b0a7e424c2e384190a6214fc3b68d2b17e1056632a8cdd0caa0cdc0ac80710c9615e45538c1d00ae012411f845f072e159476786870bd23a546b4828105711a1e2c785c90d0e3a7c8544565954e014c024805700e202bc2b2423f954e014c024805700e2192c32a833702b202bc257875d0bd208fc2c88e931ad22f0c2b2475d954e014c0248057183a02bc74a8d69178641645cc83a70ac911d623a8b7116e5159603389d6866f01c40ac81e9154e015c02985790aca1bac652857d1eba416446f83370b522404467896b0b5218246c3824f13210cde7ae86091aaa42bc48686610eea1d8439989130eba0cdc48d8cad1229159603881590af215f4553905911be22242b284870e3915965d789010ac9222603881590af215f4553905911be2224313875f0e2623cc493890091e724142d485a7106a287c47948898e3a15964b5895682b301c40f485b3154e007c19a8053009e368c1e78b0507ae164432484d70afa15e42f486391d2a1594444903d02b1197631a8d8682b318d41238e0702b20ae416588df0cba24ac2d48d868cbb18d432e85a91206199c47548df8c822a440b34889848e007c444834720b2381c0ac82b90596237c3208a9091bf19742d489030cce237a444c96b1452245444488fb8a7616a46b84565a07a1592345ca59140115964308e0702b20ae41658a3f10b242b43138eff12cd01c62b28aa7009e014c0bc80710d162a9c029804900ae008c0df8d591162135c27a903d0afa15e47568a830c3a26cc14d8e030a7229b438e896b04b225e44848991058a240c3a388fa94db2e246c5848714d92a0e2be84bf1fe630ec5434a7195a22862536caa513e603624d9c639136627644f988c71462248c7a0898880e32a9c0278a6d0aca2a9c0298583183a14fc4188217074e2e6403889ea8acb16b46db8aa688d70d8c2b2877108d6141a48ccb93123129b655380531efd1a2e5538053009e1a2a4b4c60b1e8d0ede30485ab0e761afc39a8f33076e08320c8c4b503211a8600e8b8b0d4206123b5d0811d290d9e1da8d9900f108762b0836683b33ab40ec821c8e5b0f6c1d5876a827b2a0c09e89690e5a04ec5454969827a29b453848dd92d2095c12888dc92d3241c127896895bb0afc4014137826e2b726ecc0d31cdd2ce62d08b389aaf26ac6ab8994981b19446c14ab59e0e0e9a462cbb3156a04bc60648158c0237fa187c435061e0e5a221d02308850fa666283e91999201e40388149147228c1278dd89147228c12988c49a6706ac7fc4ba58c2e07ba59dc5ff1a65058e0b18c4f02c62cec5d24e0d9d5a3af415b4bd997ba2f5c00181ed17b12afe0938e05157e0772702c61d201d14de27685369bbb37145394db98b4a3ad47c449d98c6a289a2b1c53f17c2158a4abc9571b72096429d89d89a3f06f46ee4935822a24d25f1c61b1a3d04a65fc812920b2073455381c117c5380e7798fd908de0e5a5f1c6570b5a0bfc136c26d17c517061cc85c091a318244684b278c6e235a0f7cb2704fa07240f744278c12109a593cdfd1fd61d4c7538297019e04aa0f7c1ef1d7a210e5938fea83df0a5c14a81ef019104a616c81290525173e29f85cf01aa40bc2ba439188ba0e4219bc91b0352210a08cc119066e41a2700c2d905f537fe3018b249bef104c50348038c12139c28b411397ea044a224c12714e507160e28803067204642244ded87fe1d42213c4270be617d476b85489bd327841928a0a83fb16cc5f180f903f934be3048d2e9a3f3d0c07e8fea8a6320c46d9853099bf16b45f143d583920f5468f4ac994f60e9466f442188422b226f2c1f3056d34ae0508d2a9bc7186c85a89f102023d0c2ae86049bc316c41aa86b89bbb309c75585e89bb70d5441842f18c3a072413e8c3713e20bc46ebc7530531373e08889309b9341ec2cd85cd1fd92e263078a8c87ab13cc53d8331074a08441ea42d785ae0a5240bcb89102d37162d783311fcd34de2878a6b1a6d36de27b80a31c71369627b80a31c49367e0aa82bc9b370e9401b4b0f961e06ca6cbc0a709ee352c0be8111022e022413d88cb006a24c218ec3a5065a151418e4d858fd60c9a1acc5870afe0d641cb4d0b8dfa36b40ff803683fb16540fe8d0a927b129424f893c901f36144074a8d951a276a6c9c5a904b136264c58b3711d536160ff82b692c32584480482d8b522402415c82d09ca20aa432c2451a41214e42988649b03262c16388989307260c16388929af324b44804d71859209626b0c579042d2a3651981b9140924fe0fb8c771ac23c94546487990f20b0c49f4d6984fa42046474d27864a406a218c32508612f066938eca8db3181c36b86d917821cd269ec0911dc933e629f8d6a939713ac4804853858e0afc42944538c0e114c2f685eb1a7924664e585ab12310eee19183ba89d333e427384e910692e360cf8b8c94f7151453d41c588360712534c61b14d126ee05e89ba9673122c59c4aeb89be2baa6b3c0e91edd30c61708c308003077c0004235846a0a6a6b2c5a70b42277a6b0c14b07e60e9a6aec47b097d33be2d88cee92030d1c4804d57864a0c844ce4487893e24121ddc49b090d0c6618c83bb0b72) (q (ReplayFast.packedGroup 6 0x112c227875c802f03b45a8801718e1010663880ed16a2053466480d7076a010421b870b0e121bb43738673206601948188095182610945dc816115750146711800f0015012e1d483ad17fe331a00bc0d7017a00fc3bd8094801f31c42318abc8017003c00540118712119422d8b10801f3324666852118e1002e666800b198a00445a88c7100fe018466483df029a035c0c5800f002e38643838051080e2af41d483ad076a331c661804b07261442007c00f19920f7c0a68055157a03c465e8223043e330465b805d0e161c2437686f90b22331c18383ad07c6116422b8c5318260ad40af405d829a332406b8407075a1644663405599920f7c0a680d701820144385840707520eb41da8cc71e1a330a028c06b029a332405e80b90dda04fc336813919962ee407e80c90896187422e8af706021c0a007ccc907be053406b800f198e0c1c1d69099080d003e6678051197a03c455e8c7100c2053466480bd00aa01743b187070e4e003c336813908961a1a02ec051197a31c40788abd19920f7c0a680d7018216ec1b38cc300ba1c2c20383a91e1901760a680bd0dda0fac4fd844b182604e43434055957a31c40c5807f19920f7c0a680d7017a005c70c87070dda04fc203813919960ea45dc834f00aa10f41868e5080a301fc0308cc9029a08942ea8d6718e100460058cc500c233340a68cc901de32f46388011198e02140288ccf044a17546b34051998e03b455e8cc9199a01740288cc280bb1cb438486f906b90146663808518e2062c0778cbd01da2af40308cc9029a014465b821f0cca01746b3405180a20844553405d8aa2174c867401198e2062c0778cbd00c233241ef814d01ae0044203888d0752333c2c88cb7134a038c376805c81c731c40768abd060604fc6618ccb00a20e3c288405d829a33240778cbd111a333c1ef80d7081a174c0768abd0eaa1544867401198e203b40308cc907be053406b870b0e0e1bb402e801701c600443368c530696112c7f9405d81de0db2005cccd0016017466382ab157a03c41b6ccbd044a087c6678591196d0aae63882ab02722ee2155cc7100d602f41b6405d99920f7c05e805d0e121be433982ab197a03bc0788b5118e22af41d6803f17720db609f866d1996119c06442ab844a333c66482ab06ba330a02ec14d1992035c20383ad07562d4466180ef197a08941b6400b999233341ef800b16a203b40778cbd00ba2af402d8c7119920f7c06b870701c604fc3368c5317da332a02ec14d1992035c206888d0ba6333c2b090ce8017332466683df029a035c03f800b182601740ca83728017002c638436d8556333a005c07f199233341ef836d08960de4370801700160dec66383ad07390dee02d8abd071a36ca1bcc14d1992035c0608707080e0ed41d68cc3198e0e0c6d98ccb070e04fc55e436d999a062c03f8cc907be053406b836d06e71bdc383837b080d0db60a6805b157a0e343e587cd08ce13220a6ccc901820dac1b68ccb06fe0de41b98abd1986331407880ed06160aac65e8b5118e20d8466785d50a4608940a68ccd03161dc4205846f00ba304a0a6ccc906da332c1b98cc506f2330c1b58c71029a04d4609477b8ef62ee2205ccc907be01fc06b840b06f70ea41d6847f198d0db61b680c106f6330c1c184671c4619b21bdccc906f6388c55e436d86d633245498cc506da3fd4661477b82c205941e5c3cb18a51d760648c1288c719b409c8463188e2ee21a7cabd18e219b409c8bb90192112c233834f19891a1e0648bb88ceb18242d0876e8bfb1cf459b45df8c3e15fa2a4c7cf0a91177630b829f1dc607ba2c7c5a519063e2c6c3456589ea046c56a453195e21dcc2cc447582aa343c7fd44498b6e3694498444580e23a3a1f7c419089242921d8c29f0c2e085c1d8857b03dd0ec62ef8216872b0c141d884590ce20252084c60302110dbe0d484e50a510d3e3bc834f1a4a154c66142679a9a0a748404235987a2caa0f6c29f0a7e186c13e876d1bc2014c5544105914604120edc60103b504164c288a904a2238a05fc1f71e4d01a62ff82352019010e5f98afc80331d7413385310aca01d402480470742388c6d3838d07de1a1c33a836f017202f4144805f03da180c0828069088a11b41bb8c95099206d40df80bf02f22ccc4488ae117be010c00c41ed80ea01246d385310eba388c1f78289017219d4133868707420e341ca844b024e1dec60e820317b204ec0f68b74872b1d74711853107de0a24302853f0a6201246d380bd0eba388c1f7812b051201d401886050aca07347f98b3302f2099c3438395048e15fc2da8e3f0b1e164c58685fd08ea1774435475d84f614c21fec3110e050e56298839507fa012c6d380f11a0a04ec13d8bc487fb371c1fe46759a9e04ec5ee401982762dd403f83b5003219d401f46879a8204ec5eb43fd872a14c403a8b6119fa1a1c682828902762f1416980fd160602e468183fd19fe11bc7058702872b0e546fd80751b3a3bc43408df11a062d8467e8bc5017a007c1da812d007e306433a812b1e2a1bb422589af19fd0bde32382f68d0f341409a8c188bbb370464a45319c4601d468e813b179e14c4778456587420a7c03a8e230a630e341338d1d16d2346c68a83fd1a2d0dbe669813b177507b60f68d4680331b9c6a0836f1a8e0194181801888bf) (ReplayFast.packedGroup 6 0x5ae16485a91202139426f816b04ca188a0b5c75f0ed21b7c415885d02d6390217ec2fd0b4e0f041e482c913950f2617e88930b4e138c6bc43c185fa21142d384eb1af10bf649188c71462262444b81ab049e39047d382fc875b234c61b8daa818f031c24f84931169031e45b848b117503160b686971741025e045808d018a031c5a1400f81be0eb40078096876b2c7c46241f5806a16c42a381f501690e0e7ff8383006d0e7632b86d0871f02346cd429b8df61efc1a440b58b2e420c2cd406985ea01a200bc5b10c3a10640e58ef3046e151c2a283b51d9640f41ce838f024e108400b8c1f016a0a6c714859920ee30aa05acead016a16621dac4191de615142a38237039616c408a8b4704da36ec05c80c3018a3b348438efb04f634021cec4191de6151411b81cb0b62187481e839d0056049c74d83ef09560d8c58580d120ee3ab4615829a873b40f420c81cb0b621874193808b01723b447268d20871f3dcc1934385871e049c30e8385207d0e6e7ec8ca6872b14ec6c9438d8a7e3a7485a438795ce335c0ef8d08870706fc78f8dca825b2fec621812d19650d461a885f706250c26184904708f10dfe29f83090b2215d21bdc32514ba0c4a1bccd5b0b0d0dd6440887686e7225412b885e86e3294c6ca4353915e26b4128835286db08bc032436784fa1df45f2435d858e38843ec434f857e3c821a6c83b11c220ca097cc07155e04bc5d6434b80ae0c44028434195b615920b5c2c50b521afc0b58b9c81bb1d2406e433f8c1236fa195c4ed15822842190c5a71a4d0c6e2d083211bd9012e14f804a830f061c3c7431989361b9201dc29f1749007e00f803a838b13d40e2431389ce10c2186c4f518090c2e8498cde85570b14155430789b6402a006c5cd00190c063048516804f127c0134263848a098a17fc5ad172103ee26d80fa8577168c2ed42ab8b4a2f4a154c4e715590a4624f888284db14fc2c4426189320d441928fa283330a5414b81bd03320aea114c3411d21087630b86511bbe0a7c25887d683f3168c33487050e7e3bb41908539063106ee5e68b9481c31c4c38f80e0836316b414e827d20b201c470082ff02220a9c136407780ee23320cdc4c102790666706828b05223e943eb418ba0b20a7481e89350fd606f440a41698c622b120b2c6171cf9002e06f800a829b024427585a307fe0c846af83c10be60f2209fc33309e612ac08d8e831bfa0cf453e819b1e7904ee2768e64810f021c3e882a10f3104265cc89ea81e307e47b040ef926e2642073c1b11ff203ac17740e3893e287a04ac1a712e1024e2d085a51246168c2d089d70b42280404980950c7e189c3af87130e3e0984070c4130f85024e2d08093012a189c3af8713112e287c51340958b4231a2049c5a114010196781855303761bc2030c64f1d6d0176050821a80ab13bc65f4051867e3d32025c61713fa012c028805d00aa07ba02ec1cb04fa185c26383a1009601740e483770b02140c2b7899d20aa0dc2028c57b00a101765d18eb880ab0e840e581c904fa378c0888ba30a060fb464c8377062a265c25e837480a3012c0e581c9174a244454082f10a8a3262025c617039209f44fe864f0aee15f46ef8e23174a131c0258bab05e2326418b896d133a06bc1b8404b8b6a072c10785e31d563814690404187ba0d9a01fc461053500ee01580311155005e061819d021200da007c671073500266388009001e2af400b8c13025a0b4c5dc4017801e2af40048e23199604ec3a58bb8801f01ac09c813f0cda2ee466580fd001e333400b846702563fcc5f180d118a6398c1898cc3198e132c1f28cc8802f01ac09f8ccb001e333409c8bb90cda33141f480410076005c4f88425087a330c770803d033e330462980810316038402d82b9007e387457a8e9516a2080c11481651ccd00fe181803d0102062c070805b14a232f411180e71c321b8c376806506560d2c1a685a708a2115469782a907a1005e0cf80cf01860fa4666818b01fa038402d8161023600fc025845d08d20ff400b404b897e185c14a403f82c2330462980810a3613c462a817d1c6e32f417289fe802f01ac7708cc307d2331407e844b08ba11a400b8b51009a0c9a01dc04100d604fc665800f07d233340c58139177219b407e80e100b604ac30e844b08ba00ec5a8804d010e33146da892f1d2208540c28cb7197a330c770803f134900ee07e812b1fb2117430e8c53199a038401d81650096023c62981171f3a01440be802f011a13dc66383950686330a028cdb50e06061418d8cc3072a331a025c06b13e210f42558ee110cd0106035813f1996003c1f48139177219b4070819900f62d4402081611d9d01067f9845d01fa01ac01d844b0c3a02246628db500a606147488cc31dc2080c0498778807f1bb43bc401798a6330401d807f199a016c1ca8779198e1bb48698e19196e08c42c88cce80170ed471d8b7c801331c40048abd00a204fc6654009817a03b45a88c71001205840b4816507962ee2004c0ed16a2332400b8cc3076a00246628051199631c40788cbd001605345be86790e1e27e46678135071a08742388c12802f0024662800b01820c2c1c3846a801303b45a880511996002c66480411986012c66483dd18e203b45a880511996053405e84370e161c243768673007e2ee400b80090696))) (q (ReplayFast.packedGroup 6 0x1d457c412381ee2004091859100fe2e142908b4e824720042c5859102ee193409185210a3e18ac6b74123996214743158cb481ef03dc2c880f7019a020403f858b0b26048c59e8c6f18da04cc13a8c61026b175440c41238102048c4008c4f0102147c635863118cd04ce32785e90e563922091c0f70b26162c06681331002020403f8521024620642f4872b1c922cb2099c64f10022064091c5210f661f1403f8083028103de040808318ba02040418c5b1002148462240cd83260334091808500fe2dfc5a48b7b0a422002066c135019a034409980f7100a164c30b8604819b0334099c07f0326020c0918b5f0fee292c09a813310021f143de87f903060afc26c823b1f2e202c33a8818819b185c09a80cd01ee201411640f78326020403f829f166103362c8819300fa1db455a84f70dfa03dc066817e81ef1bf43b6819300fa054464480f682671fb440084fd0ff1048e0c9808100fe36c40c680bd01a206740d08123162a05e45968b1d0a1e2b0c259901d0266298a0c6c13503261e046d881231bde2fa401886050a2a01fc04280d307f20fd429f81dd102104d60c68b15031a197c0c9807f010608fc15a8b59050218bc59f8b21026a2d7211fcde502aa06342d78db71261063611f818c83bb15ac0ee8b5284f30604128c27b1195064e0538193047f193c3688fa10102021403f87f90fba1f8c52c87230e0a08fc1df8325101508fe2d3880a831b2064040808510021fe43ee818d1702374c3808e4f0fc508ee3658dd10102021404184d30f7a1f142fd8fd683df09b40a541939002029c040808500fe1f740c68dd310321fe43f183bd176229620c6c081010a01fc40c87f90fda0ef45d88e468307057c23f861509022ad40688804808b3dd4022415796aa2e1c2a98b78808b028c7bf84bb008a046c328865f0675011608d8fd50b3e13c425d804502ae060c0b9818d0f4e07bc0c985e504e107be03f83c711ba0414037832314cd064e042807f01062d8c2c58b56831b01fc041856d0f821eac45787c90f8e0b14127909512d1060e7ea829f0102020c0c1858b18ad060e040808518c9055e328865e82830aac7d38a7e81470ec44104001827e160c13e805302d63e740f7813f14863f34078823f0dd6028c31187670d1e0004741823b160a02a46fa84611a0100063758f9d06d6042c30085d301e2204410182510c921104241845f02820514642812100d617842f383890cee211c63c8c87044a00042b38009030606340c9828d02ae318a128c52d0876143c5358d37191a129461c40a38dd63e7409f8a4301e20b844a68a39014628ca11fc27d1f3a04fc521843f087a0cbc19985bf192608ec4098be484770bf44ed416b805600cc5f28dfc827f2e943278ddf0c2e0f6413e805303fa180c59d8e91027e27c427b8344827f185c3278ddf03fa14e413e810b07b2120c09f816a83fb0e6c1c88dd6827f193c6ef857d1c460f640b28b3b08ce1bea078c13f14860a7c7bf86170216014c078864f0afa00ec0cc8ddf0696388c1ec875309060a647ec846713e214e47cb86fb02d715f44d4899915da264a078c13f14863dfc0298617053e099c7ff80f10392383414c8295033e03f401b81851e0e0c5c2ee86470c9205ac32885350076107c11d82bd1a3205cc10d8dd903f908ee10882b502f907f637d8a490a2a11dc4c9416b827e290c07881530c2e07247bf829f1c1a2f1a0a9c017007503c609f8a431efe014c0e681c101e22a9c2ee8647002504fe09f816b03fa1da436f875f0d7e054c46489251eee0b2c15b81e9124a01c43a68a4083fb188c3138fcd09063754611416b9472099c0a9883f113224942d4890109be28aa0a9c1531132099c6c0813f034e05ac3b486df05d20b2c5ca416b9afa189c50d80171845054e4bb8a3913b6169c3cb8a05002e0d0450d8fcd063e124c1e1413f84ce262a06ccecd012d028e44c851b014628144c5823b0c4e1d7c81e871302162b9451540a3894a0b0c272863711b63c042d3898b13b63db4520409d883a106c0fa8d2b006d018e06c813f16b6187c09f806301b213cc2d4820302362b6c11f875f0e76153c2a580a3063e14e42d7817b1626054c04e81fc827f018c06c816b0b52080c7a288990c3604fc4968960827f085c6fe829d20b62ba47f540638b52080c0318f5d120224b41338c9c80c703642d4813f063e018c11fc627090637545b5413f81b2046c09f84f50b52080c3c7844d090637f40bd8f6b04f2189c82481470ebe0b14133871f12f6391c4b9413f827e036427a85a913a228cc11f8a350236230c128831b134e271450a817b0c22051c7b58a250c463a245da84170ebe0eac6a8413f8b523d12051c4f5023606042a780a3063e1e3c09f8a84859327142268fb106620ce46fe8a7281b30f04101903d053a416482d8aa71a9a03642d4820305923d145f18c1681b33e842d482030c3a0f0481e829d20b6042c16b82c9058224f431380d90ebe17dc3898d3a8783080c164892d0c3e0b2416289650782196c4bd896d0e8e197c4af43c185920f04313875f0e760b1459b857913150f0630f84950c4e0b2416289550ebe3e842d48eeb12d90b267d0882c82d7058416485a90406240426f84e502d6085c81e829d20b60f041328d8a87833e8426b8f450bda188c3af873b0a9e0c7c5cb8be31465) (q (ReplayFast.packedGroup 6 0x12dc2568a250a1e1e5203ec4a7094612445178a25141e0a7c5f34055819601f402a40b181960154058807d945e01f44e485a7064a0c647a289a3016f15e451540b191820154212812313460c8c05b80b11116268c03786310742254456541238afa015205bc055064602c405b87170e7e153429d8577145502de2418323086502c63278dde80fb0ea406580550ba61fd403e888b118202c41c58a248163011416384970356189c77f87670ed21ccc36f901701ce34cc17783df032e09246c780b7077602c203ec04500aa16cc0918063122e289405384970c4e13842f78cf1141e103c3b3873309ee0ea406585d3084a1fd44048ef3128e15140d78c150d660afc03e8eff1c9603ac1ef819706d64112091c4f7078e0152065c055084a3e8426b83c680ab011421287f5145a168402a8a2f1182095c09186431f423e7c273899b0c462ed4353876907c21b7c0d68f211c5608c4831870f0daa101c19180cb0b89048e51688c104ae015451785a102622724091888b058e1b643ec4131945a230412b8055145e16840dc832504ca114c06586a7057e0b1451585b9128e2e6c48b412382c228b4460825700aa28bc2d0849f0c4e1b947c6875f0eca1da418f83230d7e19a436f84030f0e245c1f08f9900163b9202ac123145a168417088c1026218f42f985af00aa2894099888b035e03dc79089170dae1cec2a44133944a400c1708161035603dc48b810f17de2932098c123084a1fec2d78131111613dc7ea8fa102660afc1628947122e07dc0538a7b04f104ce2d78fd5144a28b44608257067e1b5c4e14131945a230412b85a1058e2d1436b87d8824727247a8812311160b1c09889a302660c047de4133911617cc2fa810f055104c6091888b058e27241928f51145a1684212860906d60ffc0a6833b122e16c40fc8a5f12d1048e170812301ee245a091ca2d1182095c4e483250b421d442008f75144903de4bd820304e203dc51288c1049e06bc14f8c7881ef2304127829f0ca223045f380f71456184c2bd8633134601bc1d0816881ef15445d240c594aa0dc2051c58517c5026615b815a812b137c31a80171046052404a84fb147e18a430484ed096a41344b18a45021616843c58ca1132102560a482c309be18d400b8823012a143c7dd84b512c60b4c0858c47151232ac0628a9f142e287434f807a812b052400b8c510352025451b8659161102560d381490586137c31a8987012a26045d08cab1ba219d44c6408589ee22c2041c60b0d2502061608db880ff136c2c7407d814e16dc27b8f4d07ad016e02f805b03c90116040804500fa1d7c04c86230bda01fc405839f0f4d02063d9804500fa1d7c31186110c4e1fb400b80f680fb048c04080850d7e1a6404c807f010601f409880990f5a2ddc3c1407d80fa0b2405141238102021435f809900fe020c27683c702460aac3d94123813201fc04187af1fc22332040c081010a048c13e8b950e760a0c405804500fa072c0e487eb0c0a14fc408860f0a7204ca091c11b17dd020604281230f7a1b34022880b0b621cec04c807d0102020c15f82b10bf217c409986010a9a00a418f87dd067a09ec1ea41338396011403e81c90a9a00a43f58d85063e1f7408a833c82471afc04c807f0106048c3d48fe10f3d048e35f809900fe020c15f81230f6502163f1871f0102021452c87f882630b14091c135040d03de24f87e28147011404087f9100223643f64099808a026431180450132184430788110c4e120c3e280450c3e0a743f68237071a1aa402140998f8a026440c875f0e3e1b3439d8657014635345509059053a2a9c3b5892f04262f2a051c7bd0b7e135c32b8081010a020c14e82fb05960abc15986410bf217ec2a584d30fe102663e2875f0e76202c2d080a300fa0204042807f20b20a7481e81c91a86152c40885390c3618140668c6516da05cc04c40cd8c363f4c1aa80368147020403f808304ce416414e903d154e2d6462b8ce702e637d2022c0a30f8a011406687b2808b1e9c02282c7010201fc041824f024603dc105863f02de1a7436e8e408247069c02240f78d821b6c7204045808a1e72066c04501460204042807f0ff21e743e282c701ee1f8c20980cc81ef01143ce80a30f8a0b1c3fc8081010a01fc00b87ed082e03360d38aea80f7182470440459042028c02280cd00fe020c30b8f7f053e045c0cc82dd01ee0af403d8b5881ef185c14f8f7f022e066415a80f6819b0a7c0668081010a01fc5b6813118c903de040807f053e24bc59840cd819a03dc03f8083184a1f143d981230dae1afc15580711031048e40087a7049e270a07bc0f7183e0204041829f18ad03de09180f700fe020c0988132826b093c3d34133853e2d62098c1731efd048e07b80cd02462004099858b02ee19342c88593026209d411e862b0c5a1f146898c8d0a4634d2099c0cd0b22162c2c98123026201fc5c38b83103217541388b6682632f8403f864f0aee1cac0998811040215f40ab8035038d048e2c980cd0246193c3958201006a04247e841238262048c0668271019a200403f81350a4220642ea8b40826b01fc5b288190f8a094c3d941318246164c2c580cd0b2203dc0bb8173026619344008275028205cc098862b026904c628e8bb30262057c6084135995e04d468841418a3e14843158daf0272) (ReplayFast.packedGroup 6 0x8dc017829f042e012c2c3853f06d220c47798087098a3e94142856900c102c630e8309050a0dfa043cdc3071604247f6406188f20c241c5877280a300bc14f804b0b0e16b47ff801113422f0c028861b0a7e3a3c6ed883100c218140e1827f0572041c01b8423023a341c4cf84c3183e2bfc0964051819600ba025c02f053e160c028802f00960a7c30d858700c314fc2044051809600bc14f861d0b06161c1bc853f0b8e022c0df83770aea072c6e680b6809700bc14f804b037a0de40458be11d5a072c151404b805e0a7c0258be106f1012e017827b008e06f47428285053e072c2c1855d1cee2fc40cd402fa0ae00bc2c18011009606f43ea80510c36157430287eb1fd2012c741804b00b33a146f0405180221f540258051037a09f408b802f06ee15742c140518c3a012c017827d00a2005c2c181cb0aba3102028c27d1f36012e025861d052a0a64017827d03a20de2025c27d005e2f8c2c1402f8022085c30b805104fa042c02989ab039200bc14c829501fa421c01b81851e0e01645f3801706ee3e94025811f0a72160429a806109062bb44ca40598c2e09f4421802f80a20724008827d00a6185c02380591ffe3834017855d06ee18140358087181a08745c68d5715dd021e30b80870c66014402c8fff039238342ae860500d609f402983770979021e02880591ffe072430b8e0d0aba1814035801104fa014c1bb89a1042e370c315804b093a12144d3405980a23a1410b80590c8e193c67b81ed0b01016602881c904fa185c02c80c3019e3a9c2ae860500d635fc04382191d5e378a043c05100b2030c13e80530392033c753855d019a3a142ca40598c2e085c02c8e3d052d016630b863300a209f414580c9073615742c085b51a3d014630b821700b209c432785770c66085c7038eab0532014413e405980223b0430b821700b20a9413e8dfd183a014c3818aa7039a3a0c30181b50012021c2c083530aa23384566822701e9014602980510191021e30b864f0aee18cc0fe8b2480b300444578217010e0164127895480b3085c02c84610d02185c56280b105323a0c02986888163004460e8dfd042e01642308d491d82185c145819f19c60024615824519c233ec0db80b101ca336428340e599f633d47b4836d030a0c0c67940b18b020d8c09f855319e9021e00888ec80b3185c5d4829480af1684304825706b900764d5806311d9004602b827b0162015c1a48011003a0e8402b80b100b203dc072829f1a0e130404385591fb2096a043c01100b202c407b80570caa1934295829f1a0e130474d80e51f4a3f041c583a1003a17a47b48e1d01f6072c1c18037200e021c15087930f1a1e5c3c440fb842e2e641d3829a81ef004400e80590742192c3238057053e161c2da8dfd016214cc72a825a81cb015c065c29f0b05016602c80b1803a00441d081d280b3015c14f801d0022130c2628017042e130c262844d074200b402c4057803a00441d086fa80a318747418228803b02c400880e5053e161c13d80570c360c4473e86a100a20074279838b0bc23da40e680cb15bd039602b861b062239f4534816b1ed2007401b40cb802e130a058c0b10b01014602b80508163160c14f864f02ca379c5d2402f86222d1c263402d81de0d340318858803b015c016801d039a13cc3db40239ffe0612008c011062a008c019802f062e0fb430b8582802303dc05880c1002102c607b80b10196085c843829f01f62f341fa858701ca130409d84c281f703dc10b80cb1a920046008836081ef02c406580f707420a0409e40f784f602c2065ca0301960d841b280d10ad2156c53c40cb81620a7c06580e586be160a065c363016f36f42b4846f20f902c650180b70162160c501864f0aee377c1b2846708b6039205bc581140602c66de855b0ad23f7c8328f43033e11bc095407d941628dc44e80fb12a501be4c4882912d901565e489e28037006c517806f13460ec44bd857b003628bc03789a30afa0b8407b8917144e054c05889f48037015400d891700c6289a00dc01b14c217bc02a8a25002e289c4fa8fa10162125c4bd8627207a3b743af401b80aa28943fd8a2700c6245c311875f0e76006c51685a11d16362c51585390bee186c30281c900d627d47d080b1092e25ec3c88c7280d7072c3f5401b80aa289c031891700de268c3fd801b039601ac03789a3139215e42d38f45145501ae0e485b107aa13cc1998b2e803701545138063122e16c44fa80b112f6306c14e82690035015605b88c100fa28b44bd82571336188c3b286b103ce01ac334861f00de268c3fd8a270b4201547448d8b0f0e27d418f85390b7212d42768ced14220d6420d81bf15f502de513807d145a266c3fd85a1207a188c6c58f4502161d7c29c8a2b0e761c4c30d8edf0c0a27240c5835113e901f6513861f00de268c03e897b00aa1bac4fa407d944e266c311875f0e7601f42d38edf139101f603789a31a8602da037c8c1019628bc03e86270eca1ac41b5821712f601bc563891680df032c1b5821712f62304517807d0c4e1d9c34787650d6201bc091888b034e09bc0a182cb0242078c0e7907d0b05048e0658a2f144e0dac10b897b00aa27d400b8a6103961fec08d834109ea0c7c0e48e8915be28b41e384c281970a7c460806f144e30044bd80b113ea01f41b583a115a6)))) (q (q (ReplayFast.packedGroup 6 0x6c51b889d042e005450583d31ad2254a054c225045e0782034c4df09b621a2023c397001900ae16e8d7a803300544318019005613ec58c8fa117ee02a411c80ef1322322c55888cf1cba2adc0ef8c75050a2c3a015c019002a02f437a802a8033005400c80bd0a3600ae11980f480330054580886309f600647d080a9047203bc35a8a448033005407e80690032042c015804708c20402015c01501fa01a400c810b04fa435414282890a1600ac0d08fbb0a32034c1f88da90afe24bc2e74069802a2c0443182cb148a1684034804713e243546f9853910fa0962023c13d008e41f42bf406996320b2c00a8c47162e01a403a839305ed01a62bf861b20fa15742b48d23072d006600a8b190c6e031c6238105002a04dc00c8c9700d23df2082cc4708c20b4c13d81b2818f218c0638461171a040672e813c818f18245ef8f7d018e239412b85a11b2a0a4450540a9802a00ec0548a3681fb218c5808941128a214459c894e817b00ec05e84c9146d01a6431806915460bba034c6d70e2601a451040bd802a1324054c01d0ebe1c4c4fe8a151d76224a034ca0b1d76227201dc1230075013e42c81051901005600a85b715b201d41998ae909e6013c4b784b9014a394c8088ad5022a15fc1c783370ed9013e00a85b715b20294279833320222b540278a9d0881013e08a843507d9013682c829d1d063d0a01fc29d17c500562d78ad900ea005405e804f207a16bc56c8075002a02f402784f3009a02a4690859720f2040407e8069007d02a62d78ad900ea005405e833309e60f341d28ae902420c3c67c80a8817b0ccc27985af079a0e94574889b1bd6180c18781211b59013e00a83330b5e2b64027833d009a02f408a8d20817b33e427980a9866e15fa027c015066613cc2d783cd074a2b6403a8ae90c0636b40c280150c0636b427981911ae60cdc32d4015866613cc2d79011031a111c20e903d002a36940df8124807f2a642bf401589e60ccc22385af20222b64574803f009e005201fc601004207fc0e180a9017a04ac01f418d866613cc2d783cd20220e940df8b46830b0484187412b819204ac20e84468307180c1bb41798b623ffc5ca81f7037608145374177837e02d20b9c02305cd05be127825711f105ae4e888b318f623f20b4c5a117f905964918f77118d05865e682b718920ae20afc7cf0a9d055e30d8cf91fa6041c0bf415389ae36847ae415183920dda0a6c32518fa0c4a0a1c5b1012e0d9a0a0c3df0095000e24f810f08660ee40014135853a40f482c859f01b204d429f82a701fa2cea09ac29d076240f409a8fd30c362fe42bf4135853a2fe409a83b10afd04d62cf80d90392416401b877d207904c6511886c825f3d7409785ff0c3604d4098805e827f0bf442a4131803a1d7c39d8130826b24fc4f9412f9eba045c00681350c8235a42bc82351f9a0b2c09785a714e227a442c80f717b625f209dc1c900d6181209acf5d00be003400e875f0e7615e4098c0f11a8632a2097c95f10ea27440d58bda822f005c20c861d1d223eac0298ca5001902663dc89b480533f3412385b50caa17a431c851b0752174c1438e65017a030426b8029000a16341d3893f006630dc801812b14ee188455a875f0e2640f4141809912da1bfc08b8325085e043c42f4099825e09bc04c412f85c60b9439a83b3025d02664908853112e0ecc824402984060ea40ad8099127e0b2c29c858d026209bc014889682670f6c1d583052139011653a812f070e011410f8221197104c62b8840d0e1a1b2412e821f044232ea096cfc10ff9048e2bd800c82430fdc36740a188da132203dcf210dbe01ea04dc09b01422e545e68c7707e60554153411f844603ac025411d878a006a046c08b011a2b3a08bc96d10b61bfc216410989e21bba07dc63509be1cd207bc7310a4d015602a888481eb18a40778cb281cb07ac56640cf8c6a317a065c57d0019030e42b8c590702209a030c2cb039e3cf202fc01d0ebe181c39a801f8c6a006a00ec627003a090400e86230c1e184450d853f0fde18342f688bd0c0a28640c58f31153a0a3c489401d8c46183c00e801f00be204c3bf8ecb0832183408a832680bf08dc00e401f803a005c04384a50c4d0076061800d0c4e127c3f2835b003a189c241801f039615040e48272803b007431185ed0c4e017c00d84db12da242c634828f1171017e02f8061003a189c02f82c5160d030e311860f1846189a016c2d50da600b2030c6230bd617b43138d9318d1017e6198626803b018414e8627003a120c3548c7e803b189c61786590e52189c6348659003a120c7ac8d651202405402f82c30d5234fa00ec6230c1e184400e8a1b016f15e4006401d803a188c31385ad016e341c3078c22816f189c2bc8237185d02c62bc80f0803b189c5b58061002e189c311860f010e128400e8579124a018c51c4087946201de031891c80c32fcc313405f893e250a022c0451acd01460229062809701146c7402f808a1bda016c0450d05008e03b88ad11d6095c453400b87c2002a006c02f053e160c02280510c3a00bc14f804b0b0e174c7ff8011042e3e9429f823706d23a3c41885c71d3a3bcc0ff80370046013c04384c5092a1dcc05883a9001a01842ba846f016e2f347d480d709ee00b46578c75181e32d4659805f032a08bc626406180a2) (q (ReplayFast.packedGroup 6 0x146c00880ad075200341b580690092008c83882ef046206240378d7707c203a42038707005e016c3d1406f801616a4031851b002202b4006801500922824099801a80d3006c03480110092018403740698016018c28d80110159009e1268bb68017004400580490c3e181c0068b27004e037c28d801d0ebe1d9c3b488d10e661b7c47588fd002a3e8419f873500d2167c589884081bf23ac013800d06d600440248929004624743d888a70b4202b41d48015003a1d943b48c330cd21b7c0d686670d761e1c79082cd019f0f8433d8050804f002c46b401180160044013851b00c6235c00880270a36018c4228011004e146c17e800d003a1da436f87670e66018c2e9804911d601a6272836b0a36187c0d587b102d6229c17782e9002a092412a82cf1216240c6998141020900463f3806300162c9c0088069009223a40318607019d021e08d8c0280231f9c031800b11ae1f9c03188eb00921f9c03180870752006c3d8801d0ed21b7c3b387330ba613642528c151a62270c0d78527059e13fc00840cf93e6045439a40ad804e02b400e87690dbe1d9433486b10ebe033c4b6832112bd033e06789df06422822067c00d06d6033c47e825313de35dc12f8a7f07c203a4203823103121c1c017805b0f41033e0058049064230d44858023076d02b60058077801a00b656d80ac804f01dc024800d005a005401390af003a1d7c30380fb0035009e006802d002a009c2d38130804f181c024801d0ec200b40068015004e21d2016c02d0016400c00e875f0092221c7ab8844805b006c006801d0ebe1cec024802d00de15e46c4402d8036137c0059003001a00743af871f0ec201240a780df00be235c4f9892912160524277865508262964267839909f614bc2a1400b8016018c0168fa10c7e00743b080490c0e006c03080ce8023004408f402d8016021c00d800b003a1da436f87670e661a3c03182a5009223ac2528c151a62270c0d780eb044603dc2e5819709fe00b2034c75f0039002e00584f1078e012400e875f003618d4034833f1eae24a2034c049001601a472d84f1078e006c037800d003a1da436f84db09ba04ac2d78a3b1b4a203c1658172825723bc09f89b880df239c099896c80d3018400584f1078e247c005800d096a00743af873b030d002e005861d00d212a41888fff178101a600d8635003a1d7c38980490c0e01bc03487350b4e04c4071c905090e287a061c91f00bd01be00d8635003a1d7c389804900de137c1c5833f1eae038c483406f8716006c024884100be04cc41b813f10f5018600a800c8017002c09581bf0ff9009e33e801a801700743af873b00160d1c01385a91a8601844b6814f10de00342bc813f18b1018600e875f0e76152c2f685390a9e350c1a380490c0e0c9439a800d10de31fc5e1861b0af201bc30280610185009e1a3801d0ebe012447f84e9004e1a8c41a868511e1009e4828d5280170e2c005801d0ebe1c4c0af801d0ed21b7c0248845004e25b446e87d8804f00743af8713004e3aec2d0890e82bf209444f8ebb1141002e1c5851b009216a4480887b027e127c005413f803a1da436f875f0d7e25b412f82cb056e07a43a6400b8c760124006836b0b5200743b286690ebe1afc39d8b45004622fc417874120fe3ccc0058ee4819f033c33e88f48267136c02f4125828e055415a85c114b101be0248425003a1d7c39d8b9d0a9e135c7d08827078e01ba024cc25125a00743af873b024a19046fe8c1d1e8a152c07885390c361814211801d0ebe1cec320800d1e8a03c41ad854f063e1d9433481250c3e15e40998049026e018c32d865f125204fc01182bb11f904fe4fe832111e904de2578396826700343208f4501e215e41ad8c1d1bfa3ffc00e87690dbe1d943348e830c32203c2dc82cb004641fc466898f1eee24a2092c6430c82003400a812500c600743af873b0e3e04fc4e2811b09ea302c00d817b028e3f1c26741258266003425a8125025504ce0068611125a271479882c5122504ae00684b51d8e0caa092c6410042188c3af873b030e2a9c3fe859c80df109448f806f02de049433384290db104960b782e68247169c55940ad896a02b2090c4f5002a328c40b80350a8e05da08ac8fd09ce242a082c4970a4d040600a858681fb0b14104865307161c7207ac15503ee07bc0a5859900ba14fc82940ad82363edc54e80ac81bf182434840d38b6e086c12382b70596031c51f899100f6227416382e70dae1cec02b40c7842e031c27b847503921122063ce8d053a031a03dc991104601ec0d78d4b146e0e2c2c389d504a101ee51f80a709ee264403d838b148a2a8c2d080d312a6072c7fd815f0e861b7c17682cb056e07cc49840d3947e01ec1c58991057e034a03dc01b0b6e2c4c03d899101be0afc4bb895281bf174c51b84d91322233c1d4881d1416010c07086d70e5e0bbc07386b31ff2092428084ff009600461b5801081a725ac3048a450b42057c39f875713ba01ee08d8d4a80af264444e88cf003625ac26f807b09de0f1c02b8a4480f7227400d8991146e03bc03d8953001a00541e98a0a80f7227400d84df12d6233c163807b148a16dc0fb8b9517de31dc1b482eb0596051c52187250e361cdc1748e470a76153436b8a21063e1a6439c816d13ca282c2158d3314b23e4c06f8132818f) (ReplayFast.packedGroup 6 0x10bc1ef806d032a105419485090e4e1b8a02cc001146100960008a31004700040d78e411245002646380018012008c01280010c06106c2d8806880970a745f240018096169c01280090c3e007400b875f0e76152c6a1853900b235ac000857e80b3009402585a7003a1d7c39d806300b2152c29c8d4312ea135c30289010c363602031c4f512ea3e7202cc01d0ebe1cec01280090c3e2d6c031806a809700940258b5b00b2012c00485d3004a187c035c29d028615fa025c0590b42008c00e875f0e76152c29c8025001216c4025841b00d302d40fa808b00d5012e00485b100b21684011806f003a1d7c39d854f063e01a4424890109ae174c01284410c9a187c025865a80df009427a800900b2174c30f806f0cb61bba037c02500d2008c03b406980460094004801700b2270430880690ba600242d88025012e13b40fb80231ec23c9463b806f013602740aa81f50d8e3d6c1f6851280df00946bd8e89063e312c0064069801216c42d085d3004a187c32d8c77152e054c0a3801b00be23644c14059804601644af826700b20094011800900d201bc1ce895e80df0094034805900462d6c4ad406980b200940118009002e0d1c034895b137e24e44388cef05862734246813511b501a6011801d0ebe1cec012800900b2257c031c017053a358409a8d4300010166012802300b213b41e389de80b3008c0128009002e27044e881af0d7a006a025c4b50019009600e875f0e760094091804b001216c40348063004a00743af871f0046359449d805918ee051c1a38b2310ea03d47c0801a80c7018c034c025003a1d7c389849f207a042c523801a80c718dc012804b003a1da436f87650cd21d7c01186071aca016415f87351362139c4db87db004e127c0d6800d11660dac3c3834f1c56033c7c64059804a008c3cb895e804b008c4de80230096018c012800902d200743af871f0e7616c41338c77028e03d47ac801b07322f542a5402580c6012c30f80250afe002403481c9207a0a740e585b101b2028c02c825080d333444b64025803a181c3b0802480c700743b0860700c60096012801a80c7008c00481cb00c6012c0b4801d0ebe1cec2a585391a86212c43c903d0c363102031c04b004605a400e875f0e76152c29c893f0011012e00e875f0e76018c025806900de169c6a1800d003a1d84303801b0cfa02c4425406f80d2008c4de4069809600743af873b0046048c00688750af2006c7b28e96809700341b58009003a1d7c39d80630ba61da436f87670e66008c034812312be1f6c459849f0d4a3e844e886b3182a0f7c00d85790a022a346a1864101ce270c124804a80d300743af873b00c600244b680690c820afc6a1894306d22812034c01d0ebe0d1c0118009137a234435289fc80c7195c00482690f0901262db8fff06d207dc0dd817914f62c2c1d185c907f5008e0318049001a008c004838b002a187c25f8ac90af201a42db806f04220bdc1e785910bd101be6488d19072d01a62db8dc7041e0e5c7478c9080c7003401180491a1a0024201806300cb005418e81c90af20bc430e838b039609ec0c18037024e108460f847a80c7002400680230092343420185b7079a0f3c0528e1d0c9215e430e838b0b6e05442f486030a8e0a9c61381270eb611ea024c00d004600241c580150c3e0c7c024801b00b6010c00e875f0e260f143f2405b865a0cd41c28a9a80930034011838b002a2ae400d800d063e008c00a801d0ebe1c4c39d8009078a01241cc80db00b625b409a854e80b700340118009063e00743af871300360f14024839901b60e2c00a89fd0ece1ccc4f687e910fd01261c5800d002a27f400d801d0ebe1c7c6ba89ec8047187c2bf80090396002400685b7012e186c29f860503920054151802b004613bc0178dab006e041c63b87a5001214fc00685b7012e00ac00a861b0c0a01241cc840f00b616840318493110e214c8254063909a0dd402f405b803600743af871f10f619fc26940498b6e2b3c1088da8805f13bc1d28b4c8057186c29f8605039240f469c83ac8047186c29f8605001216dc30f8b1300462e540158c76804700242db861f1626003428780151f42006c31a8239097e02f442990551e0208ac07b400b89b2125c07040098012002c01185ad0f6a00743af873b001a40f482c829d1836416c571810b09ae171c49281291a86244c4f9866b002a242a011c0090016018c82c8c1d039a2a9c0e085ad1dbe02d2004c02f0b42008c005801d0ebe1cec30f903d20b20a7482d81cd154e3a2c2a78009036a0704072857f0c36013460482d900921abc379805b0b723c3c064405b803a1d9433480bb19d201e42b08ce4809300743af873b1d161d9433486b103aa075c12580a920fd00be4948023805e008c2dc85a9001600743af873b001a416414e836b20b607345538e8b0a9600240da81c10a7a08bc03281d70d5e1b542e283e107ce34a46fc8d2c805f008c005801d0ebe1d94358873b20b2233414e905b039a2cdc0548009036a075c35786d50b79008e005801d0ebe018c2d487130e76008c40d903d02162cdc5208edf19f2277c0c5814d1411008e00580630cb200743b2866920fe091c3c240118cb20a7417c905b1bfa30fc680400b801601a400e87650cd200444f7806e802300743b486df0eca19a4358800b00c6))) (q (q (ReplayFast.packedGroup 6 0x424518801d000600242d8801b02122a5c7d08f11000a00044e980110c0e28e44a589d71312280479f82bf092e1d7c3b387350e261ccc1e283b300022354294401d802200242d88003152e000400d8a390c1e28043c886248013000c01785ad1f82008c27b85bf003a1da436f8009000200944c44023800200ac0028c2113a600bc2d68029003a1da436f875f000600243038fc11f421cd448c80390b56008c4714039801200040128958805700bc001865720b23afc0d8402980c2000c27a8087000b004430f80050b5a15fa002c00d00060004008801d0ebe1c7c01480050c3e01c42bf400584ce0adc165800480533ffc13381f7013631dc00d8f611e4a1b1c0a3815500521fcc2e483f30fa61664301811907321a2a014c01320a637641368db7174d001600e87690dbe00040b28988800700bc00e875f0002181c2d68003000a099c09a8c1b112e0ab44a54005809e000c0e585ad003a1d943a2800d002200040158cab000a3ffc0788b9503ee24fc6b482a70c1e0a0c14086030a723a1c68c802918520074027802b000600146558c77028e00044ec801b0caa01543af871f0e26181c5008a47078a296404c83af19521cd2014c4af009a11f42ab8ba6800b000c015800d009e07240e585ad0022010413d8005095e2a0421c86030a8a14340ad84211536022c05c8ed11c9a2e9a002c0030056000432a80551266017c00d8011009e16b468f8cab039600743b286b10ebe1c7c3898009185201640148a01148e02641e283af07720ecc52c8147000a163458682470156079c09c8b4a805316b40208003009e00743af8713005632ac00d80010caa0154499805f1852016468c827b0022347c1e381c903961c7c05a80390b2e00cc1cc847f103e3c1c0ae89e7008e0a24141806909f606942f18a4705fe035c006836b0002187c1da8099005229d202cc5ad0002083c1088b0d0b2201a452383c5151e0262020c0030056006c008804f0b5a195468f8cab0392072c00e875f0e26000413e805902162a0461b89f118520d0c05a8293148e08446a489b5074e2922015c04f000600047af802b000200743b3873310b2010400b89e914e2149c51840418002216485690b08057013c00185ad003a1d7c38f800d00022e540fb893f18ee04bc6b48283050214c4301814708f600aa001c5ad009e000c82c8c1d154e07342a380b48007000c0278040800716b4027801d0ebe1c4c0068001183a0f1c68384d70036056409680b5109e180c2ff8e9100a6017c48280e31556000a02cc0b31676067c56b404f805e0e2c006801507520dac00480011402225c0318a30809b0d5c09b4003815e000447b8003107900be00885de8057006c7d08a71099e2e8441c4011805601bc01780b7002200044f4800900b200044eb89230eb228f2020c00105fa275a008c02b016e01bc0208011171a0132020c02b00de14fc30d8605008237f460e8647001a14dc211404195e600ac05b802f001a01bc29f861b0c0a37f460e80410002218444280c28083108c25a8120805f00342bc800d002a16bc015806f0a7e186c3028041005e2f42020c00d002a3e842d7802b00de14fc30d8605081e00743af871f0002187c00d879b0a1e29c426684cf0732051c5cf8aa104e22c4c027402b8c3e00ac020838b020201e4015804100de00347468001071613bc2d8853f0c3618140178423020e028c4ec8c7713c601d2051c53f014e055a03cc06f0a7e186c30290890002028a020d08900de14fc30d8605000201e402080a3953a30a203cd0890a7e186c3028001153a326a020c5b100821ae42e6853f0c3618146e481f100e600ac844892f00f213c43ff818102fa09ec6bf40798a7e186c3029089153a00342bc807300f2028c14e90b4814700044e9807480f300044e9861b0a7e3f4c81e80759266354c0498a3c808314fc30d86050b6237240f88001001a15e400d9089153a336c1b581cb039201cc015851b00de103c00e87650d621d7c38f855100120e641aa8fed08fe164406684d3084603040688575207a09f46d381471be609dc0e7892f03c236341b980dd166a058c2028989034e010453240738c0a0fcc7f6814a805701bc29f861b0c0a103c00e8001005601cc7d089f70ece1ccc3af871f0002006c53884cd073220c451889d70a4a28f2039d0890a7e186c09d402b80de42242d8853f0c361814207801d0ece1ccc3af871f0002187c54e802b1f4227dc00d8a71099a0e644188b131462262480b889680df14fc037808d00ea072403940758a7e3d8c00d800113b201bc03a85af000228c4500892309b600346758579131231a451e82c50126354a03ac01b003a1d7c389800114022b94085851b0b5e00743b486df0012000430f800d207a15e45898989147a24b43f0889680df14fc7b18009000201bc03a800d0af2016450089d71246271c51e40758a7e01d2037c53f00de01d684481f500e7072c1bb406f8a7e3d8c0008c9b001a15e448f805f00de099c6a2884e80df186c29f8f63000200342bc8c9b123e017c66d835b095e3e1c4308c211cb601bc1d38161026e142c264807500e61ae4079880e80df0d6c0608e5d026d01b61be81db08f2068c17982de80d700c455f406980022802031c4970c4e1d9c399868f0ebe1c4c27280010dd206a450f810f08663aec1b7814505a2) (ReplayFast.packedGroup 6 0xc1c3568399063e02c42418102803300641c58fa1007200dc0088005003a011c305824f00b63a3c00d81e90cb9016e02380051f4200e401b80b501820e5435b8079000202e202bc4db003500de05580010115006600c80ab008e0014004802b012200e4127801d002203040588d3d1f2a1b0c2f9808280330004045802b003a139c06080b1003a00440108427078e010a008c01100ad005e2d380c08023003406085a9000a007400b80670022030406180070472006427b80a714ae28ec06d840304a20e6400d831f0e2205fa00cc4bf0031005e1c580668023004400b80c30cae197c282401780220c74059809320b240f409a81c9006d004600b802f002203042d48004802303042bc859f000e0044762805b080601941e6404d80060132033c017005d00de0888036802f16840604007802e000e0018c77000e03fc0298066800f07dc5ca8c771e4a000c13e82831af6001c302406798ee07dc7b08f250b62025c15380131af633e202fc009058e00e2027cb6f1d750136026805f0c160294049804e80bf045c00e404f80ee00cc05587350dae031a026c0b7018202d400d86350066001447d8008808b182c02e4021803613d400e841309e213dc01580210c6a030400e8043140d00860008029057e00e2008c0b5002202d4010804509de00aa022c029003602b405a807909ae0e54004802b004600e400284f3003a043c84b804f0d3500862d380ad0a7601e426b8258802314ec00d84f709e213d40158021129209840084021805601e400e8add0071000600d8635000200840348267009a03042d4860900720b141048046806b0b1401c40218006021401a80b50042073201ac00104ce197c32d8003088900860008045003a006c133865f0cb63ffc02680c1004200d46e5880f024a17f439040459ffe011420c8bf51b8a37740188112808b0004133865f0cb613dc02f80210062151c19b804480bf00540008fff09860712000c26700be16bc015801b09ba18d4023804d0182182400180010071017e02f802b1f8200bc0268a5b0072094c162801b0c6a0304304810100fe007202fc01b09ba3f04017804d14b600e412982c50c6a0304304858e80bb136c6c8404d800a000e02e86a51f9613c472d805f02aa2e5400185b105b622c415380130c360134039405f80ba13c4687817c80bb25dc02e81f70a7e16c41f985c30b35017600b80c100ce00ac2d380b50046017c017806f00ba2c6c3a7405d83ee367c2d885d7057616e4123805d0fa5019e0fb85b109ee197c0338ee70cb60bd45ca406f805e100401140679e22193c00b404d814e13dc2db84750396072401b8c9f0b0d009e15f8026807f00fc81e40498b4e0dea007c3db001d01160468d0a8067006c26f8008802f2e540268017006607dc026806700923a3c05a85b51ffe0b7415e8147018214ec02286c704d603e42cc8399003601a404e8bbd09a1011601980671ffe026c060860901860b2c052804480cf01340fb80570093005402485b504d6358a02bc0c10b4e00aa026c1f71ffe015c2da804d0136086a026c04d03ee043415e805700ce05d42f3852c80cf07dc0e582bd00ae05542da8d191ffe072401b804d04fa0a041418cdb1e0e019c015405783ee0af4792804d006616d400684f9191e3b3c6bd852d04fa0a0c2f38287043603b46e08d5d027901360fb85b5009a086c04f8f25057a030c06089771af63b3c0a380331ffe006c7478531061603e42ff85990732160c23d809d00de1354390804f8e7a015a026c2150179011601180390d560022019c1f7009a013c05485b5161a0dac7e086550cc603046558d830ba6086c2aa8e85057a323c7aa8ecf00663a1c023813d076a14ac362906d01620112054c04d009e16d47e081f7161a0af46bd855f0b05013e02686551b0607dc4dd404d85ba09ac12385b500363f0432a82631b0602bc0608cab0596030c7ff80d5001a15e405a853b017e07dc07c8c771d0e166472e81470732013405484d30e421c9439e86df0a9619042d382e7009d031e01c87d90011030e14e8bf88003000407e40c1800228fa05ec00101a502ee00080c680f7000403d40578002015a00cc001003101f6000807c812b000404a40b9800203ba05ac001148502ce0008806816300046f440af800221ca056c00110c502ae00081668153000450640a5800225aa04ec0010c510266000857281270004329408b80021742043c001091101e60008b0080ef0004452407580022a8a038c0010e3901be0008fb880d300044e7406380021e6202fc00110450166000881c80ab0004509404f80022572023c001119d0106000891a807300044c8402f80022912015c00113c100a60008952804b00045104023800228da00ec001141500460008940801700043dd400980022272002c0011255000e15a823c8003008c00180090022000451c8f3f0ebe009450080050016006a002c00113ae000401180251402125c28d8fa1002228e479f87670e661d7c389860f000a252c4e9801d13120afc60a8bbf0766047200ec011003a187c32b857e804b0004406801d0c9200340018009002a046c04e8442804700340028003000228c4011801500ed008e0008003002228e4002894b001228c47e5898903961a9451e82bf0c1e274c0498c69177e326c0e48dcf1a95007600080030012)) (q (ReplayFast.packedGroup 5 0x5600680030dd60074000c001000600340088015005a008a00ac019000200a415f807900060304008802b022e0094468872f002a123c656801a802b06bc00c400f802a080c0068dfd001d005600a8007005200440158009002a00740018cab0016000c0608609002a001c056803300f2005c3b78dd1022e0094011801fa052006a00ec015002200640038009001602b404c80c10c1200cc03c86450dbe002c0d3807505dd00660058038802b004400480050056002c01c80c10c12007c337824f008d004603080028017000c08b8217002a030414e82671f3a01e40058a9500e202d429d808700660962005c0c30006002c20d8d6d0afd002e14e80031f3a099c10b804b00360224005809500c5003e001801500020c344744003803a182c00780050006004481e9059021600642dc80c1154e07346a681c100f200a41608dad004e00aa00cc00f0032000c82c801d0c16011c0028037154e353403c80810051003e0078003207a042c060801d00560084024402789ce1d5c330873f0e2a0d42010c4130035003e31c8d970006004405d80290012007403c82c3001e009c00d400f800602ec0148d9700120b0c03c801d0066080c0088e8d004611cc32286610d1a1cbc34f87150042010c0d4810f048610cc1b7814502e2105401e800e8043007400180bb07a600a200cc02f0032008401882390062000c81e810b1f42030c01f89fd0082015420880c120b600d4217403f803a00c4001903d0216030c002802517d6030482d80358e2e1cfc59b803f016900c600180c31d82000c061905b0251008600c8003005e030c01082171a8a31fa010c02f0006085c00e8579018202d429d80250916063c1c5802a80330a74001c019005e00740108009000600e2013c14900b9000e30580210066006400882c7021e009c001804d04e201dc01880470d2a031413d8a4e80630b2c15c8147004200cc0278024804f004403c8b230dae1f7c0234021808a00c401c8011003200740158027000a094c01a84e70c1600840008079010625a43ba86c30e7e1c64106808f0302042c1a880c0804f00e4003802900f20afc04186df004e25a433484e70c16016402380751c563c8466a85d907c2014436a85c510060302018c00d004200642d78097147636942bf8057039a00042d780190afe008404b800d162628ec6d280570ac633e401881fb08460d6c25780a100d9015e0518a9a808b0064017403780ae007200cc019000e00a400c80370d4a00dc00d80190182001c03c8039003a01ec021802b057e37da01bc01b003218e40608007015a01e400880330eea1c6400e800908260524087804500fa) (ReplayFast.packedGroup 2 0x829f000200ec000800d0af601ac0018b29216a422c7bf80530c8e032c153837703b206fc3bb88650025000e000811700750006008802b0182169c0008009002a008c019800b00be18240078005000e01e40148003022e00943b78dd1003d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25135 : (runProg 6 (evenMask 217) (s25135,get4 s25135 0) p25135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h80 h82 h84 h90 h91 h94 h104 h109 h114 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u27 := (R u91 Z1341 91)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25135 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4671 u63 63) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1070,(R (R (R Z5778 u63 63) u114 114) u127 127),Z1070,Z1070⟩,⟨Z2044,(R Z7191 u80 80),Z2044,Z2044⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5021 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z1373 91),(R Z6743 u104 104),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2241,(R Z7441 u80 80),Z2241,Z2241⟩,Z3386⟩,⟨⟨(R u65 Z422 65),(R Z5269 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1659,Z6885,Z1659,Z1659⟩,⟨Z2405,Z7699,Z2405,Z2405⟩,Z3671⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5636,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1842 u52 52),Z7026,(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u116 (R (R Z2715 u84 84) u114 114) 116),Z3947⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4731 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1135 7),(R (R Z5816 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2125 121),(R Z7250 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z290,(R Z5064 u84 84),Z290,Z290⟩,⟨(R u91 Z1427 91),Z6773,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2259,(R Z7468 u80 80),Z2259,Z2259⟩,Z3469⟩,⟨⟨Z493,(R Z5301 u114 114),Z493,Z493⟩,⟨Z1724,Z6905,Z1724,Z1724⟩,⟨Z2463,(R Z7742 u28 28),Z2463,Z2463⟩,Z3737⟩,⟨⟨(R u71 Z749 71),(R (R Z5679 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1897 u53 53),Z7061,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u62 Z2783 62),(R Z4145 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4934,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1172 71),(R (R Z5867 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2183 u122 122),(R Z7283 u104 104),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 Z1509 62),Z6815,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2292 u76 76),(R Z7588 u28 28),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3531⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5549,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1762 u114 114),(R Z6935 u80 80),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u121 Z2547 121),Z7772,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3782⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z5724 u63 63) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1950,(R Z7102 u104 104),Z1950,Z1950⟩,(R (R Z2849 u53 53) u63 63),Z4423⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4986,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1210,Z6713,Z1210,Z1210⟩,⟨Z2221,Z7350,Z2221,Z2221⟩,Z3321⟩,⟨⟨(R u7 Z339 7),Z5240,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1606,Z6857,Z1606,Z1606⟩,⟨(R u62 Z2360 62),(R Z7633 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3620⟩,⟨⟨Z652,Z5608,Z652,Z652⟩,⟨Z1813,Z6983,Z1813,Z1813⟩,⟨(R u116 Z2645 116),Z7819,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3860⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R (R Z5752 u63 63) u127 127),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1987 7),Z7145,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u116 Z2909 116),(R (R Z4586 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4690 u63 63) u114 114) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1098 u18 18),(R (R Z5787 u63 63) u127 127),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2053,(R Z7195 u80 80),Z2053,Z2053⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5034 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u91 Z1377 91),Z6748,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2245,(R (R Z7447 u28 28) u80 80),Z2245,Z2245⟩,Z3427⟩,⟨⟨(R Z436 u89 89),Z5275,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u1 Z1674 1),Z6890,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2427 u63 63),Z7709,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3690⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u116 Z1852 116),(R Z7038 u80 80),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u117 Z2746 117),Z4080⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4911 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1143 7),(R Z5830 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2147,(R Z7256 u28 28),Z2147,Z2147⟩,(R u116 Z3105 116)⟩,⟨⟨Z294,(R (R Z5121 u84 84) u114 114),Z294,Z294⟩,⟨Z1459,(R Z6782 u80 80),Z1459,Z1459⟩,⟨Z2269,(R Z7475 u80 80),Z2269,Z2269⟩,Z3501⟩,⟨⟨(R u91 Z538 91),(R (R Z5311 u63 63) u127 127),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1735,(R Z6912 u104 104),Z1735,Z1735⟩,⟨(R Z2480 u64 64),(R (R Z7749 u28 28) u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3754⟩,⟨⟨(R u12 Z771 12),(R Z5693 u114 114),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1924,(R (R Z7072 u28 28) u80 80),Z1924,Z1924⟩,(R u62 Z2790 62),Z4199⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4968,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1187,Z5959,Z1187,Z1187⟩,⟨(R Z2188 u122 122),(R Z7299 u80 80),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u62 Z1520 62),(R Z6839 u28 28),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2308,(R (R Z7592 u28 28) u104 104),Z2308,Z2308⟩,Z3550⟩,⟨⟨Z609,(R (R Z5571 u63 63) u127 127),Z609,Z609⟩,⟨Z1773,(R Z6940 u80 80),Z1773,Z1773⟩,⟨(R Z2581 u52 52),(R Z7782 u104 104),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3823⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1968,Z7122,Z1968,Z1968⟩,(R u117 Z2854 117),Z4475⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5002,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1223,Z6725,Z1223,Z1223⟩,⟨Z2225,Z7364,Z2225,Z2225⟩,Z3335⟩,⟨⟨(R u7 Z343 7),Z5245,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1629 u28 28) u64 64),Z6863,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2367 62),(R Z7651 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3642⟩,⟨⟨Z663,Z5614,Z663,Z663⟩,⟨Z1817,(R Z6992 u28 28),Z1817,Z1817⟩,⟨(R u116 Z2649 116),Z7827,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3864⟩,⟨⟨Z1023,Z5758,Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z7153 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2928 u104 104),Z4614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4707 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 Z1108 82),(R Z5796 u114 114),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u57 Z2086 57),(R Z7199 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3021 57)⟩,⟨⟨Z267,Z5040,Z267,Z267⟩,⟨(R u91 Z1387 91),Z6755,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u12 Z2251 12),(R Z7453 u80 80),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3443⟩,⟨⟨(R u90 Z472 90),Z5283,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u65 Z1695 65),Z6894,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2449 u109 109),(R Z7723 u104 104),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3707⟩,⟨⟨(R u7 Z720 7),(R (R Z5652 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1859,Z7045,Z1859,Z1859⟩,(R u117 Z2761 117),(R Z4098 u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4923,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2161,Z7266,Z2161,Z2161⟩,(R u116 Z3117 116)⟩,⟨⟨(R u7 Z314 7),(R Z5138 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1472,(R Z6786 u80 80),Z1472,Z1472⟩,⟨Z2274,(R (R Z7482 u80 80) u104 104),Z2274,Z2274⟩,Z3512⟩,⟨⟨(R u12 Z550 12),Z5512,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1743,(R Z6922 u28 28),Z1743,Z1743⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z7756 u28 28),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,Z3760⟩,⟨⟨Z778,(R Z5709 u109 109),Z778,Z778⟩,⟨Z1931,(R Z7076 u80 80),Z1931,Z1931⟩,(R u126 (R u117 Z2807 117) 126),(R (R Z4249 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4977,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1195,(R Z6411 u28 28),Z1195,Z1195⟩,⟨Z2200,(R Z7304 u80 80),Z2200,Z2200⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z331 71),Z5222,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1574 u27 27),(R (R Z6843 u28 28) u104 104),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2319,Z7599,Z2319,Z2319⟩,Z3610⟩,⟨⟨Z626,(R (R Z5585 u63 63) u127 127),Z626,Z626⟩,⟨Z1791,(R Z6961 u28 28),Z1791,Z1791⟩,⟨Z2613,(R Z7788 u104 104),Z2613,Z2613⟩,Z3828⟩,⟨⟨(R Z938 u27 27),(R (R Z5737 u63 63) u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1973 u104 104),(R Z7130 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R Z2876 u127 127),Z4508⟩⟩,⟨⟨⟨Z164,Z5009,Z164,Z164⟩,⟨(R Z1230 u84 84),(R Z6733 u80 80),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2233,(R (R Z7413 u28 28) u80 80),Z2233,Z2233⟩,Z3372⟩,⟨⟨(R u71 Z366 71),Z5259,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1637,(R Z6869 u104 104),Z1637,Z1637⟩,⟨(R u126 Z2390 126),Z7674,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3649⟩,⟨⟨Z678,Z5623,Z678,Z678⟩,⟨Z1822,Z7003,Z1822,Z1822⟩,⟨Z2656,Z7850,Z2656,Z2656⟩,Z3874⟩,⟨⟨(R u117 Z1053 117),(R Z5765 u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2018 71),Z7159,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2941 57),(R (R Z4627 u109 109) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4727 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z1121 82),(R (R (R Z5806 u63 63) u114 114) u127 127),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u121 Z2112 121),Z7239,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3058 121)⟩,⟨⟨Z271,(R (R Z5050 u63 63) u127 127),Z271,Z271⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z6759 u104 104),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R u12 Z2255 12),(R Z7458 u80 80),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3452⟩,⟨⟨Z484,(R Z5292 u114 114),Z484,Z484⟩,⟨(R u65 Z1703 65),Z6898,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z7735 u28 28),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3713⟩,⟨⟨(R u71 Z742 71),Z5667,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,Z7049,Z1871,Z1871⟩,(R (R u117 Z2769 117) u125 125),Z4116⟩⟩,⟨⟨⟨Z35,(R Z4929 u109 109),Z35,Z35⟩,⟨(R u71 Z1165 71),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2173,Z7274,Z2173,Z2173⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z6790 u80 80),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨Z2282,Z7570,Z2282,Z2282⟩,Z3522⟩,⟨⟨(R u12 Z557 12),Z5539,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1756,Z6926,Z1756,Z1756⟩,⟨Z2507,(R Z7765 u28 28),Z2507,Z2507⟩,Z3775⟩,⟨⟨(R u1 Z825 1),Z5714,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1943,(R Z7097 u28 28),Z1943,Z1943⟩,Z2825,Z4402⟩⟩,⟨⟨⟨Z88,Z4982,Z88,Z88⟩,⟨Z1202,(R Z6547 u28 28),Z1202,Z1202⟩,⟨Z2209,Z7337,Z2209,Z2209⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z335 7),Z5235,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1585 91),Z6848,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u62 Z2351 62),Z7612,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3616⟩,⟨⟨(R Z647 u109 109),(R Z5602 u114 114),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1797,(R Z6972 u28 28),Z1797,Z1797⟩,⟨(R u116 Z2640 116),Z7804,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3837⟩,⟨⟨(R u91 Z954 91),Z5745,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1977,Z7138,Z1977,Z1977⟩,(R (R Z2900 u52 52) u64 64),Z4518⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5016,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1234 u84 84),Z6739,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2237,(R (R Z7434 u28 28) u80 80),Z2237,Z2237⟩,Z3380⟩,⟨⟨(R u1 Z392 1),Z5265,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1654 u94 94),(R Z6874 u104 104),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2396 u109 109),(R Z7693 u28 28),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3663⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5630 u109 109),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1829,Z7019,Z1829,Z1829⟩,(R u116 Z2698 116),Z3878⟩,⟨⟨Z1060,Z5769,Z1060,Z1060⟩,⟨(R u71 Z2023 71),(R Z7166 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2946 57),(R (R (R Z4647 u63 63) u109 109) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4674 u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1076,Z5781,Z1076,Z1076⟩,⟨Z2047,(R (R Z7192 u28 28) u80 80),Z2047,Z2047⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5027,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z1374 91),Z6744,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2242,(R (R Z7444 u28 28) u80 80),Z2242,Z2242⟩,Z3388⟩,⟨⟨(R u65 Z424 65),Z5270,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1663 1),(R Z6886 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2412,(R Z7700 u104 104),Z2412,Z2412⟩,Z3674⟩,⟨⟨Z705,(R (R Z5637 u63 63) u127 127),Z705,Z705⟩,⟨Z1846,(R Z7028 u104 104),Z1846,Z1846⟩,(R u116 (R (R Z2716 u84 84) u114 114) 116),Z4055⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4732 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1137 7),(R Z5821 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2131 u109 109),(R Z7251 u28 28),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨Z291,(R (R Z5067 u84 84) u114 114),Z291,Z291⟩,⟨(R u90 Z1433 90),Z6775,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u12 Z2260 12),(R (R Z7469 u80 80) u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3472⟩,⟨⟨(R u12 Z500 12),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1726,(R Z6907 u28 28),Z1726,Z1726⟩,⟨Z2472,(R (R Z7743 u28 28) u104 104),Z2472,Z2472⟩,Z3738⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u117 Z1900 117),Z7062,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u62 Z2786 62),(R (R (R Z4185 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4935,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1174 71),(R (R Z5868 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2185 u122 122),Z7287,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u62 Z1510 62),Z6823,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2293 u76 76),(R Z7589 u28 28),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3534⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z5550 u63 63) u127 127),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R Z1763 u114 114),(R Z6937 u80 80),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u121 Z2548 121),Z7776,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3783⟩,⟨⟨(R u65 Z849 65),(R Z5725 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1955,Z7112,Z1955,Z1955⟩,(R Z2850 u63 63),(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4989,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1212,Z6715,Z1212,Z1212⟩,⟨Z2222,(R Z7353 u28 28),Z2222,Z2222⟩,Z3326⟩,⟨⟨(R u7 Z340 7),(R Z5241 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1608,(R Z6858 u104 104),Z1608,Z1608⟩,⟨(R u62 Z2362 62),Z7637,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3632⟩,⟨⟨Z653,(R Z5609 u109 109),Z653,Z653⟩,⟨Z1814,Z6986,Z1814,Z1814⟩,⟨(R u116 Z2646 116),Z7820,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3861⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5753 u109 109),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1990 7),Z7146,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u116 Z2911 116),(R (R Z4587 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4691 u63 63) u114 114) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1100,(R (R Z5788 u63 63) u127 127),Z1100,Z1100⟩,⟨Z2054,(R Z7196 u80 80),Z2054,Z2054⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u91 Z1384 91),(R Z6749 u80 80),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u12 Z2246 12),(R (R Z7449 u28 28) u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3428⟩,⟨⟨Z440,(R (R Z5276 u63 63) u127 127),Z440,Z440⟩,⟨(R u65 Z1689 65),(R Z6891 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2432,Z7712,Z2432,Z2432⟩,Z3691⟩,⟨⟨(R u7 Z714 7),(R (R Z5646 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1853,Z7042,Z1853,Z1853⟩,(R u117 Z2755 117),Z4082⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4913 u84 84) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1145 7),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,Z7259,Z2151,Z2151⟩,(R u116 Z3114 116)⟩,⟨⟨Z295,(R Z5125 u84 84),Z295,Z295⟩,⟨Z1461,(R (R Z6783 u28 28) u80 80),Z1461,Z1461⟩,⟨Z2270,(R Z7476 u80 80),Z2270,Z2270⟩,Z3503⟩,⟨⟨(R Z541 u76 76),(R (R Z5312 u63 63) u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1736,Z6913,Z1736,Z1736⟩,⟨Z2481,(R Z7750 u28 28),Z2481,Z2481⟩,Z3756⟩,⟨⟨Z774,(R (R (R Z5697 u63 63) u114 114) u127 127),Z774,Z774⟩,⟨Z1925,(R Z7073 u80 80),Z1925,Z1925⟩,(R u62 Z2792 62),Z4207⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4969,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1189,Z6055,Z1189,Z1189⟩,⟨Z2189,(R Z7300 u80 80),Z2189,Z2189⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z328 71),(R Z5190 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1553,(R Z6840 u28 28),Z1553,Z1553⟩,⟨Z2310,(R Z7593 u28 28),Z2310,Z2310⟩,Z3589⟩,⟨⟨Z615,(R (R (R Z5576 u63 63) u114 114) u127 127),Z615,Z615⟩,⟨Z1787,(R (R Z6941 u80 80) u104 104),Z1787,Z1787⟩,⟨(R (R Z2582 u18 18) u52 52),Z7783,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3824⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z5732 u114 114),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1969,(R Z7123 u104 104),Z1969,Z1969⟩,(R u117 Z2855 117),Z4477⟩⟩,⟨⟨⟨Z141,Z5005,Z141,Z141⟩,⟨Z1224,(R Z6726 u104 104),Z1224,Z1224⟩,⟨Z2226,(R Z7388 u104 104),Z2226,Z2226⟩,Z3337⟩,⟨⟨(R u7 Z344 7),(R (R Z5246 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1630 u64 64),(R Z6864 u104 104),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u62 Z2368 62),Z7661,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3644⟩,⟨⟨Z667,Z5615,Z667,Z667⟩,⟨Z1818,(R Z6993 u28 28),Z1818,Z1818⟩,⟨Z2651,(R Z7833 u104 104),Z2651,Z2651⟩,Z3866⟩,⟨⟨(R Z1046 u53 53),Z5759,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1996 7),Z7154,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2938 57),(R (R Z4618 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4708 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1109 82),Z5800,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u57 Z2089 57),(R Z7217 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3046 121)⟩,⟨⟨Z268,(R (R Z5041 u63 63) u127 127),Z268,Z268⟩,⟨(R u91 (R Z1388 u89 89) 91),Z6756,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R u12 Z2252 12),(R Z7455 u80 80),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3446⟩,⟨⟨Z473,(R (R Z5284 u63 63) u127 127),Z473,Z473⟩,⟨(R u65 Z1698 65),Z6895,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2450 u109 109) u127 127),Z7727,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3708⟩,⟨⟨(R u7 Z722 7),Z5658,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 Z1860 116),Z7046,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u117 Z2764 117),(R Z4100 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4924,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1158 71),(R (R Z5846 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2162,(R Z7267 u104 104),Z2162,Z2162⟩,(R Z3120 u122 122)⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1473,(R Z6787 u80 80),Z1473,Z1473⟩,⟨Z2276,(R Z7483 u80 80),Z2276,Z2276⟩,Z3515⟩,⟨⟨(R u12 Z551 12),(R Z5515 u114 114),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1749,Z6923,Z1749,Z1749⟩,⟨(R (R Z2504 u80 80) u104 104),(R (R Z7759 u28 28) u104 104),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3762⟩,⟨⟨Z782,Z5710,Z782,Z782⟩,⟨Z1936,(R (R Z7077 u80 80) u104 104),Z1936,Z1936⟩,(R u126 Z2812 126),(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4978 u63 63) u127 127),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1197,(R Z6493 u28 28),Z1197,Z1197⟩,⟨Z2204,(R Z7322 u28 28),Z2204,Z2204⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z332 71),(R Z5229 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z6844 u28 28),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨Z2320,Z7601,Z2320,Z2320⟩,Z3611⟩,⟨⟨Z628,(R (R Z5586 u63 63) u127 127),Z628,Z628⟩,⟨Z1793,Z6965,Z1793,Z1793⟩,⟨Z2632,Z7791,Z2632,Z2632⟩,Z3829⟩,⟨⟨Z940,(R Z5740 u114 114),Z940,Z940⟩,⟨(R Z1974 u104 104),(R Z7131 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2878,(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨Z180,Z5010,Z180,Z180⟩,⟨(R Z1231 u84 84),Z6735,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2234,(R Z7417 u80 80),Z2234,Z2234⟩,Z3373⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5260 u109 109),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1639,Z6870,Z1639,Z1639⟩,⟨(R u126 Z2391 126),(R Z7689 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3651⟩,⟨⟨Z683,(R (R Z5624 u63 63) u127 127),Z683,Z683⟩,⟨Z1823,(R Z7004 u104 104),Z1823,Z1823⟩,Z2657,Z3875⟩,⟨⟨Z1054,(R Z5766 u109 109),Z1054,Z1054⟩,⟨(R u71 Z2019 71),Z7160,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2942 57),(R Z4630 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4728 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1126 u94 94),(R (R Z5810 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2117 121),Z7242,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨Z287,(R (R Z5055 u63 63) u127 127),Z287,Z287⟩,⟨(R u91 (R Z1393 u89 89) 91),Z6760,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2256,(R Z7461 u80 80),Z2256,Z2256⟩,Z3454⟩,⟨⟨(R u90 Z485 90),Z5296,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1704 65),Z6900,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,(R (R Z7736 u28 28) u104 104),Z2454,Z2454⟩,Z3715⟩,⟨⟨(R u71 Z745 71),Z5670,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1893,Z7050,Z1893,Z1893⟩,(R (R u117 Z2770 117) u125 125),(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4930,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1167 71),(R Z5860 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2175,(R Z7278 u104 104),Z2175,Z2175⟩,(R u62 Z3182 62)⟩,⟨⟨(R u71 Z319 71),(R Z5163 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6792 u80 80),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2285,Z7572,Z2285,Z2285⟩,Z3524⟩,⟨⟨(R u12 Z559 12),(R (R Z5541 u63 63) u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1759 u114 114),(R Z6927 u104 104),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u57 Z2509 57),Z7769,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3776⟩,⟨⟨(R u1 Z827 1),Z5715,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1945,Z7098,Z1945,Z1945⟩,Z2832,Z4416⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4983 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1205,Z6577,Z1205,Z1205⟩,⟨Z2217,(R Z7338 u104 104),Z2217,Z2217⟩,(R Z3315 u127 127)⟩,⟨⟨(R u7 Z336 7),Z5236,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1590 91),Z6850,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u62 Z2354 62),(R Z7618 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3617⟩,⟨⟨(R Z649 u109 109),Z5605,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1799,Z6976,Z1799,Z1799⟩,⟨(R u116 Z2642 116),(R Z7808 u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3854⟩,⟨⟨(R u91 Z958 91),(R (R Z5746 u63 63) u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1981 7),Z7139,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2904 u52 52) u64 64),(R (R Z4549 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z5018,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z6740,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2238,(R Z7438 u80 80),Z2238,Z2238⟩,Z3382⟩,⟨⟨(R u1 Z398 1),Z5266,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6878,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2401,(R Z7696 u28 28),Z2401,Z2401⟩,Z3665⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R (R Z5631 u63 63) u109 109) u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1831,(R Z7022 u104 104),Z1831,Z1831⟩,(R u116 Z2700 116),Z3879⟩,⟨⟨(R u117 Z1062 117),Z5772,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2024 u104 104),Z7167,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u57 Z2947 57),(R (R (R Z4648 u63 63) u109 109) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4686 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1079,(R (R Z5782 u63 63) u127 127),Z1079,Z1079⟩,⟨Z2048,(R Z7193 u80 80),Z2048,Z2048⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5030 u109 109) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z1375 91),Z6745,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2243,(R (R Z7445 u28 28) u80 80),Z2243,Z2243⟩,Z3390⟩,⟨⟨(R u65 Z428 65),(R Z5271 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1666 1),Z6888,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2423,Z7701,Z2423,Z2423⟩,Z3675⟩,⟨⟨(R u7 Z707 7),(R Z5640 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u116 Z1847 116),(R Z7030 u104 104),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u116 (R Z2717 u84 84) 116),Z4074⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4904 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,(R Z7253 u28 28),Z2136,Z2136⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z292,(R Z5071 u84 84),Z292,Z292⟩,⟨Z1447,Z6776,Z1447,Z1447⟩,⟨(R u12 Z2261 12),(R Z7470 u80 80),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3498⟩,⟨⟨(R Z519 u27 27),(R (R Z5306 u63 63) u127 127),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1729,Z6909,Z1729,Z1729⟩,⟨(R Z2475 u64 64),(R Z7747 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3741⟩,⟨⟨(R Z754 u80 80),Z5691,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u117 Z1903 117),(R Z7063 u104 104),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u62 Z2787 62),(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4936 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1175 71),(R (R Z5872 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2186 u122 122),(R Z7295 u80 80),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u71 Z325 71),(R (R Z5180 u84 84) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u62 Z1515 62),(R Z6829 u28 28),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2294 u76 76),(R Z7590 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3545⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5557,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R Z1764 u114 114),(R Z6938 u80 80),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7777 u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3789⟩,⟨⟨(R u65 Z853 65),(R (R Z5726 u109 109) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1956,Z7119,Z1956,Z1956⟩,(R (R Z2851 u53 53) u63 63),(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4990 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1217,(R Z6716 u80 80),Z1217,Z1217⟩,⟨Z2223,(R Z7356 u28 28),Z2223,Z2223⟩,Z3328⟩,⟨⟨(R u7 Z341 7),Z5242,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1614,Z6859,Z1614,Z1614⟩,⟨(R u62 Z2364 62),(R Z7645 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3633⟩,⟨⟨Z654,Z5610,Z654,Z654⟩,⟨Z1815,(R Z6987 u104 104),Z1815,Z1815⟩,⟨(R u116 Z2647 116),Z7822,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3862⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z5754,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1992 7),(R Z7147 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u116 Z2917 116),(R (R Z4588 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4692 u63 63) u114 114) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1102 u18 18),(R Z5794 u109 109),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2055,(R (R Z7197 u80 80) u104 104),Z2055,Z2055⟩,Z3018⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5036 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u91 Z1385 91),Z6753,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2248,(R (R Z7450 u28 28) u80 80),Z2248,Z2248⟩,Z3433⟩,⟨⟨(R u12 Z444 12),Z5278,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u65 Z1692 65),Z6892,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2434,(R Z7718 u104 104),Z2434,Z2434⟩,Z3694⟩,⟨⟨(R u7 Z716 7),Z5650,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 Z1854 116),(R Z7043 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u117 Z2757 117),Z4084⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4914 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2157,Z7261,Z2157,Z2157⟩,(R u116 Z3115 116)⟩,⟨⟨Z296,(R (R (R Z5126 u63 63) u84 84) u127 127),Z296,Z296⟩,⟨Z1464,(R Z6784 u80 80),Z1464,Z1464⟩,⟨Z2271,(R Z7478 u80 80),Z2271,Z2271⟩,Z3505⟩,⟨⟨(R u12 Z547 12),Z5510,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1739,(R Z6917 u80 80),Z1739,Z1739⟩,⟨Z2486,(R (R Z7754 u28 28) u104 104),Z2486,Z2486⟩,Z3757⟩,⟨⟨(R u12 Z775 12),(R (R Z5706 u63 63) u127 127),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1928,(R Z7074 u80 80),Z1928,Z1928⟩,(R u126 (R u117 Z2800 117) 126),Z4227⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4970,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1191,(R Z6111 u80 80),Z1191,Z1191⟩,⟨Z2194,(R Z7301 u80 80),Z2194,Z2194⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1555,(R Z6841 u28 28),Z1555,Z1555⟩,⟨Z2316,(R Z7594 u28 28),Z2316,Z2316⟩,Z3591⟩,⟨⟨Z620,(R (R Z5580 u63 63) u127 127),Z620,Z620⟩,⟨Z1788,(R Z6942 u80 80),Z1788,Z1788⟩,⟨(R (R Z2584 u18 18) u52 52),Z7784,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3825⟩,⟨⟨(R (R (R u82 Z913 82) u84 84) u114 114),Z5735,(R (R (R u82 Z913 82) u84 84) u114 114),(R (R (R u82 Z913 82) u84 84) u114 114)⟩,⟨(R Z1971 u104 104),Z7124,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u117 Z2863 117),Z4485⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z5006 u114 114),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1228,Z6731,Z1228,Z1228⟩,⟨Z2228,(R Z7389 u104 104),Z2228,Z2228⟩,Z3351⟩,⟨⟨(R u71 Z361 71),(R (R Z5257 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6865,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2386 126),Z7667,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3645⟩,⟨⟨Z675,(R (R Z5616 u63 63) u127 127),Z675,Z675⟩,⟨Z1819,(R Z6995 u28 28),Z1819,Z1819⟩,⟨Z2652,(R Z7834 u104 104),Z2652,Z2652⟩,Z3868⟩,⟨⟨(R Z1047 u53 53),(R (R Z5760 u63 63) u127 127),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1997 7),Z7157,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2939 57),(R (R Z4619 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4724,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1114 82),(R (R Z5801 u63 63) u127 127),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u57 Z2091 57),Z7221,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z3047 121)⟩,⟨⟨Z269,(R Z5044 u114 114),Z269,Z269⟩,⟨(R u91 (R Z1389 u89 89) 91),Z6757,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2253,(R (R Z7456 u80 80) u104 104),Z2253,Z2253⟩,Z3449⟩,⟨⟨(R u90 Z476 90),(R Z5290 u109 109),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1700 65),(R Z6896 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7733 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3710⟩,⟨⟨(R u7 Z723 7),(R (R Z5662 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u116 Z1864 116),Z7047,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R (R u117 Z2766 117) u125 125),Z4102⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4926,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1161 71),(R (R Z5851 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2166,Z7272,Z2166,Z2166⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z316 7),(R Z5148 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1487,(R (R Z6788 u80 80) u104 104),Z1487,Z1487⟩,⟨Z2279,(R Z7485 u80 80),Z2279,Z2279⟩,Z3519⟩,⟨⟨(R u12 Z553 12),Z5519,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1751,Z6924,Z1751,Z1751⟩,⟨(R (R Z2505 u80 80) u104 104),(R (R Z7760 u28 28) u104 104),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,Z3763⟩,⟨⟨Z811,(R Z5711 u114 114),Z811,Z811⟩,⟨Z1937,(R Z7078 u80 80),Z1937,Z1937⟩,(R u126 Z2813 126),(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4980,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1199,(R Z6495 u28 28),Z1199,Z1199⟩,⟨Z2206,Z7326,Z2206,Z2206⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z333 71),Z5233,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z6845 u28 28),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2321,Z7606,Z2321,Z2321⟩,Z3613⟩,⟨⟨Z631,(R (R Z5597 u63 63) u127 127),Z631,Z631⟩,⟨Z1794,Z6968,Z1794,Z1794⟩,⟨Z2633,(R Z7798 u104 104),Z2633,Z2633⟩,Z3830⟩,⟨⟨(R Z941 u27 27),(R Z5741 u114 114),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1975,(R (R Z7132 u28 28) u104 104),Z1975,Z1975⟩,Z2888,(R (R Z4512 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5011 u63 63) u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1232,Z6737,Z1232,Z1232⟩,⟨Z2235,(R Z7419 u80 80),Z2235,Z2235⟩,Z3375⟩,⟨⟨Z387,Z5261,Z387,Z387⟩,⟨Z1641,Z6871,Z1641,Z1641⟩,⟨(R u126 Z2393 126),(R Z7690 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3658⟩,⟨⟨Z685,(R Z5625 u109 109),Z685,Z685⟩,⟨Z1825,Z7005,Z1825,Z1825⟩,Z2665,Z3876⟩,⟨⟨(R u117 Z1056 117),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2021 71),Z7162,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2943 57),(R (R (R Z4645 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4729 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,Z5814,Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z7248 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨Z288,(R (R Z5056 u63 63) u127 127),Z288,Z288⟩,⟨(R u91 (R u90 Z1421 90) 91),Z6761,(R u91 (R u90 Z1421 90) 91),(R u91 (R u90 Z1421 90) 91)⟩,⟨(R u12 Z2257 12),(R (R Z7463 u80 80) u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3456⟩,⟨⟨(R u90 Z486 90),(R (R Z5297 u63 63) u127 127),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1706,Z6901,Z1706,Z1706⟩,⟨Z2459,(R Z7737 u28 28),Z2459,Z2459⟩,Z3733⟩,⟨⟨(R u71 Z746 71),(R (R Z5671 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1894 u53 53),Z7059,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R (R u117 Z2771 117) u125 125),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4931 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1169 71),(R (R (R Z5861 u63 63) u114 114) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,Z7279,Z2177,Z2177⟩,(R u62 Z3183 62)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z6808 u28 28),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R Z2290 u76 76),(R Z7578 u28 28),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3525⟩,⟨⟨(R u12 Z561 12),Z5544,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1760,Z6929,Z1760,Z1760⟩,⟨(R u57 Z2515 57),Z7770,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3778⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z5716 u63 63) u127 127),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1948,Z7100,Z1948,Z1948⟩,(R (R Z2847 u53 53) u63 63),(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4984,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1206,Z6579,Z1206,Z1206⟩,⟨Z2219,Z7340,Z2219,Z2219⟩,Z3318⟩,⟨⟨(R u7 Z337 7),Z5237,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1591 91),Z6852,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u62 Z2356 62),Z7619,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3618⟩,⟨⟨(R Z650 u109 109),Z5606,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1805,Z6978,Z1805,Z1805⟩,⟨(R u116 Z2643 116),Z7812,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3858⟩,⟨⟨(R Z966 u84 84),Z5750,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1984 7),(R Z7140 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u116 Z2905 116),(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨Z194,Z5019,Z194,Z194⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z6741,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2239,(R (R Z7439 u80 80) u104 104),Z2239,Z2239⟩,Z3384⟩,⟨⟨(R u65 Z415 65),(R (R Z5267 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1656 u80 80) u94 94),Z6882,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2402,Z7697,Z2402,Z2402⟩,Z3668⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5632 u114 114),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1833,Z7023,Z1833,Z1833⟩,(R u116 Z2709 116),Z3881⟩,⟨⟨(R u117 Z1064 117),(R (R Z5773 u63 63) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2035,Z7169,Z2035,Z2035⟩,(R u57 Z2948 57),Z4663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4688 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1097 u18 18),Z5786,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2052,(R Z7194 u80 80),Z2052,Z2052⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5033 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u91 Z1376 91),Z6747,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2244,(R (R Z7446 u28 28) u80 80),Z2244,Z2244⟩,Z3425⟩,⟨⟨(R u65 Z431 65),Z5274,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1672 1),Z6889,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2426 u63 63),Z7706,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3689⟩,⟨⟨(R u7 Z710 7),(R Z5641 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1848,Z7035,Z1848,Z1848⟩,(R u116 (R (R Z2718 u84 84) u114 114) 116),Z4078⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4910 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,(R Z7254 u28 28),Z2145,Z2145⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨Z293,(R (R (R Z5072 u63 63) u84 84) u127 127),Z293,Z293⟩,⟨Z1455,(R Z6780 u80 80),Z1455,Z1455⟩,⟨(R u12 Z2262 12),(R (R Z7474 u80 80) u104 104),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3500⟩,⟨⟨(R u91 Z535 91),Z5310,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1734,Z6911,Z1734,Z1734⟩,⟨(R Z2477 u64 64),(R Z7748 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3750⟩,⟨⟨(R u12 Z770 12),(R (R Z5692 u63 63) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1919 u109 109),(R Z7071 u80 80),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u62 Z2789 62),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4966,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1182,Z5957,Z1182,Z1182⟩,⟨(R Z2187 u122 122),(R Z7298 u80 80),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u62 Z1516 62),Z6833,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2299,(R Z7591 u28 28),Z2299,Z2299⟩,Z3547⟩,⟨⟨Z599,(R (R (R Z5565 u63 63) u109 109) u127 127),Z599,Z599⟩,⟨Z1765,(R Z6939 u80 80),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7778,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3822⟩,⟨⟨(R u65 Z856 65),(R Z5730 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,Z7121,Z1957,Z1957⟩,(R u117 Z2852 117),Z4471⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5001 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1222,Z6723,Z1222,Z1222⟩,⟨Z2224,(R (R Z7357 u28 28) u104 104),Z2224,Z2224⟩,Z3333⟩,⟨⟨(R u7 Z342 7),Z5244,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6860,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2365 62),(R Z7646 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3635⟩,⟨⟨Z657,(R Z5611 u114 114),Z657,Z657⟩,⟨Z1816,Z6989,Z1816,Z1816⟩,⟨(R u116 Z2648 116),(R Z7823 u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3863⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5755 u114 114),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1993 7),Z7152,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u116 Z2922 116),Z4602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4706 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 Z1103 82),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2083,(R Z7198 u80 80),Z2083,Z2083⟩,(R u57 Z3020 57)⟩,⟨⟨Z247,Z5037,Z247,Z247⟩,⟨(R u91 Z1386 91),(R Z6754 u28 28),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u12 Z2249 12),(R (R Z7452 u28 28) u80 80),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3437⟩,⟨⟨(R u12 Z453 12),Z5282,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u65 Z1694 65),Z6893,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2448 u109 109) u127 127),Z7719,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3696⟩,⟨⟨(R u7 Z719 7),(R (R Z5651 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u116 Z1858 116),Z7044,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u117 Z2758 117),Z4086⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2159,Z7265,Z2159,Z2159⟩,Z3116⟩,⟨⟨Z298,(R (R (R Z5137 u63 63) u84 84) u127 127),Z298,Z298⟩,⟨Z1471,(R Z6785 u80 80),Z1471,Z1471⟩,⟨Z2273,(R (R Z7479 u80 80) u104 104),Z2273,Z2273⟩,Z3506⟩,⟨⟨(R u12 Z548 12),Z5511,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1740,Z6920,Z1740,Z1740⟩,⟨(R Z2501 u104 104),(R Z7755 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3759⟩,⟨⟨(R u12 Z777 12),(R (R Z5707 u63 63) u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1930,(R Z7075 u80 80),Z1930,Z1930⟩,(R u126 (R u117 Z2806 117) 126),Z4243⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4973 u114 114),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1193,Z6127,Z1193,Z1193⟩,⟨Z2198,(R (R Z7302 u80 80) u104 104),Z2198,Z2198⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1556,(R Z6842 u28 28),Z1556,Z1556⟩,⟨Z2318,(R Z7596 u28 28),Z2318,Z2318⟩,Z3608⟩,⟨⟨Z625,Z5584,Z625,Z625⟩,⟨Z1790,(R Z6945 u80 80),Z1790,Z1790⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z7787 u104 104),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3827⟩,⟨⟨Z917,Z5736,Z917,Z917⟩,⟨(R Z1972 u104 104),(R Z7128 u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u117 Z2864 117),Z4486⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5007,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1229 u84 84),Z6732,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2230,Z7396,Z2230,Z2230⟩,Z3353⟩,⟨⟨(R u71 Z363 71),Z5258,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6866,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2388 126),(R Z7673 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3647⟩,⟨⟨Z676,(R Z5617 u109 109),Z676,Z676⟩,⟨Z1820,(R (R Z6996 u28 28) u104 104),Z1820,Z1820⟩,⟨Z2655,(R Z7845 u104 104),Z2655,Z2655⟩,Z3873⟩,⟨⟨(R Z1049 u53 53),(R Z5761 u109 109),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2016 71),(R Z7158 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2940 57),(R (R Z4620 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4726 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z1115 82),(R Z5805 u114 114),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u57 Z2095 57),Z7232,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨Z270,(R (R (R Z5046 u63 63) u114 114) u127 127),Z270,Z270⟩,⟨(R u91 (R Z1390 u89 89) 91),Z6758,(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2254,(R Z7457 u80 80),Z2254,Z2254⟩,Z3451⟩,⟨⟨(R u90 Z483 90),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1701 65),Z6897,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2452 u127 127),(R Z7734 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3712⟩,⟨⟨(R u7 Z725 7),Z5663,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1866 u104 104),(R Z7048 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R (R u117 Z2767 117) u125 125),Z4114⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4927,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1163 71),(R (R Z5852 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,(R Z7273 u104 104),Z2171,Z2171⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z317 7),(R Z5155 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z6789 u80 80),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2280,(R Z7568 u28 28),Z2280,Z2280⟩,Z3521⟩,⟨⟨(R u12 Z555 12),(R (R Z5520 u63 63) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1753,Z6925,Z1753,Z1753⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z7763 u28 28),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,Z3764⟩,⟨⟨(R u1 Z823 1),Z5712,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1942,(R Z7079 u80 80),Z1942,Z1942⟩,(R u126 Z2818 126),(R Z4398 u114 114)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4981,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1200,(R Z6545 u28 28),Z1200,Z1200⟩,⟨Z2207,(R Z7333 u28 28),Z2207,Z2207⟩,(R u126 Z3305 126)⟩,⟨⟨Z334,(R (R Z5234 u63 63) u127 127),Z334,Z334⟩,⟨(R u91 Z1580 91),(R Z6847 u28 28),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2348,Z7609,Z2348,Z2348⟩,Z3615⟩,⟨⟨Z646,Z5598,Z646,Z646⟩,⟨Z1796,Z6971,Z1796,Z1796⟩,⟨(R Z2634 u52 52),Z7799,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3833⟩,⟨⟨(R Z943 u27 27),(R (R (R Z5742 u63 63) u114 114) u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1976 u104 104),Z7137,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R Z2899 u52 52) u64 64),Z4514⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5012,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1233 u84 84),(R Z6738 u28 28),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2236,(R Z7428 u80 80),Z2236,Z2236⟩,Z3378⟩,⟨⟨(R u1 Z389 1),(R Z5262 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1650,Z6873,Z1650,Z1650⟩,⟨(R u126 Z2394 126),(R Z7691 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3661⟩,⟨⟨Z687,(R (R Z5626 u109 109) u114 114),Z687,Z687⟩,⟨Z1827,Z7016,Z1827,Z1827⟩,(R u116 Z2697 116),Z3877⟩,⟨⟨(R u117 Z1058 117),(R Z5768 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2022 71),(R Z7163 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2945 57),(R (R (R Z4646 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4730 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1132 7),(R (R Z5815 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2123 121),(R Z7249 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3071⟩,⟨⟨Z289,(R Z5063 u84 84),Z289,Z289⟩,⟨(R u91 (R u90 Z1424 90) 91),(R Z6764 u80 80),(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨(R u12 Z2258 12),(R Z7464 u80 80),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3458⟩,⟨⟨(R Z488 u76 76),(R Z5300 u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1712,(R Z6902 u80 80),Z1712,Z1712⟩,⟨Z2461,(R Z7741 u28 28),Z2461,Z2461⟩,Z3735⟩,⟨⟨(R u71 Z748 71),Z5673,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1895 u53 53),Z7060,(R Z1895 u53 53),(R Z1895 u53 53)⟩,Z2772,(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4932,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1171 71),(R (R (R Z5862 u63 63) u114 114) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,Z7280,Z2180,Z2180⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z321 71),(R (R Z5165 u84 84) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u62 Z1504 62),Z6812,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2291 u76 76),Z7582,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3528⟩,⟨⟨(R u12 Z564 12),Z5546,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1761 u114 114),(R Z6934 u80 80),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7771 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3780⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5722,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1949,Z7101,Z1949,Z1949⟩,(R Z2848 u53 53),Z4422⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4985 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1207,(R Z6611 u104 104),Z1207,Z1207⟩,⟨Z2220,Z7347,Z2220,Z2220⟩,Z3319⟩,⟨⟨(R u7 Z338 7),(R Z5239 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1603 u127 127),Z6856,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u62 Z2358 62),Z7620,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3619⟩,⟨⟨(R Z651 u109 109),(R (R Z5607 u63 63) u127 127),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1808,Z6979,Z1808,Z1808⟩,⟨(R u116 Z2644 116),(R Z7818 u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3859⟩,⟨⟨Z976,(R (R Z5751 u63 63) u127 127),Z976,Z976⟩,⟨(R u7 Z1986 7),Z7141,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2908,Z4570⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5020 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z1372 91),Z6742,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2240,(R Z7440 u80 80),Z2240,Z2240⟩,Z3385⟩,⟨⟨(R u65 Z418 65),Z5268,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1658 u80 80) u94 94),Z6884,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2403,Z7698,Z2403,Z2403⟩,Z3670⟩,⟨⟨(R Z703 u94 94),Z5633,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1836,Z7024,Z1836,Z1836⟩,(R u116 (R (R Z2714 u84 84) u114 114) 116),(R Z3903 u84 84)⟩,⟨⟨(R u117 Z1067 117),(R Z5777 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2042,Z7184,Z2042,Z2042⟩,(R u121 Z2955 121),(R (R Z4670 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25135 ok25135)
