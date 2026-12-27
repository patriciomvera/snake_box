import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s31137 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963880280480464968) (lf 57349) (lf 57349)) (node (lf 7449468967) (lf 13690830892) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632852) (lf 15435874394) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958549) (lf 8560262110191096102934) (lf 958549) (lf 958549))) (node (node (lf 1695879) (lf 1053928081825562652) (lf 1695879) (lf 1695879)) (node (lf 1515703) (lf 9150548930943806783542) (lf 1515703) (lf 1515703)) (node (lf 104576584816600607743361050) (lf 1130496974890811412) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178765) (lf 1071978769453793374) (lf 3178765) (lf 3178765))) (node (node (lf 1777815) (lf 8855473069064303984668) (lf 1777815) (lf 1777815)) (node (lf 15235326147) (lf 8633995066380284166208) (lf 15235326147) (lf 15235326147)) (node (lf 65428391780391) (lf 1130534360165761072) (lf 65428391780391) (lf 65428391780391)) (lf 3260743)) (node (node (lf 15100780689) (lf 117653784674344) (lf 15100780689) (lf 15100780689)) (node (lf 129206509461699) (lf 954875277229064268) (lf 129206509461699) (lf 129206509461699)) (node (lf 13429734148749316948012) (lf 1044936277747367944) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3473785))) (node (node (node (lf 872488965) (lf 1008923973335646294) (lf 872488965) (lf 872488965)) (node (lf 35737416605737) (lf 1080990361923141676) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641372183) (lf 136354877866086) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693419988264583272) (lf 101166210400294) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11879456905) (lf 1080949679992553500) (lf 11879456905) (lf 11879456905)) (node (lf 94905178124558541550665770) (lf 918839882200645690) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832803997) (lf 1130525562327777302) (lf 14832803997) (lf 14832803997)) (lf 3211543)) (node (node (lf 50031738707987) (lf 136347495268392) (lf 50031738707987) (lf 50031738707987)) (node (lf 13758963909) (lf 8486511185782886891584) (lf 13758963909) (lf 13758963909)) (node (lf 1908841) (lf 1130534361105285182) (lf 1908841) (lf 1908841)) (lf 3391829)) (node (node (lf 88859811120685952419553286) (lf 15704342568) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1062970472097464516) (lf 9150593979034708475980) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192090799) (lf 8781623031379431981064) (lf 132507192090799) (lf 132507192090799)) (lf 819740903148535836))) (node (node (node (lf 9740205138888510980100) (lf 1080990363466727526) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3691405347) (lf 1080963973643714614) (lf 3691405347) (lf 3691405347)) (node (lf 66526426882121) (lf 1130488177992351752) (lf 66526426882121) (lf 66526426882121)) (node (lf 14020074998952721350716) (lf 7453340383171314171946) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 46731190509587) (lf 900805693421453340) (lf 46731190509587) (lf 46731190509587)) (node (lf 11732417495893667069982) (lf 13690830906) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1008928926440472734) (lf 1130500274633703462) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3522857)) (node (node (lf 14832345243) (lf 6040272936) (lf 14832345243) (lf 14832345243)) (node (lf 7047028807) (lf 8633995070778330677320) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915977) (lf 1130534363252768862) (lf 136904835915977) (lf 136904835915977)) (lf 3277151)) (node (node (lf 32438747504683) (lf 109955995090988) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449862223) (lf 1035944469373599828) (lf 7449862223) (lf 7449862223)) (node (lf 132507192107241) (lf 828744804203675660) (lf 132507192107241) (lf 132507192107241)) (lf 327687))) (node (node (node (lf 10470162573) (lf 954848888546983964) (lf 10470162573) (lf 10470162573)) (node (lf 101717107957927) (lf 7822338321638029361206) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272277) (lf 1130484879725854732) (lf 15101272277) (lf 15101272277)) (node (lf 3187075) (lf 972881985465417790) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 8634031075386093895708) (lf 1237015) (lf 1237015)) (node (lf 12953575609) (lf 1053968763756265530) (lf 12953575609) (lf 12953575609)) (node (lf 15772475619) (lf 1130514568553513002) (lf 15772475619) (lf 15772475619)) (lf 3522875)) (node (node (lf 10671579287) (lf 1080973869248479272) (lf 10671579287) (lf 10671579287)) (node (lf 128107668906121) (lf 1008916274136957000) (lf 128107668906121) (lf 128107668906121)) (node (lf 109412288167125515646877738) (lf 6493929528659879837704) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3195245)) (node (node (lf 59926672416781) (lf 1080969471201902636) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396716473472877428752) (lf 1053959967663145046) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 811091) (lf 882786895523250196) (lf 811091) (lf 811091)) (lf 1035927978913873974)))) (node (node (node (node (lf 548869) (lf 13422878792) (lf 548869) (lf 548869)) (node (lf 12819243183) (lf 1053958868151468076) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 16107044954) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147447) (lf 8781415875692177211418) (lf 8121147447) (lf 8121147447))) (node (node (lf 927837191354318982) (lf 7084369465202851627036) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16711622839) (lf 8486511180285328752694) (lf 16711622839) (lf 16711622839)) (node (lf 6241869901) (lf 1130514567077117972) (lf 6241869901) (lf 6241869901)) (node (lf 3162383) (lf 1044939574134489150) (lf 3162383) (lf 3162383))) (node (node (lf 1515669) (lf 131951865233436) (lf 1515669) (lf 1515669)) (node (lf 1613893) (lf 8265096213702441074752) (lf 1613893) (lf 1613893)) (node (lf 131407277777123) (lf 138003608961118) (lf 131407277777123) (lf 131407277777123)) (lf 3195211)) (node (node (lf 1843393) (lf 1080981565829988392) (lf 1843393) (lf 1843393)) (node (lf 128656686547147) (lf 116561923440716) (lf 128656686547147) (lf 128656686547147)) (node (lf 1974509) (lf 8560145008904202862600) (lf 1974509) (lf 1974509)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 1117010364392734806) (lf 4630618117) (lf 4630618117)) (node (lf 91880723694654925561987088) (lf 15704342572) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1108007568621101266) (lf 136355548954736) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1153058410315186392) (lf 1044936279760633894) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1812111379) (lf 7822284264148849655836) (lf 1812111379) (lf 1812111379)) (node (lf 4094124077) (lf 1008911876090232890) (lf 4094124077) (lf 4094124077)) (node (lf 53332690034775) (lf 1130496975293464602) (lf 53332690034775) (lf 53332690034775)) (lf 3326231)) (node (node (lf 85232590957989897410068490) (lf 900819985864507432) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 56630687899719) (lf 123158187999296) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755017) (lf 1130534361507938372) (lf 66527500755017) (lf 66527500755017)) (lf 3359063)) (node (node (lf 126455515504774) (lf 100059450884140) (lf 126455515504774) (lf 126455515504774)) (node (lf 8707854107422429315212) (lf 126457528238156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080995317913796814) (lf 6124985642184786214924) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 10469212171))) (node (node (node (lf 106507) (lf 1080992560946429963) (lf 106507) (lf 106507)) (node (lf 1515699) (lf 7896071254737473241142) (lf 1515699) (lf 1515699)) (node (lf 66526963769417) (lf 1130500272620437512) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105581) (lf 882806693846089776) (lf 2105581) (lf 2105581))) (node (node (lf 1243039678052057092) (lf 109961632350236) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 864796144030826654) (lf 1080980466318344250) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338137) (lf 1130511269750145062) (lf 6510338137) (lf 6510338137)) (lf 3440941)) (node (node (lf 990878240020267148) (lf 954868679756480552) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5973286981) (lf 7896161336625625464904) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803273) (lf 6493884492663606050824) (lf 136905372803273) (lf 136905372803273)) (lf 3440993)) (node (node (lf 90067113590792198824411146) (lf 128649974464556) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130856783569098) (lf 8486511196778003169364) (lf 130856783569098) (lf 130856783569098)) (node (lf 132507057856689) (lf 8560081960708442816524) (lf 132507057856689) (lf 132507057856689)) (lf 100059182366731))) (node (node (node (lf 253969) (lf 1080949679992406044) (lf 253969) (lf 253969)) (node (lf 135802102669479) (lf 8855355989767643299894) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930377) (lf 792710508083281932) (lf 136904298930377) (lf 136904298930377)) (node (lf 3285391) (lf 107764488126532) (lf 3285391) (lf 3285391))) (node (node (lf 84023517546408279781031942) (lf 8265105201110486532124) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 141300197695665) (lf 15704342586) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859781) (lf 1130534359763107882) (lf 1859781) (lf 1859781)) (lf 3350935)) (node (node (lf 14966579351) (lf 963882476215304232) (lf 14966579351) (lf 14966579351)) (node (lf 1044953874296242312) (lf 9150593976835685220424) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 129207851638955) (lf 693629114103578632) (lf 129207851638955) (lf 129207851638955)) (lf 3309935)) (node (node (lf 90673421238059478307651596) (lf 1035937872303685676) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107603027) (lf 9150593984532266614870) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 6494001593950499291158) (lf 2056439) (lf 2056439)) (lf 12214919222)))) (node (node (node (node (lf 286739) (lf 13690830859) (lf 286739) (lf 286739)) (node (lf 16040452267) (lf 1080981565829988396) (lf 16040452267) (lf 16040452267)) (node (lf 990909030104334484) (lf 126458870415456) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130775) (lf 828755801064947750) (lf 16712130775) (lf 16712130775))) (node (node (lf 139277) (lf 7896026204447548293148) (lf 139277) (lf 139277)) (node (lf 16711688377) (lf 123157516910646) (lf 16711688377) (lf 16711688377)) (node (lf 6510321693) (lf 1130494776001740822) (lf 6510321693) (lf 6510321693)) (node (lf 3293455) (lf 1044942872669372484) (lf 3293455) (lf 3293455))) (node (node (lf 1515657) (lf 105557411594280) (lf 1515657) (lf 1515657)) (node (lf 97926090784102505085681668) (lf 9150539929242110165056) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526567) (lf 1130511271360757822) (lf 131407143526567) (lf 131407143526567)) (lf 3457357)) (node (node (lf 6644129827) (lf 1035951066443415592) (lf 6644129827) (lf 6644129827)) (node (lf 5167996997) (lf 8855401037858544992332) (lf 5167996997) (lf 5167996997)) (node (lf 62129856929895) (lf 8560172030501967134728) (lf 62129856929895) (lf 62129856929895)) (lf 3441021))) (node (node (node (lf 188423) (lf 136348502523994) (lf 188423) (lf 188423)) (node (lf 132504104607919) (lf 864791188308705334) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568621101206) (lf 138000521404464) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1153058409375531192) (lf 8560145025396877279270) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14161191059) (lf 8486367050803601473564) (lf 14161191059) (lf 14161191059)) (node (lf 4094009373) (lf 1116998268757737530) (lf 4094009373) (lf 4094009373)) (node (lf 12913153249393756454942) (lf 1130511268944838682) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391773)) (node (node (lf 10470252690) (lf 1008906378532012072) (lf 10470252690) (lf 10470252690)) (node (lf 98531217821735768226848774) (lf 128655746220096) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642281) (lf 138004279394374) (lf 66528037642281) (lf 66528037642281)) (lf 3277145)) (node (node (lf 26940786663433) (lf 954863182198259756) (lf 26940786663433) (lf 26940786663433)) (node (lf 647239) (lf 131955086458956) (lf 647239) (lf 647239)) (node (lf 1080995317645164718) (lf 7010429357724455305228) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 116557292929064))) (node (node (node (lf 1155085) (lf 16107044875) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 7822320307239519846454) (lf 1499191) (lf 1499191)) (node (lf 119311441764553) (lf 137997836664840) (lf 119311441764553) (lf 119311441764553)) (node (lf 17249018097) (lf 1044936280431722544) (lf 17249018097) (lf 17249018097))) (node (node (lf 14295408787) (lf 8633995046589074866204) (lf 14295408787) (lf 14295408787)) (node (lf 864796144030826654) (lf 14362001466) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 17248821471) (lf 1130525563401519142) (lf 17248821471) (lf 17248821471)) (lf 3359031)) (node (node (lf 6375596059) (lf 1116998268757737512) (lf 6375596059) (lf 6375596059)) (node (lf 57729259970569) (lf 8855392028460266979400) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030211084331) (lf 7969624018563054534664) (lf 61030211084331) (lf 61030211084331)) (lf 3457383)) (node (node (lf 15704899755) (lf 900825483422728236) (lf 15704899755) (lf 15704899755)) (node (lf 7583932489) (lf 123159530176596) (lf 7583932489) (lf 7583932489)) (node (lf 1085498367919587504) (lf 7969876222341210996748) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 360455))) (node (node (node (lf 647215) (lf 864776894657429532) (lf 647215) (lf 647215)) (node (lf 135801968320663) (lf 8265096208204882935862) (lf 135801968320663) (lf 135801968320663)) (node (lf 9150593986187843240136) (lf 1130507969470382092) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3514795) (lf 122058139484230) (lf 3514795) (lf 3514795))) (node (node (lf 118209782145171) (lf 1008892084881145884) (lf 118209782145171) (lf 118209782145171)) (node (lf 1597507) (lf 7822320312737077985344) (lf 1597507) (lf 1597507)) (node (lf 129757943185604) (lf 855780694075883568) (lf 129757943185604) (lf 129757943185604)) (lf 3522881)) (node (node (lf 15100797085) (lf 13690830888) (lf 15100797085) (lf 15100797085)) (node (lf 58829979607107) (lf 9150620998433449492552) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224444022773874507946) (lf 7969741112153366380552) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3482023)) (node (node (lf 3288719403) (lf 13422362668) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 8855491115348650704982) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 101165136658454) (lf 2056419) (lf 2056419)) (lf 131948912001035)))) (node (node (node (node (lf 1204359) (lf 1080980467862077524) (lf 1204359) (lf 1204359)) (node (lf 8781505959783715651750) (lf 1053965465221333036) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775720983) (lf 136354475212896) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577650871) (lf 792724798580326438) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940489) (lf 864776894657544220) (lf 9731940489) (lf 9731940489)) (node (lf 34638576115755) (lf 128655075131446) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305045) (lf 1130507970141470742) (lf 15101305045) (lf 15101305045)) (node (lf 3227925) (lf 1044953867785797702) (lf 3227925) (lf 3227925))) (node (node (lf 972878684649324680) (lf 117653515894824) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 117111747289283) (lf 117660629778496) (lf 117111747289283) (lf 117111747289283)) (node (lf 1071984270166999206) (lf 1130522266477199422) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3244369)) (node (node (lf 56628540137507) (lf 1053968763756265512) (lf 56628540137507) (lf 56628540137507)) (node (lf 100344827939107644646129676) (lf 1080976068271882316) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503521126143398363182) (lf 1044909887320539144) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3383707))) (node (node (node (lf 1237127) (lf 1080987064931844192) (lf 1237127) (lf 1237127)) (node (lf 131953275027600) (lf 100061598400566) (lf 131953275027600) (lf 131953275027600)) (node (lf 48934106603593) (lf 138003608412254) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007675) (lf 909828291207708714) (lf 1007675) (lf 1007675))) (node (node (lf 12013756563) (lf 105563585773596) (lf 12013756563) (lf 12013756563)) (node (lf 35738356211743) (lf 954875276826345530) (lf 35738356211743) (lf 35738356211743)) (node (lf 123160269340878) (lf 1130525562596212762) (lf 123160269340878) (lf 123160269340878)) (lf 3260711)) (node (node (lf 10478164998020038606868) (lf 12214255656) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 48933166964805) (lf 7822338331533634011208) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712016103) (lf 1130534361910591562) (lf 16712016103) (lf 16712016103)) (lf 3440987)) (node (node (lf 1333122667527872550) (lf 1035927976698888236) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 6375989323) (lf 8855401042256591503444) (lf 6375989323) (lf 6375989323)) (node (lf 7584211049) (lf 7969660049559096819724) (lf 7584211049) (lf 7584211049)) (lf 123154362794024))) (node (node (node (lf 81000833945388945089052676) (lf 85765799608348) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 65425170161703) (lf 8633977046484216512566) (lf 65425170161703) (lf 65425170161703)) (node (lf 136903762043081) (lf 1130531058946473992) (lf 136903762043081) (lf 136903762043081)) (node (lf 17248952513) (lf 8191327243009885143088) (lf 17248952513) (lf 17248952513))) (node (node (lf 1286293) (lf 7896161312436369653788) (lf 1286293) (lf 1286293)) (node (lf 1441187619047702576) (lf 737338) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6913024035) (lf 138001058709546) (lf 6913024035) (lf 6913024035)) (lf 3359035)) (node (node (lf 1302683) (lf 963880277192015912) (lf 1302683) (lf 1302683)) (node (lf 57730333745161) (lf 8634040106774604464200) (lf 57730333745161) (lf 57730333745161)) (node (lf 58830516477995) (lf 828743704423596040) (lf 58830516477995) (lf 58830516477995)) (lf 3441003)) (node (node (lf 33538393350187) (lf 105559156588588) (lf 33538393350187) (lf 33538393350187)) (node (lf 6510157841) (lf 128657088397396) (lf 6510157841) (lf 6510157841)) (node (lf 1007735) (lf 8560036929110215540756) (lf 1007735) (lf 1007735)) (lf 918834384642424843))) (node (node (node (lf 1433745) (lf 963856087935975452) (lf 1433745) (lf 1433745)) (node (lf 9076626847213796245654) (lf 116560447045686) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 1130525561656688652) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 999917876880851032) (lf 3227913) (lf 3227913))) (node (node (lf 12416376981) (lf 8634085118581622439964) (lf 12416376981) (lf 12416376981)) (node (lf 5570617411) (lf 9150485886046581620800) (lf 5570617411) (lf 5570617411)) (node (lf 57731273252903) (lf 1130514568956166192) (lf 57731273252903) (lf 57731273252903)) (lf 3342661)) (node (node (lf 1286289) (lf 1035944469373550632) (lf 1286289) (lf 1286289)) (node (lf 99740291233317385788735498) (lf 128656283091016) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742765) (lf 882806691161735176) (lf 7315742765) (lf 7315742765)) (lf 3375481)) (node (node (lf 3154468903) (lf 1008918473160097836) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 1053965465221333082) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 1071957876451164182) (lf 1859763) (lf 1859763)) (lf 1008911878707740736))))) (node (node (node (node (node (lf 90117) (lf 1008916276754251848) (lf 90117) (lf 90117)) (node (lf 7449600047) (lf 963886874261880876) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726248130400518164) (lf 1080992560946430042) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 828753601236353050) (lf 2023543) (lf 2023543))) (node (node (lf 1433759) (lf 1080949679992438812) (lf 1433759) (lf 1433759)) (node (lf 16711622839) (lf 117659958689846) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 1130500273425743892) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 1071984267011932264) (lf 3195149) (lf 3195149))) (node (node (lf 14563860617) (lf 126454307012636) (lf 14563860617) (lf 14563860617)) (node (lf 14161633475) (lf 8855355995265201438784) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 138001461477438) (lf 61029808136231) (lf 61029808136231)) (lf 3293511)) (node (node (lf 15101075613) (lf 1008923970718318632) (lf 15101075613) (lf 15101075613)) (node (lf 1053955576194228418) (lf 8265096220299510841420) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16175177963) (lf 1071957875511640072) (lf 16175177963) (lf 16175177963)) (lf 3506553))) (node (node (node (lf 1409359877) (lf 1035945571099918422) (lf 1409359877) (lf 1409359877)) (node (lf 62125695672361) (lf 15435874348) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151174) (lf 9150666053121420951658) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693419988264583256) (lf 909828290939273254) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1450129) (lf 10469457948) (lf 1450129) (lf 1450129)) (node (lf 94905178124558541550665754) (lf 954868679756480570) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832738461) (lf 1130531059885998102) (lf 14832738461) (lf 14832738461)) (lf 3227927)) (node (node (lf 85231410240267290920763402) (lf 360488) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14295834821) (lf 8634085138372831739968) (lf 14295834821) (lf 14295834821)) (node (lf 66528037642343) (lf 138001863196740) (lf 66528037642343) (lf 66528037642343)) (lf 3424597)) (node (node (lf 88859811120685952352403462) (lf 1117024657037197352) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990904631520952460) (lf 123158993305676) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192058063) (lf 8560289124092278980616) (lf 132507192058063) (lf 132507192058063)) (lf 85770967138332))) (node (node (node (lf 79791760605864921497911300) (lf 1117019160485757030) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1499315) (lf 12214288438) (lf 1499315) (lf 1499315)) (node (lf 53332287332425) (lf 1130494775062216712) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105595) (lf 8560199070791429079082) (lf 2105595) (lf 2105595))) (node (node (lf 46731190509573) (lf 8265042150715703230492) (lf 46731190509573) (lf 46731190509573)) (node (lf 11732412989545260630046) (lf 963886874261880890) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122609909481630) (lf 138001058676774) (lf 122609909481630) (lf 122609909481630)) (lf 3195179)) (node (node (lf 86322065875085) (lf 128649974464552) (lf 86322065875085) (lf 86322065875085)) (node (lf 4899528713) (lf 8855355999663247949896) (lf 4899528713) (lf 4899528713)) (node (lf 16712081641) (lf 1130534363923857512) (lf 16712081641) (lf 16712081641)) (lf 3318163)) (node (node (lf 32438613270563) (lf 112155286781996) (lf 32438613270563) (lf 32438613270563)) (node (lf 14966972619) (lf 1053958868151517268) (lf 14966972619) (lf 14966972619)) (node (lf 141303419363561) (lf 6494001588452941152268) (lf 141303419363561) (lf 141303419363561)) (lf 1105960))) (node (node (node (lf 112160656195725) (lf 85767947091996) (lf 112160656195725) (lf 112160656195725)) (node (lf 105015777091751) (lf 7896125297933001785398) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762026697) (lf 1130488178260787212) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195139) (lf 999903583229689918) (lf 3195139) (lf 3195139))) (node (node (lf 10256632915856606773254) (lf 8855392004271011168284) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953575601) (lf 1080990361923141690) (lf 12953575601) (lf 12953575601)) (node (lf 15504007363) (lf 1130522265135022122) (lf 15504007363) (lf 15504007363)) (lf 3244351)) (node (node (lf 12819095707) (lf 1117002666804314152) (lf 12819095707) (lf 12819095707)) (node (lf 127557845983428) (lf 1053952271081750600) (lf 127557845983428) (lf 127557845983428)) (node (lf 109412288176132714901618730) (lf 828744803935240200) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3162479)) (node (node (lf 11068316686594672508940) (lf 1116998268757737516) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 12396716473472877395984) (lf 14362034262) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 811059) (lf 972858889278636052) (lf 811059) (lf 811059)) (lf 1080963975187660854)))) (node (node (node (node (lf 155659) (lf 13422362635) (lf 155659) (lf 155659)) (node (lf 16040468655) (lf 1080980466318344236) (lf 16040468655) (lf 16040468655)) (node (lf 990910679573217476) (lf 16643981402) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986798679) (lf 855785094605422618) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187857) (lf 7379517370382741323804) (lf 1187857) (lf 1187857)) (node (lf 1581241) (lf 8634085132875273601078) (lf 1581241) (lf 1581241)) (node (lf 6241869853) (lf 1130525562193559572) (lf 6241869853) (lf 6241869853)) (node (lf 3211535) (lf 8191327250706466537534) (lf 3211535) (lf 3211535))) (node (node (lf 1777813) (lf 136349911810076) (lf 1777813) (lf 1777813)) (node (lf 46734143692867) (lf 8486457142587358347328) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108608643239) (lf 138004280049768) (lf 128108608643239) (lf 128108608643239)) (lf 3244363)) (node (node (lf 1008911880251736208) (lf 14362001448) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 128656552321218) (lf 963882476483821644) (lf 128656552321218) (lf 128656552321218)) (node (lf 16175177933) (lf 882780298453483528) (lf 16175177933) (lf 16175177933)) (lf 3375485))) (node (node (node (lf 4630683653) (lf 14362402902) (lf 4630683653) (lf 4630683653)) (node (lf 91882494582086001678942224) (lf 1117024657037197356) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 999917878962176150) (lf 137999045009434) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1153058410315186360) (lf 1071957877524906022) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1812127763) (lf 7896071240443822080028) (lf 1812127763) (lf 1812127763)) (node (lf 4094124061) (lf 1035933474257109050) (lf 4094124061) (lf 4094124061)) (node (lf 53332690001951) (lf 1130500273828397082) (lf 53332690001951) (lf 53332690001951)) (lf 3162395)) (node (node (lf 86871888846994) (lf 954863182198259752) (lf 86871888846994) (lf 86871888846994)) (node (lf 56630687883331) (lf 8634112159970596012096) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500754985) (lf 138002265882694) (lf 66527500754985) (lf 66527500754985)) (lf 3424599)) (node (node (lf 126456052375686) (lf 864791188308672556) (lf 126456052375686) (lf 126456052375686)) (node (lf 1062970472097415308) (lf 8855491109851092566092) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1080995317913796782) (lf 6272559594774731063308) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3892641803))) (node (node (node (lf 221195) (lf 15704342539) (lf 221195) (lf 221195)) (node (lf 1466517) (lf 8265006136212335362102) (lf 1466517) (lf 1466517)) (node (lf 12691792317210438565960) (lf 138001058430984) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2105565) (lf 101166881488944) (lf 2105565) (lf 2105565))) (node (node (lf 1243039678521843716) (lf 7822338307344378200092) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 105565935550638) (lf 14227767354) (lf 105565935550638) (lf 105565935550638)) (node (lf 1585320401457348696) (lf 137999849930790) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457325)) (node (node (lf 1302559) (lf 963875879145439272) (lf 1302559) (lf 1302559)) (node (lf 7047028805) (lf 954873078205808712) (lf 7047028805) (lf 7047028805)) (node (lf 1117024664621465800) (lf 7231754255613330292744) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3490145)) (node (node (lf 90068884532267570048622602) (lf 131948912001068) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6510207049) (lf 8634085149367948017748) (lf 6510207049) (lf 6510207049)) (node (lf 141303419314353) (lf 882806691430170636) (lf 141303419314353) (lf 141303419314353)) (lf 116557292929068))) (node (node (node (lf 253959) (lf 10469310492) (lf 253959) (lf 253959)) (node (lf 100617327796375) (lf 112162400469046) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272265) (lf 792710508485935116) (lf 15101272265) (lf 15101272265)) (node (lf 3318163) (lf 909834889216999492) (lf 3318163) (lf 3318163))) (node (node (lf 12282159251) (lf 8634040082585348653084) (lf 12282159251) (lf 12282159251)) (node (lf 17248559289) (lf 16107044922) (lf 17248559289) (lf 17248559289)) (node (lf 1941737) (lf 101166881873968) (lf 1941737) (lf 1941737)) (lf 3375425)) (node (node (lf 14966841503) (lf 1008918473160097832) (lf 14966841503) (lf 14966841503)) (node (lf 127557845983368) (lf 123158724870216) (lf 127557845983368) (lf 127557845983368)) (node (lf 9224444023324234498250) (lf 7969687068957837836296) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3342703)) (node (node (lf 11068532865973856059404) (lf 1053952271081603116) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6107619411) (lf 123159664394326) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 828753600967917590) (lf 2023651) (lf 2023651)) (lf 12214255627)))) (node (node (node (node (lf 548883) (lf 963886877550231636) (lf 548883) (lf 548883)) (node (lf 12819226791) (lf 14362001452) (lf 12819226791) (lf 12819226791)) (node (lf 990910679573102740) (lf 8855491120846208843872) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16712130743) (lf 7453250308979743342630) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473609) (lf 819740900128636956) (lf 3288473609) (lf 3288473609)) (node (lf 34638710399019) (lf 8855473083357955145782) (lf 34638710399019) (lf 34638710399019)) (node (lf 6241820749) (lf 1130496975025029142) (lf 6241820749) (lf 6241820749)) (node (lf 3326223) (lf 7969903274725300846660) (lf 3326223) (lf 3326223))) (node (node (lf 1777801) (lf 109955994976296) (lf 1777801) (lf 1777801)) (node (lf 11953832472922519257092) (lf 116561118134336) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805726941351) (lf 104461456949310) (lf 135805726941351) (lf 135805726941351)) (lf 3490125)) (node (node (lf 10699552943005631823907) (lf 1053965465221333032) (lf 10699552943005631823907) (lf 10699552943005631823907)) (node (lf 5167996941) (lf 117661435084876) (lf 5167996941) (lf 5167996941)) (node (lf 62129856897071) (lf 909801896486158344) (lf 62129856897071) (lf 62129856897071)) (lf 3473789))) (node (node (node (lf 319495) (lf 1106010) (lf 319495) (lf 319495)) (node (lf 132504104607889) (lf 918834384642457654) (lf 132504104607889) (lf 132504104607889)) (node (lf 1108007568553951382) (lf 16845832309) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056315) (lf 1044926379994955814) (lf 2056315) (lf 2056315))) (node (node (lf 10403111059) (lf 8633941003393546321948) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 12885426234) (lf 1564735) (lf 1564735)) (node (lf 12913153249393488019486) (lf 137999044624410) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3391779)) (node (node (lf 10604470418) (lf 1035927976698888232) (lf 10604470418) (lf 10604470418)) (node (lf 98531217821735768159698950) (lf 9150666030031676768320) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500509225) (lf 138004682096710) (lf 66527500509225) (lf 66527500509225)) (lf 3342681)) (node (node (lf 57727649128487) (lf 963870381587218476) (lf 57727649128487) (lf 57727649128487)) (node (lf 778319) (lf 136353133035596) (lf 778319) (lf 778319)) (node (lf 1076488969238724782) (lf 7231790286609372577804) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 116553870016523))) (node (node (node (lf 42334217707533) (lf 16644104312) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638307680295) (lf 7896107283534492270646) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384981) (lf 1130514566271811592) (lf 14564384981) (lf 14564384981)) (node (lf 17249018081) (lf 1071957878195994672) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537312403) (lf 8855355975473992138780) (lf 10537312403) (lf 10537312403)) (node (lf 105015575691422) (lf 123151745499194) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101305049) (lf 1044926381270302758) (lf 15101305049) (lf 15101305049)) (lf 3408183)) (node (node (lf 4228112407) (lf 12885426216) (lf 4228112407) (lf 4228112407)) (node (lf 7047159881) (lf 9150539933640156676168) (lf 7047159881) (lf 7047159881)) (node (lf 59930565173291) (lf 8559919828922833928200) (lf 59930565173291) (lf 59930565173291)) (lf 3228009)) (node (node (lf 15704899755) (lf 918839882200645676) (lf 15704899755) (lf 15704899755)) (node (lf 5167980561) (lf 8855473099850629562452) (lf 5167980561) (lf 5167980561)) (node (lf 1153054011731837104) (lf 8560262104693537964044) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 360459))) (node (node (node (lf 81605370723245044590002182) (lf 900805692213264412) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7010591510958326464662) (lf 8486457137089800208438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52233044189211) (lf 137998105100300) (lf 52233044189211) (lf 52233044189211)) (node (lf 3547567) (lf 127555697705030) (lf 3547567) (lf 3547567))) (node (node (lf 7896026205551422750854) (lf 1053928081825939484) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4765294659) (lf 7896107289032050409536) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 1130507971886301232) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 1581215) (lf 963886874261880872) (lf 1581215) (lf 1581215)) (node (lf 99739700883462732043010058) (lf 126457259802696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941613) (lf 828759097586614280) (lf 1941613) (lf 1941613)) (lf 3359091)) (node (node (lf 3288719399) (lf 954875276826345516) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 128657222615126) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 972878684648833046) (lf 2056403) (lf 2056403)) (lf 1105978)))) (node (node (node (node (lf 1597575) (lf 1117009264881107028) (lf 1597575) (lf 1597575)) (node (lf 1450033) (lf 1080987063388209196) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 8855491124144743727206) (lf 48934106488855) (lf 48934106488855)) (node (lf 1117028512710705334) (lf 7969786164642314584102) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1187981) (lf 954848888547131420) (lf 1187981) (lf 1187981)) (node (lf 34638576115739) (lf 131953610063926) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305037) (lf 1130511268676403222) (lf 15101305037) (lf 15101305037)) (node (lf 3277077) (lf 1044957166320730182) (lf 3277077) (lf 3277077))) (node (node (lf 1269787) (lf 126450682658856) (lf 1269787) (lf 1269787)) (node (lf 13758931139) (lf 1008911876090445888) (lf 13758931139) (lf 13758931139)) (node (lf 1108013067185963174) (lf 1130525565012131902) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3293521)) (node (node (lf 88858040197222780681601030) (lf 1080990361923141672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793849541) (lf 13690945612) (lf 121509793849541) (lf 121509793849541)) (node (lf 13503516619794991923246) (lf 7969903241739952013320) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9060024331))) (node (node (node (lf 1368199) (lf 1117015861950873696) (lf 1368199) (lf 1368199)) (node (lf 1080969475564880016) (lf 1008906378532044854) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 66526426882133) (lf 1130480481410842632) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056427) (lf 999900283755282474) (lf 2056427) (lf 2056427))) (node (node (lf 14161240211) (lf 7527172387765978988572) (lf 14161240211) (lf 14161240211)) (node (lf 34638576148527) (lf 112156226453562) (lf 34638576148527) (lf 34638576148527)) (node (lf 1008928926440472734) (lf 1130531060154433562) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3309863)) (node (node (lf 10478164998020038606860) (lf 105557411708968) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57729259987013) (lf 7896125307828606435400) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 1130525566756962392) (lf 15638257865) (lf 15638257865)) (lf 3473755)) (node (node (lf 1333122667058085896) (lf 1080963973643681836) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 7449731147) (lf 9150548947436481200212) (lf 7449731147) (lf 7449731147)) (node (lf 7584210993) (lf 8191020978444014092300) (lf 7584210993) (lf 7584210993)) (lf 126452897726504))) (node (node (node (lf 81000834017446539126980612) (lf 864776894657396764) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512784544503578662) (lf 8855337975369133785142) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564384969) (lf 1130534357481406472) (lf 14564384969) (lf 14564384969)) (node (lf 17248821441) (lf 8560262124484747264048) (lf 17248821441) (lf 17248821441))) (node (node (lf 14295474325) (lf 954848888949997596) (lf 14295474325) (lf 14295474325)) (node (lf 175926223028284) (lf 1053965465221333050) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892579) (lf 1130507971483648042) (lf 1892579) (lf 1892579)) (lf 3391803)) (node (node (lf 1302679) (lf 109957203165224) (lf 1302679) (lf 1302679)) (node (lf 128107668906181) (lf 8855401035659521736776) (lf 128107668906181) (lf 128107668906181)) (node (lf 109412288176133265261609034) (lf 666607516339306504) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3457387)) (node (node (lf 26941055131661) (lf 1008911876090232876) (lf 26941055131661) (lf 26941055131661)) (node (lf 7584096273) (lf 131955623329876) (lf 7584096273) (lf 7584096273)) (node (lf 974947) (lf 8560081965106489327636) (lf 974947) (lf 974947)) (lf 954863185621057590))) (node (node (node (lf 1695889) (lf 85767947124764) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651826838) (lf 963870381855916086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 1130534357749841932) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260681) (lf 1044953873154637912) (lf 3260681) (lf 3260681))) (node (node (lf 14563860629) (lf 8855446047466539712540) (lf 14563860629) (lf 14563860629)) (node (lf 6644359235) (lf 109964048269376) (lf 6644359235) (lf 6644359235)) (node (lf 61029808365639) (lf 1130525564072607792) (lf 61029808365639) (lf 61029808365639)) (lf 3162439)) (node (node (lf 1581213) (lf 1053958868151468072) (lf 1581213) (lf 1581213)) (node (lf 113813212455107) (lf 9150666034429723279432) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584194637) (lf 101164197134344) (lf 7584194637) (lf 7584194637)) (lf 3408249)) (node (node (lf 4228243499) (lf 1053954470104891436) (lf 4228243499) (lf 4228243499)) (node (lf 51133264076821) (lf 15033172058) (lf 51133264076821) (lf 51133264076821)) (node (lf 1728691) (lf 855766397270605846) (lf 1728691) (lf 1728691)) (lf 12886007872))))) (node (node (node (node (node (lf 155653) (lf 1035937874518523976) (lf 155653) (lf 155653)) (node (lf 11879702699) (lf 116554273030188) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 1117021358502264922) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147495) (lf 828755800259641370) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695903) (lf 1116978477548273692) (lf 1695903) (lf 1695903)) (node (lf 12953526455) (lf 1008906378532306998) (lf 12953526455) (lf 12953526455)) (node (lf 6510321755) (lf 1130507970007253012) (lf 6510321755) (lf 6510321755)) (node (lf 3244301) (lf 972881979022819390) (lf 3244301) (lf 3244301))) (node (node (lf 14564139159) (lf 8855491083462813499420) (lf 14564139159) (lf 14564139159)) (node (lf 15235375299) (lf 112163071557696) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798886) (lf 16845832262) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342663)) (node (node (lf 1581201) (lf 1035945568885194792) (lf 1581201) (lf 1581201)) (node (lf 113263389532354) (lf 8634031101774372962380) (lf 113263389532354) (lf 113263389532354)) (node (lf 1941739) (lf 855758700689211400) (lf 1941739) (lf 1941739)) (lf 3539321))) (node (node (node (lf 4630585349) (lf 1035945568885194763) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446957) (lf 1080992560946429996) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511405016791359471638) (lf 131957099724906) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1693419988130267224) (lf 972878685722574886) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1204243) (lf 7379562406379015110684) (lf 1204243) (lf 1204243)) (node (lf 94905178115550791936065562) (lf 963875879145439290) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1008927826794610844) (lf 1130534358420930582) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3277079)) (node (node (lf 85232590831888008332066826) (lf 100059450884136) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14295867589) (lf 8855446067257749012544) (lf 14295867589) (lf 14295867589)) (node (lf 62129454243913) (lf 1130522266879852612) (lf 62129454243913) (lf 62129454243913)) (lf 3473749)) (node (node (lf 127005875364007) (lf 16107044904) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062962225558880396) (lf 8634112166567665778764) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192058031) (lf 5534689831825006821388) (lf 132507192058031) (lf 132507192058031)) (lf 918820094950866972))) (node (node (node (lf 9740205152083120300038) (lf 15435874315) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1466515) (lf 7379562420672666271798) (lf 1466515) (lf 1466515)) (node (lf 66526963769429) (lf 1130496974085505032) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056429) (lf 8560262121186212380714) (lf 2056429) (lf 2056429))) (node (node (lf 1243008891726479364) (lf 8855337961075482624028) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 106115691372719) (lf 116554273030202) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843297) (lf 855775196517744678) (lf 1843297) (lf 1843297)) (lf 3309867)) (node (node (lf 10537312397) (lf 475176) (lf 10537312397) (lf 10537312397)) (node (lf 48933166964745) (lf 9150503904843137646664) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175145161) (lf 5460866824533992112136) (lf 16175145161) (lf 16175145161)) (lf 3342687)) (node (node (lf 58827831877675) (lf 123151745237036) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 1080980466318393428) (lf 16040714443) (lf 16040714443)) (node (lf 132507192074417) (lf 828753600296828940) (lf 132507192074417) (lf 132507192074417)) (lf 327691))) (node (node (node (lf 13691388045) (lf 1008892084880736284) (lf 13691388045) (lf 13691388045)) (node (lf 105015777091735) (lf 918834385582129206) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564368585) (lf 1130494775330652172) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 1044939579503476798) (lf 3252619) (lf 3252619))) (node (node (lf 10256777031044682629126) (lf 116558702215196) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 17248559295) (lf 15435874362) (lf 17248559295) (lf 17248559295)) (node (lf 15772442819) (lf 1130525563669954602) (lf 15772442819) (lf 15772442819)) (lf 3277119)) (node (node (lf 14966579355) (lf 13422362664) (lf 14966579355) (lf 14966579355)) (node (lf 118760746287240) (lf 13422510152) (lf 118760746287240) (lf 118760746287240)) (node (lf 131407411962059) (lf 675614715594063880) (lf 131407411962059) (lf 131407411962059)) (lf 3244399)) (node (node (lf 11068532865974057410602) (lf 12885426220) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1728595) (lf 8634085150467459645526) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 8560262109091584475156) (lf 679987) (lf 679987)) (lf 1080963973643681803)))) (node (node (node (node (lf 286731) (lf 954875280248963148) (lf 286731) (lf 286731)) (node (lf 11745452199) (lf 14227767340) (lf 11745452199) (lf 11745452199)) (node (lf 990910679573217428) (lf 8634112177562782056544) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7986798647) (lf 1044936278955327514) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140957193) (lf 7527091322972686172188) (lf 1140957193) (lf 1140957193)) (node (lf 16711688377) (lf 8855446061760190873654) (lf 16711688377) (lf 16711688377)) (node (lf 6510321749) (lf 1130534358286712852) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 8560262132181328658494) (lf 3244303) (lf 3244303))) (node (node (lf 14563844233) (lf 100059182366760) (lf 14563844233) (lf 14563844233)) (node (lf 46734412161093) (lf 8634031095177303195712) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726957799) (lf 130854232694894) (lf 135805726957799) (lf 135805726957799)) (lf 3375437)) (node (node (lf 2886000675) (lf 131948912263208) (lf 2886000675) (lf 2886000675)) (node (lf 128656686538946) (lf 8265105227498765598796) (lf 128656686538946) (lf 128656686538946)) (node (lf 1941709) (lf 7453367386077380771848) (lf 1941709) (lf 1941709)) (lf 3391869))) (node (node (node (lf 1105927) (lf 14362001419) (lf 1105927) (lf 1105927)) (node (lf 91882494649641645491191824) (lf 16107044908) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9076798002144061571222) (lf 137999850315814) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315055288) (lf 855775193363628070) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10403094675) (lf 864776896402423836) (lf 10403094675) (lf 10403094675)) (node (lf 4362575917) (lf 1053947873035026490) (lf 4362575917) (lf 4362575917)) (node (lf 12913153249393756520526) (lf 138001058578458) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3195163)) (node (node (lf 86871888846994) (lf 963870381587218472) (lf 86871888846994) (lf 86871888846994)) (node (lf 98530627489893313900199942) (lf 126456722931776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273269289) (lf 138003205521478) (lf 57731273269289) (lf 57731273269289)) (lf 3178841)) (node (node (lf 1035927981531652230) (lf 900819985864507436) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695823) (lf 9150639015030982262860) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 6493920523659648335884) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 109960223064104))) (node (node (node (lf 352267) (lf 1117024658043895920) (lf 352267) (lf 352267)) (node (lf 1515669) (lf 105565330604086) (lf 1515669) (lf 1515669)) (node (lf 12691900407449987498056) (lf 1130507969201946632) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1941725) (lf 972878686393663536) (lf 1941725) (lf 1941725))) (node (node (lf 10537312403) (lf 7896125283639350624284) (lf 10537312403) (lf 10537312403)) (node (lf 105565935550622) (lf 117653784674362) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101321437) (lf 1130514568285077542) (lf 15101321437) (lf 15101321437)) (lf 3178801)) (node (node (lf 2080595991) (lf 1008911876090232872) (lf 2080595991) (lf 2080595991)) (node (lf 4899512329) (lf 8265096218100487585864) (lf 4899512329) (lf 4899512329)) (node (lf 1925227) (lf 630578719320277000) (lf 1925227) (lf 1925227)) (lf 3514795)) (node (node (lf 90068884532267569981440010) (lf 136347495383084) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7584096335) (lf 8855446078252865290324) (lf 7584096335) (lf 7584096335)) (node (lf 1153054011731837160) (lf 909828289194442764) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 6040158219))) (node (node (node (lf 385055) (lf 819740897712635932) (lf 385055) (lf 385055)) (node (lf 105015642742935) (lf 7896161326730020814902) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 1130500272888872972) (lf 16711950553) (lf 16711950553)) (node (lf 3350935) (lf 972885284000301124) (lf 3350935) (lf 3350935))) (node (node (lf 14429642899) (lf 8855401011470265925660) (lf 14429642899) (lf 14429642899)) (node (lf 17248559281) (lf 16643981370) (lf 17248559281) (lf 17248559281)) (node (lf 1908933) (lf 101166881923120) (lf 1908933) (lf 1908933)) (lf 3408193)) (node (node (lf 1302685) (lf 1053954470104891432) (lf 1302685) (lf 1302685)) (node (lf 1663051) (lf 8634112164368642523208) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234498218) (lf 6494001586253917896712) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3408241)) (node (node (lf 11068532865974057410572) (lf 1080973869248479276) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14430150867) (lf 8855473100950141190230) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 7453250300183650320406) (lf 2023635) (lf 2023635)) (lf 116557292929082)))) (node (node (node (node (lf 548899) (lf 1008922873824018516) (lf 548899) (lf 548899)) (node (lf 16040452263) (lf 123151745499180) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 128657893703776) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 8560054953404329705510) (lf 16577781975) (lf 16577781975))) (node (node (lf 139273) (lf 8264961085922410414108) (lf 139273) (lf 139273)) (node (lf 34638710399003) (lf 126456051843126) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241820701) (lf 1130500273559961622) (lf 6241820701) (lf 6241820701)) (node (lf 3178773) (lf 8560262135479863541828) (lf 3178773) (lf 3178773))) (node (node (lf 1777849) (lf 112155286667304) (lf 1777849) (lf 1777849)) (node (lf 117111478853827) (lf 8265105220901695832128) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365787996386) (lf 138001460543550) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3178833)) (node (node (lf 1368103) (lf 1080987063388209192) (lf 1368103) (lf 1368103)) (node (lf 5167947789) (lf 1008918473160212556) (lf 5167947789) (lf 5167947789)) (node (lf 110620845065368920025317422) (lf 972852292208869384) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3506557))) (node (node (node (lf 581639) (lf 737291) (lf 581639) (lf 581639)) (node (lf 105564995960976) (lf 954863182198292534) (lf 105564995960976) (lf 105564995960976)) (node (lf 1777753) (lf 138001460928574) (lf 1777753) (lf 1777753)) (node (lf 1007723) (lf 8191327237512327004198) (lf 1007723) (lf 1007723))) (node (node (lf 12013723795) (lf 8855301932278463594524) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244535) (lf 109957203165242) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913148743045081579550) (lf 1130514567479771162) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3162407)) (node (node (lf 1286173) (lf 1053942375476805672) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 131954281152576) (lf 1646665) (lf 1646665)) (node (lf 13282160193960348811304) (lf 1130525565817438282) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3359067)) (node (node (lf 57727112241161) (lf 100061598367788) (lf 57727112241161) (lf 57727112241161)) (node (lf 909391) (lf 8265105231896812109908) (lf 909391) (lf 909391)) (node (lf 1974385) (lf 666609715362562060) (lf 1974385) (lf 1974385)) (lf 117656804573224))) (node (node (node (lf 42334217805837) (lf 16643981323) (lf 42334217805837) (lf 42334217805837)) (node (lf 30239992635415) (lf 900819987072614454) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930391) (lf 1130522262853320712) (lf 136904298930391) (lf 136904298930391)) (node (lf 17249018049) (lf 8560145030894435418160) (lf 17249018049) (lf 17249018049))) (node (node (lf 117108525670547) (lf 9150503880653881835548) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581121) (lf 128649974726714) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942040) (lf 1130534359494672422) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3424567)) (node (node (lf 6375596055) (lf 918844280247222312) (lf 6375596055) (lf 6375596055)) (node (lf 5973286921) (lf 116561655005256) (lf 5973286921) (lf 5973286921)) (node (lf 61030076801067) (lf 6124985639985762959368) (lf 61030076801067) (lf 61030076801067)) (lf 3359083)) (node (node (lf 1917099) (lf 954868679756480556) (lf 1917099) (lf 1917099)) (node (lf 7584096333) (lf 126458065109076) (lf 7584096333) (lf 7584096333)) (node (lf 1153054011731804336) (lf 6494001592850987663380) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 864791188308672523))) (node (node (node (lf 1187975) (lf 918820090991181852) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651925158) (lf 8855392018564662329398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398212635) (lf 1130514566540247052) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178761) (lf 130854232637510) (lf 3178761) (lf 3178761))) (node (node (lf 1237141) (lf 10469720092) (lf 1237141) (lf 1237141)) (node (lf 5033730115) (lf 8265042170506912530496) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 1130511270421233712) (lf 61029942616135) (lf 61029942616135)) (lf 3178821)) (node (node (lf 1843359) (lf 116554273030184) (lf 1843359) (lf 1843359)) (node (lf 99740291179273090748661770) (lf 8855491107652069310536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194667) (lf 7969786148149640167432) (lf 7584194667) (lf 7584194667)) (lf 3391859)) (node (node (lf 4228259887) (lf 963882476215304236) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 131955757547606) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 999900282413105174) (lf 2056371) (lf 2056371)) (lf 475147)))) (node (node (node (node (lf 1597587) (lf 14228185172) (lf 1597587) (lf 1597587)) (node (lf 35737416622121) (lf 15033172012) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232641470535) (lf 128658296356966) (lf 52232641470535) (lf 52232641470535)) (node (lf 2039929) (lf 855785095410728998) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 1008892084880883740) (lf 11879456909) (lf 11879456909)) (node (lf 34638576050203) (lf 136351656640566) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304989) (lf 137998776188950) (lf 15101304989) (lf 15101304989)) (lf 3326229)) (node (node (lf 50031738724379) (lf 128649974349864) (lf 50031738724379) (lf 50031738724379)) (node (lf 14295802051) (lf 1053947873035239488) (lf 14295802051) (lf 14295802051)) (node (lf 1108016365787996326) (lf 1044939575007182910) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3342673)) (node (node (lf 88859811084653856798556166) (lf 15435874344) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 8634085144969901506636) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090855) (lf 8191327221019652587528) (lf 132507192090855) (lf 132507192090855)) (lf 100064618266635))) (node (node (node (lf 1122313) (lf 15033491552) (lf 1122313) (lf 1122313)) (node (lf 131954281685136) (lf 1035927976698921014) (lf 131954281685136) (lf 131954281685136)) (node (lf 53332287348809) (lf 1130484879457419272) (lf 53332287348809) (lf 53332287348809)) (node (lf 893021) (lf 1044936280029069354) (lf 893021) (lf 893021))) (node (node (lf 7748434236364146507923) (lf 7822320292945868685340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96111964126363120197550110) (lf 1008918473160097850) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123160269340830) (lf 1130534358689366042) (lf 123160269340830) (lf 123160269340830)) (lf 3408169)) (node (node (lf 10537361557) (lf 116553870164008) (lf 10537361557) (lf 10537361557)) (node (lf 40136939708425) (lf 918844281186779208) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803303) (lf 1130534362850115672) (lf 136905372803303) (lf 136905372803303)) (lf 3490139)) (node (node (lf 1333122667527872520) (lf 12214255660) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 6375989319) (lf 117661971955796) (lf 6375989319) (lf 6375989319)) (node (lf 7584161841) (lf 8559955859918876213260) (lf 7584161841) (lf 7584161841)) (lf 131950455947304))) (node (node (node (lf 81000834017453136398098442) (lf 900805692213231644) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11437512784544503578646) (lf 9150485880549023481910) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885015) (lf 666609718516678668) (lf 16711885015) (lf 16711885015)) (node (lf 1157561459784024256) (lf 104465953243198) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1745045) (lf 8265096193911231774748) (lf 1745045) (lf 1745045)) (node (lf 175926223011888) (lf 1080987063388209210) (lf 175926223011888) (lf 175926223011888)) (node (lf 1925347) (lf 1130511270018580522) (lf 1925347) (lf 1925347)) (lf 3440955)) (node (node (lf 1564831) (lf 1008916274136809512) (lf 1564831) (lf 1564831)) (node (lf 119310502109321) (lf 9150548940839411433544) (lf 119310502109321) (lf 119310502109321)) (node (lf 109412288176133265261609002) (lf 7969660047360073564168) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506539)) (node (node (lf 59926672416811) (lf 1035933474257109036) (lf 59926672416811) (lf 59926672416811)) (node (lf 12396644405983100600336) (lf 136353669906516) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 974931) (lf 101165002440724) (lf 974931) (lf 974931)) (lf 963870384875814966))) (node (node (node (lf 1302663) (lf 1008892084880769052) (lf 1302663) (lf 1302663)) (node (lf 9076653868811560468630) (lf 8265105215404137693238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961290) (lf 1130485979774369812) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293449) (lf 1071975470918910040) (lf 3293449) (lf 3293449))) (node (node (lf 1237129) (lf 9150593952646429409308) (lf 1237129) (lf 1237129)) (node (lf 13624713411) (lf 7822338327135587500096) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365607) (lf 1044931878828441648) (lf 61029808365607) (lf 61029808365607)) (lf 3211591)) (node (node (lf 1843357) (lf 1080980466318344232) (lf 1843357) (lf 1843357)) (node (lf 129206509478091) (lf 131954818023496) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584194605) (lf 972878683709308936) (lf 7584194605) (lf 7584194605)) (lf 3424633)) (node (node (lf 7449468971) (lf 1080976068271767596) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 1053968763756265562) (lf 48933972254741) (lf 48933972254741)) (node (lf 1126035161941164210) (lf 7969849206241004863510) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 12885426187))))) (node (node (node (node (node (lf 286725) (lf 1117002667811340360) (lf 286725) (lf 286725)) (node (lf 11879702695) (lf 1008922871206674476) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237829) (lf 15704342618) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147479) (lf 8560054946807259938842) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695919) (lf 10469343260) (lf 1695919) (lf 1695919)) (node (lf 136902151184567) (lf 12214550582) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869909) (lf 137998641971220) (lf 6241869909) (lf 6241869909)) (node (lf 3326221) (lf 999903577189695550) (lf 3326221) (lf 3326221))) (node (node (lf 1220745) (lf 128653330300956) (lf 1220745) (lf 1220745)) (node (lf 1017928978064244931) (lf 7896161332227578953792) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 108203214755541699262988326) (lf 138002266783818) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3162443)) (node (node (lf 1843345) (lf 1053959967663112232) (lf 1843345) (lf 1843345)) (node (lf 1053955576194228418) (lf 8855392030659290234956) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 15906726093) (lf 7969849198544423469064) (lf 15906726093) (lf 15906726093)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 1080981567373705302) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446953) (lf 1117021358502264876) (lf 62126769446953) (lf 62126769446953)) (node (lf 122610110881943) (lf 136355146301546) (lf 122610110881943) (lf 122610110881943)) (node (lf 136904835801273) (lf 999900283486847014) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1543675923) (lf 7527136358968959959068) (lf 1543675923) (lf 1543675923)) (node (lf 4362575931) (lf 105559156588602) (lf 4362575931) (lf 4362575931)) (node (lf 1826911) (lf 1130494776270176282) (lf 1826911) (lf 1826911)) (lf 3293463)) (node (node (lf 85232590957989897477251082) (lf 864791188308672552) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 954875284611965122) (lf 9150593972437638709312) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 62129454243881) (lf 1130525565414785092) (lf 62129454243881) (lf 62129454243881)) (lf 3490133)) (node (node (lf 100067236438150) (lf 16643981352) (lf 100067236438150) (lf 100067236438150)) (node (lf 1062970472097464460) (lf 8855473095452583051340) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131407411994831) (lf 5682263784414951669772) (lf 131407411994831) (lf 131407411994831)) (lf 10470088732))) (node (node (node (lf 109960827576454) (lf 1080992560946429959) (lf 109960827576454) (lf 109960827576454)) (node (lf 12282388627) (lf 7822284278442500816950) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 792708309462679560) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056413) (lf 855785096081817648) (lf 2056413) (lf 2056413))) (node (node (lf 10182981046450943836164) (lf 9150485866255372320796) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691372703) (lf 1008922871206674490) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510338141) (lf 1130507971215212582) (lf 6510338141) (lf 6510338141)) (lf 3391789)) (node (node (lf 14832345229) (lf 918839882200645672) (lf 14832345229) (lf 14832345229)) (node (lf 57729259986953) (lf 112163608428616) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712016073) (lf 6124949611188743929864) (lf 16712016073) (lf 16712016073)) (lf 3408225)) (node (node (lf 58827831894059) (lf 126450682773548) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040845519) (lf 14227816532) (lf 16040845519) (lf 16040845519)) (node (lf 141303419363505) (lf 8560036924712169029644) (lf 141303419363505) (lf 141303419363505)) (lf 100059182366727))) (node (node (node (lf 13691486349) (lf 1035913683047612444) (lf 13691486349) (lf 13691486349)) (node (lf 101717107859607) (lf 8265060179407863906358) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885013) (lf 1130496974353940492) (lf 16711885013) (lf 16711885013)) (node (lf 3260675) (lf 1071961177267748926) (lf 3260675) (lf 3260675))) (node (node (lf 10256777044238822162438) (lf 963856088204754972) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953526449) (lf 1080992560946430010) (lf 12953526449) (lf 12953526449)) (node (lf 1908963) (lf 1130531061228175402) (lf 1908963) (lf 1908963)) (lf 3309887)) (node (node (lf 12819095703) (lf 954875276826345512) (lf 12819095703) (lf 12819095703)) (node (lf 127556839309448) (lf 8634085142770878251080) (lf 127556839309448) (lf 127556839309448)) (node (lf 131407411765419) (lf 7969669054559328321544) (lf 131407411765419) (lf 131407411765419)) (lf 3285391)) (node (node (lf 11068532859376786292748) (lf 918844280247222316) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5839167571) (lf 8855446079352376918102) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 828747003898052630) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1116992772206690358)))) (node (node (node (node (lf 548875) (lf 1008918475777507404) (lf 548875) (lf 548875)) (node (lf 12819226795) (lf 1008923970718318636) (lf 12819226795) (lf 12819226795)) (node (lf 972894631594852500) (lf 8855473106447699329120) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712130791) (lf 1071957876719599642) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 7822239228152575868956) (lf 3288473613) (lf 3288473613)) (node (lf 2039993) (lf 9150593966940080570422) (lf 2039993) (lf 2039993)) (node (lf 6510321741) (lf 1130488178931875862) (lf 6510321741) (lf 6510321741)) (node (lf 3260687) (lf 972885277557702724) (lf 3260687) (lf 3260687))) (node (node (lf 14564139157) (lf 3892674600) (lf 14564139157) (lf 14564139157)) (node (lf 46734143692805) (lf 8855392024062220468288) (lf 46734143692805) (lf 46734143692805)) (node (lf 131407277777063) (lf 138004682702958) (lf 131407277777063) (lf 131407277777063)) (lf 3391821)) (node (node (lf 3422904355) (lf 737320) (lf 3422904355) (lf 3422904355)) (node (lf 1679437) (lf 8634040108973627719756) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 7969876220142187741192) (lf 1957999) (lf 1957999)) (lf 3416479))) (node (node (node (lf 73735) (lf 131948912263179) (lf 73735) (lf 73735)) (node (lf 91882494649641645491159056) (lf 16643981356) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1108004270019068054) (lf 138000118751274) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1121531562716496056) (lf 7969849215037097885734) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12013707411) (lf 8265006121918684200988) (lf 12013707411) (lf 12013707411)) (node (lf 4362575901) (lf 1080969471201902650) (lf 4362575901) (lf 4362575901)) (node (lf 105784551419033653416149022) (lf 1130507970409906202) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375389)) (node (node (lf 10604478619) (lf 100061598367784) (lf 10604478619) (lf 10604478619)) (node (lf 98531217785703672605851654) (lf 8855491103254022799424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 138003608223814) (lf 66528037642313) (lf 66528037642313)) (lf 3227993)) (node (node (lf 1035927981531652230) (lf 918834384642424876) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 647243) (lf 128656551526476) (lf 647243) (lf 647243)) (node (lf 1080995317913600174) (lf 828743704692031500) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 112159246352424))) (node (node (node (lf 614411) (lf 16107233392) (lf 614411) (lf 614411)) (node (lf 12349489300) (lf 7527172402059630149686) (lf 12349489300) (lf 12349489300)) (node (lf 123709622509781) (lf 1130511267736879112) (lf 123709622509781) (lf 123709622509781)) (node (lf 140754267504860) (lf 999900284157935664) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1220755) (lf 8265060165114212745244) (lf 1220755) (lf 1220755)) (node (lf 105565935485086) (lf 1080981565829988410) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101321433) (lf 1130522264866586662) (lf 15101321433) (lf 15101321433)) (lf 3309873)) (node (node (lf 4228112411) (lf 1053947873035026472) (lf 4228112411) (lf 4228112411)) (node (lf 48933166948361) (lf 8634031099575349706824) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030211084363) (lf 7453115184498247565320) (lf 61030211084363) (lf 61030211084363)) (lf 3359079)) (node (node (lf 1425579) (lf 475180) (lf 1425579) (lf 1425579)) (node (lf 6510190665) (lf 9150593983432754987092) (lf 6510190665) (lf 6510190665)) (node (lf 9445818464107210014896) (lf 1071957875780075532) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 131948911886347))) (node (node (node (lf 647199) (lf 85765799641116) (lf 647199) (lf 647199)) (node (lf 135802505322663) (lf 954863182601158710) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885001) (lf 138001058463756) (lf 16711885001) (lf 16711885001)) (node (lf 3482023) (lf 118759604551750) (lf 3482023) (lf 3482023))) (node (node (lf 14429905047) (lf 117658213859356) (lf 14429905047) (lf 14429905047)) (node (lf 1153027620231119024) (lf 7527172407557188288576) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1941701) (lf 138001058758704) (lf 1941701) (lf 1941701)) (lf 3440961)) (node (node (lf 12953313437) (lf 1080976068271767592) (lf 12953313437) (lf 12953313437)) (node (lf 58829979623499) (lf 8855473093253559795784) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224435015574619766954) (lf 828753600028393480) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3457393)) (node (node (lf 1433647) (lf 1117002666804314156) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 126458199326806) (lf 14295916739) (lf 14295916739)) (node (lf 2023603) (lf 828759098526138390) (lf 2023603) (lf 2023603)) (lf 117656804573242)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035944471588290644) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040583343) (lf 737324) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 131956428636256) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781943) (lf 828759099599880230) (lf 16577781943) (lf 16577781943))) (node (node (lf 401425) (lf 100066027552796) (lf 401425) (lf 401425)) (node (lf 33539064422427) (lf 8855491097756464660534) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241755165) (lf 138001058545686) (lf 6241755165) (lf 6241755165)) (node (lf 3195157) (lf 999917870841004102) (lf 3195157) (lf 3195157))) (node (node (lf 14564139145) (lf 116553870049320) (lf 14564139145) (lf 14564139145)) (node (lf 13490495683) (lf 8855401031261475225664) (lf 13490495683) (lf 13490495683)) (node (lf 9076870068535266394278) (lf 1130514569895690302) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211601)) (node (node (lf 56628540153895) (lf 15033172008) (lf 56628540153895) (lf 56628540153895)) (node (lf 7315496973) (lf 1053954470105006156) (lf 7315496973) (lf 7315496973)) (node (lf 13503521126143666798638) (lf 999873890375745544) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3539325))) (node (node (node (lf 1122439) (lf 1035951068658057312) (lf 1122439) (lf 1122439)) (node (lf 131954281685166) (lf 963870381587251254) (lf 131954281685166) (lf 131954281685166)) (node (lf 53332287348821) (lf 138002266234954) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007707) (lf 8560262118987189125158) (lf 1007707) (lf 1007707))) (node (node (lf 14161207443) (lf 9150449837458353291292) (lf 14161207443) (lf 14161207443)) (node (lf 35738356211759) (lf 13422362682) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025162911) (lf 1130522264061280282) (lf 123710025162911) (lf 123710025162911)) (lf 3227943)) (node (node (lf 15944730714125) (lf 1080963973643681832) (lf 15944730714125) (lf 15944730714125)) (node (lf 4899528773) (lf 136352327729216) (lf 4899528773) (lf 4899528773)) (node (lf 16175145191) (lf 1130531063375659082) (lf 16175145191) (lf 16175145191)) (lf 3391835)) (node (node (lf 57727649128457) (lf 1008906378532012076) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302214727) (lf 8634040113371674230868) (lf 5302214727) (lf 5302214727)) (node (lf 7584211053) (lf 7453151215494289850380) (lf 7584211053) (lf 7584211053)) (lf 117653515862027))) (node (node (node (lf 80999653353768227677749252) (lf 85764860084252) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638307581975) (lf 8265042165009354391606) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272279) (lf 1130525561388253192) (lf 15101272279) (lf 15101272279)) (node (lf 17248952545) (lf 882802288686039088) (lf 17248952545) (lf 17248952545))) (node (node (lf 14295408787) (lf 112160655638556) (lf 14295408787) (lf 14295408787)) (node (lf 35738356260913) (lf 131948912263226) (lf 35738356260913) (lf 35738356260913)) (node (lf 7181492323) (lf 1130500274902138922) (lf 7181492323) (lf 7181492323)) (lf 3522871)) (node (node (lf 6375858207) (lf 954873077803057192) (lf 6375858207) (lf 6375858207)) (node (lf 7047028745) (lf 8265105225299742343240) (lf 7047028745) (lf 7047028745)) (node (lf 61030076604459) (lf 6493920521460625080328) (lf 61030076604459) (lf 61030076604459)) (lf 3391851)) (node (node (lf 15704899755) (lf 963875879145439276) (lf 15704899755) (lf 15704899755)) (node (lf 7584096329) (lf 8855491114249139077204) (lf 7584096329) (lf 7584096329)) (node (lf 1153054011597586608) (lf 828753600833699860) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 900819990092513334))) (node (node (node (lf 1302673) (lf 954848888547016732) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925142) (lf 9150539923744552026166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905947) (lf 1130522263121756172) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211529) (lf 1044946176573243466) (lf 3211529) (lf 3211529))) (node (node (lf 10134659209) (lf 8486511165991677591580) (lf 10134659209) (lf 10134659209)) (node (lf 5033746499) (lf 8855337980866691924032) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 138000521019440) (lf 61029942616103) (lf 61029942616103)) (lf 3195205)) (node (node (lf 15101075615) (lf 1008922871206674472) (lf 15101075615) (lf 15101075615)) (node (lf 99740291233317385855918090) (lf 9150639012831959007304) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742797) (lf 855785093397463048) (lf 7315742797) (lf 7315742797)) (lf 3252619)) (node (node (lf 7449485359) (lf 112156226453548) (lf 7449485359) (lf 7449485359)) (node (lf 963886882651390098) (lf 136353804124246) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1859795) (lf 1044936278686892054) (lf 1859795) (lf 1859795)) (lf 954868683179196480)))) (node (node (node (node (lf 13020315782) (lf 14227767307) (lf 13020315782) (lf 13020315782)) (node (lf 62125695688745) (lf 1053968763756265516) (lf 62125695688745) (lf 62125695688745)) (node (lf 65427317907527) (lf 131956831289446) (lf 65427317907527) (lf 65427317907527)) (node (lf 13872496543863466164312) (lf 882806693175001126) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1187977) (lf 1053928081825677340) (lf 1187977) (lf 1187977)) (node (lf 32439015923739) (lf 900825483422728250) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832804045) (lf 1130514567211335702) (lf 14832804045) (lf 14832804045)) (lf 3162391)) (node (node (lf 50031738740763) (lf 131948911886376) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747322053) (lf 12885639232) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720846502) (lf 1130531062570352702) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375445)) (node (node (lf 88859811120682653817520134) (lf 1080992560946429992) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886822541) (lf 8855446073854818779212) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192090831) (lf 8560262102494514708488) (lf 132507192090831) (lf 132507192090831)) (lf 109960223064075))) (node (node (node (lf 9740061023700435124228) (lf 15033171979) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3959873587) (lf 1053942375476838454) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 1130485978969063432) (lf 66526963769431) (lf 66526963769431)) (node (lf 761917) (lf 1071957877793341482) (lf 761917) (lf 761917))) (node (node (lf 1220629) (lf 7896107269240841109532) (lf 1220629) (lf 1220629)) (node (lf 11732417495893935505438) (lf 1053954470104891450) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123160269275294) (lf 1130496976098770982) (lf 123160269275294) (lf 123160269275294)) (lf 3457321)) (node (node (lf 10537361549) (lf 117653516009512) (lf 10537361549) (lf 10537361549)) (node (lf 5973286983) (lf 8265060189303468556360) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404873) (lf 1130531064717836382) (lf 132506789404873) (lf 132506789404873)) (lf 3162463)) (node (node (lf 1400875) (lf 105557411708972) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1008922871206723668) (lf 7449731143) (lf 7449731143)) (node (lf 13577312605488510992432) (lf 8781316788803793485836) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 136348502523944))) (node (node (node (lf 112710479126669) (lf 918820090991149084) (lf 112710479126669) (lf 112710479126669)) (node (lf 11437512780695877238806) (lf 109963377180726) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622493385) (lf 666609718919331852) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162371) (lf 909831590682116158) (lf 3162371) (lf 3162371))) (node (node (lf 14295474325) (lf 8486457122796149047324) (lf 14295474325) (lf 14295474325)) (node (lf 106115691389105) (lf 15033172026) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859779) (lf 138000118366250) (lf 1859779) (lf 1859779)) (lf 3506491)) (node (node (lf 1826975) (lf 1035937872303685672) (lf 1826975) (lf 1826975)) (node (lf 128106595131529) (lf 117661166649416) (lf 128106595131529) (lf 128106595131529)) (node (lf 109412288176133265261412394) (lf 8559955857719852957704) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3178861)) (node (node (lf 33538124898317) (lf 1053947873035026476) (lf 33538124898317) (lf 33538124898317)) (node (lf 12396716463577138528272) (lf 1035945568885227606) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 1007699) (lf 1071957876316946452) (lf 1007699) (lf 1007699)) (lf 1008906381149601846))) (node (node (node (lf 1433735) (lf 1035913683047645212) (lf 1433735) (lf 1433735)) (node (lf 12953526455) (lf 8855401025763917086774) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357961242) (lf 1130494775867523092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326217) (lf 1044957171689521246) (lf 3326217) (lf 3326217))) (node (node (lf 1515671) (lf 123155772080156) (lf 1515671) (lf 1515671)) (node (lf 14161584323) (lf 8265060184905422045248) (lf 14161584323) (lf 14161584323)) (node (lf 65428391780423) (lf 1130531061630828592) (lf 65428391780423) (lf 65428391780423)) (lf 3227975)) (node (node (lf 12953297041) (lf 14227767336) (lf 12953297041) (lf 12953297041)) (node (lf 129206375243971) (lf 136352864600136) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315497005) (lf 999900281473581064) (lf 7315497005) (lf 7315497005)) (lf 3449251)) (node (node (lf 4228243495) (lf 1117004865827602476) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400632900) (lf 1080990361923141722) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 991349) (lf 8191210135125922136086) (lf 991349) (lf 991349)) (lf 954873081225707592))))))
set_option maxRecDepth 524288 in
private def p31137 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x75279cc16305a505860b08f389fa300840118c71190a02b40a181309f9f026c7be46978d2e1e2433b4f939ea6093a7c8cca90aae32d279ecf3d1e92086c7c84f3d9e7a17d42f4821702ba0b4c7c982791246330c0d880fd189512f625e8c409f27085c0ae82d31e7a3cc413681a9043617a42f9850f1f9a10cc64b8d091f26284a7e6c6430c8a18ec1e385d70b5d3f2e0f881f3197d3dde1e384be98df00c46728cdf18de05547bb426582ce09941694fc9813201827a9c0ad1ea53dce31d85ab0b6616d41d6822c9e7b0a0479e4f6b8c7606347b58f7313413f0e0c6850303453dfe7bf8f3a9f771ddc35b4f3f81c6324a632c093011e30ea33cc7770cf100fe01981b1007d199679f86cf1f763f0c7a486450c8618ec6488665029605346538f5502663d94043820f003a31942e98cbf071a076c2dd8ccd0aae28927ddc63b009a3bdc65f46658d9e32447dd80311e920ed40fb80730d1a199435182e1059609440714fc78aae33327c7c6651f1d3f1601880731f1603a27e1c0931f8304446214fbb814a02ac7dd4fbf882a10842618cd09f7b025c0394fbb9ea6329a7dcc08505a53ede31d8a98807f008c01f4fb58bea17a40ae8f5504f20b4a7d9cccd0a0634aa7d8c7890d053cde79b822a9f5f094479d4ebf994e140c65947738bce190475f87729eff3dfc35b4fad80663e727d5c6890f0e1a027c2c3bb077e34aa336c7050cd701cc33686928cc31ad435d86610cd619d43818f849f5319947d3c68d00e52ffe04b81f71f0232a466f8c45077e16ec5ff8ae3023e3e9603986890d1a198433286750dfe3e167c280429f471ddc37f4fa1809a07dc31d83b50b76306c5ff8ae3038a08ac36686610d121ad40398f9d023e329a7cfcf3f1a113e760c6819c9f370bdc21083329f330efc67b4f958aae0bdc23c8378845301340ed808f04511b3e7a38f750d9e33627c7c6a301c531be05280ab1ea632a2367cf8f1e921b3c7ba8f9518dd3e5e01f800501c508b611680729f2b076c7c84f93884234127c8c6450c86174c2dd8a2c9f1f33bc7bac21300763dd2367c21300763dd436746698cd201ca7c6c7770d453e2e3518f7f8eee1a32334c6690d1d1b3e04d8f7e845b1a44116866b0d9d3e267c38cb902aa323a7c3c14d02a232827c2c009065d08a60fb8229006200d464e4f838aae327a7c0c04b009a32a27bfc5f5049e3df60a280608d3f1e1c34f4f7b807e3de60398f359e6a19d27bbc42101d13dd613181a69ee707144a24f718c76075a7b7c4f306653db616f8263059519a633486a501c53dae0f9803300e608a434682d50cca0b2c35b825103353da60a680e29ecf084c13c4f65827e04ba7b1c7870d693d863c486ac9ebf1e1c37d4f5d876200d40a880730d121a3433086650e2a1bfc1ee84a906593d6e3c4868a9eb3057410482e3059d3cc62fa85e9007200ec13c8f309eaf01dc11a4f5582ba0b841674f5382c604ca7a8c0330362038c0cd86b98d4a1d9c35c4f4f81c600fc7a6c69f0f0e19d27a5c7890d2d3d267a4828b1a1d3d2616582811a1d3d1e31d8ef69e8b19ac35d4f438222316a3abc78f0ead3d0635d80730cd61a4279fc2651e7b0b84165406b80da01ac79dc18d03353ce60598132845308a479bc0730d9a3cd63c386889e670ef46994f3180fa01fc1694f2f8076084c0d34f2d850618aa3b7c03b042606a2337c5bf059b19bc3b742cb859a020c16546d7893e102a339c6730dad19c633887829e571bac16d4f2981de09e2793c6050a52187a786cf0d0db1182e305832908453c96121824e9e47184c141862c850f184c32a82870c593c2e3288f0a9e4318fc16d4f1f899618041f387490e46100278ec6eb0da31e643684f1b82d60b4278cc28f049d3c5e1f684530942036c2064f158516037412746238bfe188a789c61108ba3c4632a8735851a18b2391c77f0e451abe39a87990d5d1b7e39e874d0dbd1c7e38f87990e693c3e39a8f0d8f321de2785c53d0c513c2605182349e0f15243144f058e3e1ca63cc87289e0708cc11880889e0317c47624eff841e073a77ec77d0efe1d2277dc4f10c9a102a77cc01d064d3bde10781d09deb3bbc1a08d949de7194c3184ef18d6a1e1c3664eef86a60cfc6cc40018012001400083b1067e106c19680e51ddb1c04775c7670d493ba60af84be9dcf0f0c1c64ee5878e0222771c49b074d3b860af84ba9dbf19543184edd8c1e18ba76dc3af07c13b6617f8301049617f239fc7870e7d3b5e24d83aa9dab01d403e818a9da7020c0c54ed18c762ba2050c0370142011a767c35f008d3b3605182e704753b2e1ee8ec98df61e1c38a4431841616c2215c4310bda10aa25ecc5308f2315a25cc4bd010a12e2763c64105b21e343c786ec9d8b128c3274ec3891218dc1b785771d8311f432087351d7f1e643c54ebd8422074a75dc1e51d73190436587710f253ade24d864e9d6b18dc244836f09013ace32982891d6311b43164be79d622f3421d8be69d6310fc2228bb89d5f17fc29984490c493ab62ff86090c453aae15782b113c122d645a82ad11053aa61f783f1003d3a9e48f8579133d3a9631c823f056a0a9c1504ea3890a18dc25483eb08f93a86750843f08822bd2750caf308922c5253ecea114a6112453e4ea1887e110452b4e9f844a15f40f24e9d832e06e230fc5ff0c3d) (ReplayFast.packedGroup 6 0x3a415a8ad09fff3e040a58fff1faa094483383b502b6057c6498ce501563f142108cdea0cf0a747685065877e057c6974c9ba00a3e0431d81af82be32bc6908cdb1a36056c64c80ab1936052c1d980730d1a1ddc37f81af04a23454831c4211f89417e111822512a53e167c28d33076e34e20b4cd1b02d2326282ec68900e541667a785d6a0af41340fa8cda8213056c08450439f0232a40c686a6a0770d0c1f14fd99fb208041018cc69fb333540ff8d209e83075c6744259a086349a129cce108f23002114c503208505be12c82530ee504260b780830c76042411446a79e820672084c16f02be328481d8c910d4e0564647804b02960214041802f0c7607e40848ca50b6613cc7ec819d0d761d0c348903d812a01ca7ecc1b1036a32547ec8ca2821305bc648815f194240ec0ac8c8f0c76042464f8c9b88f2155c60341098d4e0564647804b010a00bc31d838d193a0bc417e85031936009419e832f0dfa1e243318017015231f40848c96a05317c42f4863b0a3e2b827ecc085010618ec81446e78b6641ac2d746a7810618ec0c6822983ae324a0b7c5f50bd2038482e905f04520acc12b827d0d4e1b9c7ec903d011a095c041863b14860a740eb903318ce3ff40b78a4c8dc7052c371503d8296095c0ff86a70cf93f6682e905f0452095c07085f50bd20acc13e86a70dce3f640af905919ca0a744924fd9805e07fc12b86a701263f64373804b02b2052c0418a4320ae0f0481e50578c76074c8164fd9810a020c31d85b30b5e13cc2da87d5a0ce0682373c1ff02b2052c0418fd90dc71adc3bb86e305811a9e12b81ff02b2052c042802f03621a9c8308cad19560b9c80f80950faa1b9c6545039853a290a353c1b104ae020c521829d20661a9c1738a4c8d4f407c66c4229a0ba419411481b11a0633cc173906c845305648328caf20ba415c070808302be418c82f802f0d4e340c11490691a4241c481c809320dd41c6042863b010616bc2d985f10bd241ae2e2851aa0d305646579057010600bc31d820120d6067435d87430e0641a468b84791ee22c742ab8cda8453415c0a58077010600bc31d816f05ce40e4049906f1a420f040e98cdb04520184638506f83e60214041863b0b6616bc27985b5033a419e778822ea0bf03840ac808320be057c8338fb5195d419e82f82d520ba0384041906703623ed4836c077010608d467950678106038482f906320ba18ec832906720ae012c0a58085010600bc31d8095076601cc34687770d6e067427985b31a4241ae2818d14a0d3021431d838d1a2a0bc421083bd06651dd606f84108bcf1e3c3ba85e68d4f415c0a5802f20d21a9c0cd5069810618ec833c1f91fbd419607080831f691a9e35d87430d4e406a831cfb51a35417e16a905d01c217d42f482b304ae09f482f815f127201dc04181b1046a33ea830c15f1971417e12b905f02b241842108cb2a0c3129c07085e90be610cc541505f950e290c08e816d112d41760708159010617a431d85f3194e3ed40af8cc719a2332c219842103ae32fc14e8ad0a0b72a1c15a8ad8a0b3020c7b84f799ef2011282bc0830c7606347ef5055882a131425c5053a03e33a2828c0832001413e1a18025008141360fd81f119e5412e1408276a09307ec68a4f6f840633a20d7c085010601f431d8d17071a345417884211ede06ba823c42115a14116128808300fa069a821c33d065d410627981a89f2f0b042da82d504753d3e04280830c76143c2d9467d805e19f43a186bb033600440038f4e8cfb00bc33e86a71f2d40fe1e08f32a07b01cc160868f0ece1b9281dc3bd193940e66798257192940de1048f38a06b3f545564f5b802e01cc7ad86628d8b1d0c36250338c76075c66b46e7831a0b0431d86e30dce1ddc3a186b70d22068c03984f307823ccc818c20b0b6540b68168cbca05f1bfc196502d853a33a2815c5c51d991c163748704a05317142d74fab9f5601ca813c68b00e5409610585cc8d2f1a5c062502399ae0a7467950219ff20b7280fc63b200d407633c8684a03702ac0715019890a0fac254847ea02f00ec7c9501582c608241675013809a0722808c1b90d7e1e02807c5a30c8619142e6500d855a088416e500b9ffe1b542fa8159025e04f4140824ea013081c11a5007840a075a802c63b1fed1b6e3c786daa0071c743748686a003027411a4fff8daa0a046564ffd813a01827fdcf5919553fe63be86ee8cd719ac38e4ff7841a075a7f7c33d19613f6e3108fb78c821dec3c7878c8d7f1dc435f46d58daa3f547ed8fef1f6d3fd62f485f31fe710cc08084289fe30d0c79ac0731e6a01027f0c10905dd3ede36a8fd51fb60a2c65646718ce21c9a7c9c207034d1cde77e84ca8dab1b5476846eb8bea3e4a332c66519811b663c787368dab1b5431d8b31051617d47f08d028dab3fc431982d5054e0b2c61a8d031f6e08fc15186d90dba1e643bf86eb0ef21b547f9828f0c76309a7f9c6090c42096c0d982d89fe318ec4d04f2b8db21e647954fef82b23fb60bd812e8efb1dfc3be4feb8d2201ca7f4ccaf02c232627f3cc971fcb058465647218f1e1c827f1c0d9049d3f861278f5319593f7e0eb8cda9fab0b547ea8ed09fb718ec7ed4fdd8b762b9a7edcfd515593f66019863b1e76075c6544fd785be32b27eac63b1f6e0ad45984fd38c76)) (q (ReplayFast.packedGroup 6 0xe3404485af0b660bf484dd09b0755428623c8151009600bc31d8095076601cc344868d0f0e1ddc38a86ff214242962d785b30b6a13cc69590a387660254017834307c612a419850a1809611e404a8151005e0ecc039868d0eee1bfc34587890d861ab434487870cea00e403d8d2b068641040e4909d0246427e0028040a08300bc00a818d065e4104666509d826a01843238645074e31d402a8ac0a12b4234843d08719bd422e31d8f5d83ae33827aacf5d1eaa085c84a8d1a9eab425468d8f551a113e962da822e9ebb3e94025863b21160f141c4838d071e0bc484e81ef042e3d7468a509d8c8a18ec84583c50712191c1c682fd0756006c08486430b5e16cc044909b813a426629b85d68783337c64983bd06860f02845cfa508f2345c10b8f551a0d3e9623c863b053a422c00d807f0102075c7d2509784ca342284ac63b053a3af467250919a2e085c848509381360222848c2651a0d422e31d829d2116423e75e8cdea11b18ec75e508b853a421e23c81090c8e191431d9085078a0e241c6838f05e20bf41d590872113012c7aec09506863d72843c63b03de07d404481d7013a335a842c63b1d7a3382841c68d0cf2010a084c095021142066a08421194941e62f985e9086641e20b4c421159904260ac8169021232ca83ec00900813e5614e8ad89e671a4c039410982d2056408490051f02052c041807d005e05740af8d151f2a06bc039868f0ece1b947995069853a418631d9044a093328423c8c9e9e6740147998cde9f2b41248028cde9e9f0ed469942599ede3e520d7c3b31a5d05a60ac8109200a3e040a5802f04b20ec40b48cbd195241a40fe807282d305a40d78259021240142f4863b0be605740af906119b634847a78c990866108468b855708f22f827caccdb03fa34820b4c1af076209640ac8109200a3e040a5802f01c2059c0b48cdb1a4207f4039868b0f121c247a78f951a2d3d3e0ac8109200a3e041d8814b005e06bc12c8d2119b607f40398085010601f431d838d1e9e0bf46885079992633947ccc42117c506be1d88259035e056408490051f02052c03e802f05663dbc039868b0d1a1a3c3c487770ece1ab437f874120d2056c0af907f20fa3e6409180a9015641e463e4f9982be056c0849005010a00bc31d829d1f32324c6728ce1068610841c682f1065941fe56c829d1926339421084b4a0fb056408490051f020ec40a5802f04b23dbc03990690d1e1d9c37281af00fa04748028f6f1f2641ee12882c2a0f317d42f48f93049a09da834c3b104b204240ac8085010601f431d9069071a3d3c17e8cb0a0ef0e3c1c4507586860102839c38f07b941be20f8772857b13cc0d6823504a20b5415e506d8be6129c2f4843315b22b4423c906b8842327a834c109200a0564832d00b1f2232f2827c55706f13e660a5815b02be324c672842108f212d27b7c1fb1edd3d3e34687770dfe0bc4017833d20820cba69bd04f196109661d880850c76020c2d785b50b6613cc0848f4f02b240147c0814b005e3e6412c8ce703f60d0c03990650d1a0f7c3bb838f0dfe0e2419782f71a6d09667cc80850c76020c2d785b50b6613cc0ac8109200a3e040a5802f068e419412c906906620cbc21082f105ee0e340ad8c9ea0d33e040a580850c761bfc38087770ece1a34352807303f632a40ad83df19260e3c0558421071203a467082bb20cf11e456c4259805e02140a58109200a05647c080830c7616cc2798f99068e41942d785b502be33940fd83e300e613143498705005e0cc4197841505ee12e412c50658c761c6438e87770dd21bfc349832f00e60bc417b81fb1f4b0e346704f99835e04240ac8f99195e3db46564f99810a18ec04185b309e604247a7814b1f32347c0b3816b0686328c7d28d3e9f33021431d80830b6613cc0a5802f068e41840ae815b193202ac7cc506182be057468d50599eda34227d2c0ab078133fe33c8718878300bc7cc41af821205640a58085010600bc31d81af19560f04679816702d61b3c64a8cfb0b663d3c05584f319fe33dc1a383bd1f3310840728eed06610f0608481af010a020c32186450c763e947cc83c11a0141162ab8ae89fff0ac43b94fef83f60a74009801502520dc40e64fa582b204248028f81035e335c0fd814b005e01cc34787670dca05640d78cab0212052c041807d200a335c0fd8f33853a0b0c64dc251034d06be08480850106190c322863b035e0f0682c85ae858300bc7d241af82b204248028f81005e18ec3679057035e326c08490050d9e415c79983c102b204248028f810d9e415c0a5802f00e61a3c3b386e5193641141604f3382b204248028f81029600bc816815f1a823ccc039868f0ece1b9482282bc9937042480286cf20ae05647c0814b010a00bc31d8c9b1fde32f4816815b02be32946a080ab1e6601cc345868d0f121ddc35686ff025211e469c838d1a660bc417e8421065a0cf46944fef805e056408486cf200a415c64d8f810296021431d8fff20ce155c1e080730d1a1ddc37f906920c232d40ad838d191e32cc17882fd08423fbc1964259810a00bc31d8d35071a34bc17882fd04b10f061e09064a0d30a740ac8109200a3e040a5802f00e61a3c3b386e5208a0b0a833cf81029617a42f98ca9076a056c0af80731926339434680ab0eee1a8c66f84210866) (ReplayFast.packedGroup 6 0x7f4084802f0c6606342818f31034630d4841c25105a5406e7ac8d14985f156460e815100960a740fd901b012a40fc01780730d121a3c3c387670e2a1b9461782c2a0df0bf404e83aa985f17a42f8851f15ca40fc8378c2f199541be31d8ae90b220d0c1f184a91fea2b4280dc09519aa07ec2f485f10a3e40fc01780730d1e1d9c3728fa995ca0b0c617c197128930762ac8c1d185e401466d8f590d9d30be2ac8c1d1a4205bc81f8151009618ec6178fa9010e07bc1078205071a34546638cf305fa140c04981b1210e34427d4cf71185d3d7616f8cc29a433d246904c2f983a156481f8151009600bc6748cbf19b608047ae80951f5230ba7aec55919d232fc1008cdf02de18ec0438f5c985f1a8c08482d304a231bc649826519b1307631d81d502de18ec60e8087071a0bc41c4838f03de422466f4c1d82de156404a8c1d200a337c8028f6f08e611dc31d829500f63d7214ad005068640fc0258151005e3dbc039868f0ece1b9467486430c8a0a5414d85d32106335a14dd0051ede0afc16a8ab70c86191411d85cd0a7e3d5214ad005207e012c0a8802f1ede01cc34887430ed21a343bb86ff19d230bc319829b052a3cc42798f55807606a2798c59b1eaa166260ec5590c763cc40eb8c1c9ed7008402d4c1d8ab240fc025815105663f6401780730d221d0c3b4868d0eee1bfc2f4863b0be2147c23984770c66337c6178cbf0a063074572859905360a547aac5751e8300bc1a1909706620bec8374f318c763d02280c0ff04e913f669c85f10bd214020b7c55908f211cc23b903f02a2012c017809502de07bc039868f0ece1b9427e8ce11e62345c1098209199a33e479bc1b11ed53cc623c8d390c86191414e8f31040e4272798c4791e6234e2280c51f1f662b9227ed03f0096054404a802f03de01cc34887430ed234e461b86330c8619141079005040a345c66685d319f216ec0d8859715d6166479b829b052a140427e85790ee505be23c80950ab234e42398477207e05440258109005e3d547b88ce103fa01cc345868d0d1e1e243bb87670d861a8c35b86e502de00ec8528d1705a6094480d50a59a72190c322829d0112028c84ec5d319f2420e2dd8aea82df07f40848ccd02de345c16982cf04a23d420b7cccd031a07f461b8151009618cc14e81c9039a0afc1618579055a15540b74f558ab20f227a8c02f1e7606c468382df19f13cc614e815103fa0b0c23c8ccd04ae4124693c0ff1a0d156631d8f310ab20f141c4838d1a5e0e3c17882fd1a4e009419e804b005e02541d88c3903de082c10a821719f6334468d81b1029e420a61cc3b1012a18ec2d785b30b6a13cc1ef8ec9212d15667988d3508ea11ec61c8f55009600bc319863b012a0ebc7a8808703de082c10a8217042233ec6688d1b19ca06c40c6814f0d4e01cc279868b0d1a16a43c487770b6a1b0c35b8f37039a3cec0ee81d90ab205ba7a8cf31012a0424017863b1ea216bc2da8f7119ca4274036814f1f0e346c16982cf1eb2094413682d519f63344778c1b1045e3bc479d509d8c7616cc2798f311a6a04248528d1b05a64274697906d875e00bc17b906ca14b18ec2d984f3075e0254025802f03f601cc345868d0f121ddc35686c30dfe3fbc6979097805e41b61a1832e9ea33cc469a807b1a5e41b468d8f7119ca3d4484b8f868d6b3cec35a86611f4b1e1c27986cd1f4a16aa7a8c109059e0b4c1a18f311a6a0bdc1d78095009600bc31d909d065e13cc2d585b51ea207c467d90a185be34227a8c3af00e61a243c387151ea142761288d35075e0254025802f0dfe1c043bb87670d1a1a9403981f919a2406e136901b209141b67988d2f06860bdc03d83af012a012c017863b029e3dc467281fb00e61a2434687870eee1c5437f832f09e616ac2da8f5187be0e3c1c9806518f1332601783bd1f52332267ac093011a31b2664c02f0dfe1adc197833d199233d40c681b103393cc6798821703de021c23c863b1ea2345468b8f5d87120e341c782f121113d467988215041607bc043847308ee11e40a88f55009618ec7a88f5d07120e341c782f105fa41b427985a90b6a426a841d08300e5426e0a8804b005e02541d9908900e6348c344834d212b1e1c848c71507bd421e19e82c0a0db0544025802f012a0ecc8448ccb19ee0634820c1b10d4d3d7601786330c7630dc67c8ccd012a0ecc0c681b100e61a9c344868b0d1a13cc3c387890eee16a436686c30d6e16d411581cd033615e40ec84d702dd3d46798821100fe421a798c1090c8e190c322863b20da16bc2d98f31071242541c64f318c7641b42d985af20823d7423c81510212345c84882cf209202ac798810905a6094432186450bae33e428781f1199a06347a84f319e060b7c798506d9eaa410423c83c51a5642448364f5d88f2042432186450c763d742d785b321160e24846838d071e336c66f801b05e20b3c78190890bae335c2878fca9ebb18ec1e28f5ca083042432386430c8a18ec82083c507120e342d785b3212b006c17e909b0111410684a81fb214211e40a88f55009600bc31d9049015602541d980730d121a2c34687870f121ddc38a86ad0d861bfc09190a50766020403d8d2b0686410484e81c8a12b11e431d908b212a0f1400d838ca14300e47aa81090c8e190c322863b212a07ec85083c50712))) (q (q (ReplayFast.packedGroup 6 0x1a243c3871502120b0c25f84c50c763b6c2da85af1a650b0e1e38d32831f30d40fd804b029e00bc039868d0eee1bfc3458789053a05bc25381090c660b0c8348c37031e130c20a8343065a1b0c356804b0026005417c8123039a072424582b10aa23b020c7cc3503f60b0c834818f0b1e0a7427e8f4119f113f61a1807b010e00ec025814f005e01cc34787670dca1a343bb86ff0d121e1c33a81cb057b0af484b41cb805e41f20c8c4c507c5063e161858f186a07ec025814f005e01cc34587890e121b0c356829d09fa163c2f485f10a3e0a740fd814f009618cc31d847b08ea3fbc2ab8375039a2b840e5857f002206340c8818f09fe048c6168ffe858705bc32186450c760b0c81d90591a720f1c82ac2150b5e16cc28785d6a0770b0c61a829d20aa333467c81b112890b0e61a81fb0096053c01780730d121e1c38a816f021218ec161820720b234e41e385af097e16d4262903aa0b330d40fd804b029e00bc039868d0eee1bfc34587890d861ab434487870e2a05bc0848fef06863324196838f07261054261807b078e019463d42c382de17c42f4863b20aa34e41e382c2a0ab30d40fd804b029e00bc039868d0eee1bfc34587890d861ab434487870e2a0a740b78fef021200bc1a18cc9065a0dbc20a81cd098606341e38cd4999300bc1a1832d20aa0f7261ac16f199230d4765908d07623d3a765c3b119bd30d67e98109078612fc262863b071a0bf41788389071e337c66e8c35067a3b2a664ccc9076a3324101814f02de012c01780730d121a3434787870eee1d9c38a86ff0dca41648028ce119be3e5e802802f05ee30d47cb8cd70b760d0c1f19055065930d6084802f18693e5e10382f70076080c017807b068641b419684f3082a12e426281ad07c609447cb505999923f4c7d44c358986105461a4fa98406012c0a7802f00e61a343bb86ff19c232fc66f850320d933260b78cc91a720ebc674900505663f640a7804b005e01cc34687770dfe34cc17b8343021200bc31d832d082a130c04381d29993042431d83c7097e13147d49005042a16bc2d98cdf20b216d42878cc919ce1bec1a387870e2a0f8a7d4c6e7203641647d45073836219f612b867ca0b30ec41d78d2aa03707d40ff8cc09f53053c025802f00e61a343bb86ff19923e7e31d908e999304241e384c3082a00bc84282f7186b0d0c19646e7878e15662f885e90c760b0e10586e68583028c04442bf815608a612b8fc482df15640b782291a5e0b0404a82bf1a360b0c7cf8f868587350461a81fd077e012c017818d0586140c66486a6857f0254025814f053a350415f8cfb1e83190c32285bb0ba62baa15fc2bf1a8234bc1df81fd005e01cc34487870cea1a343bb86ff1e8200ec34787670dca081c7d4909709e641ec0d64fa9840e18ec178838d00f60a6a7a0cd411a5e0efc0178cd10a063cc683e832e858315640b78d411a5e0efc0258ce5200a33441008503012a3d1c68d814f200a334415f8d2f203e0b04664c1b119f50afe1a18d2e845315640b78d411a6a08a40498cfb1eb2346c80f82be983b140c57042298ab205bc6a08d350452346c7a38ce50aae307461accd120b21b3a60ec16f0c760b0c67d81b113410b0e084820921420b3a114c55902de35041149005057f41a467242298ab205bc6a083bb0096053c017820300e61a2c3c486c319a23f4c6728557053a06340e6416f812a30742ac816f04520afc69081fd207e0544025802f00e61a2434686910f0e1ddc3a187150dfe1da416186cf19e63454618c5bb08ee165a161c559207e012c0a88c1d02de08a415f8d2103fa00bc039868d0eee1bfc34487870e2a0b0c31d8ae9203611de017863b068611cc2c88c3488e70d0c017863b18610b0e025815103fa11cc23b829f052e406c01780730d121e1c38a868d0eee1bfc31d8343058613fc27d85b7186b0f8c1ef84a9071e0cb4178838a8b6f17a431986430c7616442db8b790ee617fc3008c35184e2f647b684630c590b0e01780730d1a1ddc37f86910e861da43198f311eb230d215fc15100960a7404a81fb207e00bc03986890d1a1e1c3bb87150dfe0b0c15f863b15d240fc01786430c8a174c57585910b7633dc1a18c31a12e0cc417884a920e60e2a15fd03f03f600bc039868f0ece1b9432186451a02174c15f8aeb044e2512161d03f005e01cc34787670dca0b0c617c251202d166e03d823a845302542ac816f183a166c6178d210c76021c1c682fd05e207bc81f8151009600bc039868d0eee1bfc114820921523324281866484531564690802f1a2a331c1148d10985f18ec043838d05fa0bc41c4838f03de40fc0a8804b005e0a7481e81ef0bd217c428f81510c7630bc5728ae90b22426a617c68f0ece1b942f485f10a3e3ea466a459b812a30742ac8c2f0bd217c428f903f02a2012c84390a9207e012c0a88d2103fa00bc03986910e861da434687770d6e1bfc34487870e2a11cc23b86332156140c7ce90a315ca166c0d88575053e0a5c6188f40a157331c332c665198542a668a8ccb1e6e33da843c559207e30746178d210bd217c428f908715ca406c853c5031eb2331a843c04b02a207f4017807308e611dc14f8297210e4222852cd15059e427616f8d04a10f421c80d508982123d766638f5d059d421e34887430ed21a343bb86b70dfe) (ReplayFast.packedGroup 6 0xe4c0328c72956b053c0258fef0d27407c66f450182de17c42f486930ab2147c2808cc71a3e3482280c6930ab23f641a183b102de012c084802f0bea17a431d814f00e61a3434787770ece1bfc3a08ccf082a028c55a838d00360074044820520fe14040794ab58d1a1ddc37f868b0f121c242f485f10a3e0ec40b7804b1e82425c55a8fb30a06413c80f8cbe956b1a343bb86ff076205bc2f485f10a3e3d0484b868b0f121c241a1804b1a8234e466a9053082e0dcc27c829d1a7a0e446a18ab506b634a27a0c32b1801333e196833105e20bdc2db8fb31a711a4e0b785f10bd21a4c68d8cc702a2333c6908ec18a3e347e2818c00999f021c1d8804b005e18ec1e28d17199e41b427984f90b56171468f4ccf8dfe1ddc346807303f231fe80f8cda8d270d0c1d8804b005e053c3498fd900e61a2434687870eee19d437f8ccf01ea01040048023212e32342818c7e999f012c0a7802f00e61a3c3b38741010e05bc7b8907e870700bc1c14693829e0ec4025802f1d821a4c03981ff19a2108420b8c910202333a349cec1078a021c1a183b102de00f431d868b0d1a1e243bb86ad0dfe063c84b84f30b56171414b81010d253b061e2814f010e0d0c1d8804b005e18ec651807303f607fc69fc1d3197d328e017868b0d1a1e243bb86ad0dfe063c196469386d62d9214bc29709f233442108c90852f34fc2108ca2831f053c0b7804b00260bdc094829d210905be04a816f052e063c3498f411eba1b3c7604f5d9eb23b027a0c1090c86191431d82150b5e16cc68a850f059e42742eb469382de063c3498d211d823d6432186450ba6332c67b81b10b762692760c16f031e3452691c0731f160392349c16f052e15643498cf70fab07cc6654693831e0a5c2ac816f1a2a13ee084802f0c76085c16782d30b5e16cc16a82510b6a13cc67b8ccb03621f521c1c04100120cb20c8c6430c8a18ec82a416f89f605bc0848297097e13142618415031e012c01783b10686064480283831a421b3c66d8cf303fa16ec1f1871d0dd21a4c039811f1e810e0e10a8d2283230d0c1d884fb02de042414b84bf098a130c20a818f009600bc7a78d211a623b0408f807303220e0a760c5e90be2147c7604f4f86860ec40178d2303de085c1088cdb198e33cc0c681b11e9e0cb417882f70b6e345a7a7c63b0df61c0c3c387430e2a1aec1f1819d0b6a13cc2d44ed184da0b4a27dc297021213ec764c0a31859348e1d8863b0b5e16cc2da84f31a4516de31d838c89f7063c14b85591a42429c017829702de04242618415097e13140c785591a420d0c2db8383077e17a42f8851f009613ec5724d2386622b8676483e287070efc31d86890d1a1e1c3bb87150dfe0f741968331071e0bc41c18fb28b6f0d0c0c782970ab234841df816f021212fc26284c3082a012c01782f7065a1bec37f87870eee1c5434683dd06de3b4427dc11f00e607bc1009088852f063c0b786430c8a0f1c69082971a2a13ec67b85d30d9e16ec66581b1134913ee0848087031e0a5c852447b8362267214bc18f02de0f1c69083c30c86191431d8d23052e174c23d86cf1a2e33cc2ab85bb184911ee0b783c70c86191414b85d3031e348469181fd07860eb4025811b005e17c42f4863b0a3e0a7c2ab819100e6047c574429f805e33e46668fb303623e820c8c68d0eee1bfc34487870e2a0d0c01782f720da0cb42818415198212e42dd8190852f063c0b783c315c20a5c68b8f6d1a0d0a5e14b818f02de0f1c69090611a450a5e0b783c3031e0a5c7ac8d16852f0eb4025818f02de0f1c6908d2303fa00bc08f80730d1a1ddc37f86890f0e1c5414b829f15c20d0c23d847505ee41b419684fb09fe105425c84c50b6e0f8a570c18f02de348c1e1808702123d3c5708d17059e0b7c6834ae182de0f1c2f485f10a3e063c6908087021218ec2ab8ae10a063d727a7c18f02de0f1c6908d2303fa0f0c1d6808700960424017811f00e61a343bb86ff0d6e42240c6850320da068c8418d169a4705bc1e3818f1a463d3c80286cf19b53d3e0b783c70c86191469185d30686063c6908087023617c42f4863b0a3e074c5ff4ec195ca140c7a08cc09a6307dc1008cc097ff00bc01e8cd7197e06c42818bfe9a47063c80f8f5919b5332601082f70726016434286830eee1e2437f87171991063e04a818e986f095c2ab8a3e985b00ec1038088831f05bc084818f078612fc6168c371a460734692c6430c8a18ec1da90551a65348e31d816f07860e3417e8d2305e20e241c78ccb1e9e156467b81b1004a00bc1a680430cee1e2437b8312986f0ec46164c35868a0cf46924c2d82de04240c783c3097e131431d838d05fa0bc41c4838f186a07ec0a7804b005e01cc344868d0f0e1ddc38a86ff1992348c27ec34d07b9073631d838d05fa006c1c48645040e022404e8ed6831f063c1d88d2b075e063e61a818f039a41a469541cd831e30d40fd804b029e00bc03986890f0e1c540b782c31a6613f40e68d2a89fb042425f84c50c7608542d984fd0a1e3f3227ec2070c7616bc2da85c507c60d5c69841cd82de042416184bf098a30d40fd804b029e00bc039868b0f121b0c34487870e2a0a7431d8ccb031a07341b78d3309fa30b42d485b51db530b601784f30d4e06c467b44fd841613f215fc14f00960afa27ec02f00e6)) (q (ReplayFast.packedGroup 6 0x1a243c3867504ca063c0178acd19a909962f485f10a3e330468f8d00845f049c1a1829502de190c322863b045e085c2d785b30bae14fc5b2422f852a049c0c88109045e053c76084c3097e10542628f4e845f0d0c14a804b005e08bc82680730d121a2c3c387890cea1ab41328379053a331c566c1b100890de60b7804b005e3db2132c04b005e0a5482680730d161e2435686890f0e19d40df816f20463db2117c29504ca08bc80d81f3198d08be132812706864234025802f00e61a343bb86b70d161e2435686890f0e1b3433a816f0c7632fc66d81b11e82010c2798005000e16a4094819b0b6a0ad41174265852a423466b4127852a05bc32186450c76099480281270d9e174c3328379029e3b046908cdb078616ec68b855718050de60b7829504ca401409386cf0c8619142e9866504b20d0c025802f00e61a2434587870f1219d435686c306f21a4c14e86b5831e3482349c16f009600bc0948ad7000a00440218223039119968118ad886f3190c32285d319ae071e674818f8b763022093c265010e04241e381271d823b447c34127878a0f1c1329005010e0d0c14a816f021200bc2f4863b0be6049c16782d305aa0944131826d0866063c1bc81f1053e2f840e38acc86f30d0c14a804b005e01cc34687770dfe1a8c349829f1a120de4835429f99f6108464a418f99ca338464982f718de108435487050659049e1e283c700f6021c1a1829502de012c01786430c8a18ec332904d00e61a24345818f0f0e1e2427987150d5a16ac2da85d707c60f7c1c7829f1a6a346c1c9829d18f2049c09a8062853f0d0c0b784c91a5a346468b8391053e3442332c3c5078e0994802808706860a540b7804b005e190c322863b19b6339466b8ce103ea0bdc039868b031e328c3c484f3082e1c242d58ce306e6175c1c88cdd053f0d6c5b24265852a05bc08d85f10bd2190c322863b04ca174c28f8665029e05446908c090b76330467d8fa90a060f0c5fe8557053d199614a826517fe021c0258109005e01cc35a868d0eee1adc69882d31e9209447e186649a63099435a8343037e0a545ff816f1a623d447ca8cc69ea3012c01780730d161e2435686890f0e19d40b7811b03623d040218503000a348481681289a633e546794bff9fb234c47a446b5852a18ec043811b068609940eb85e90be2147c32186450ba62ffc6744265810e0d0c14a8109005e18ec1e3826500da05447608cd119f60b3c16981b105aa09441bb86b519c90dde0438f7084cb0f1c043829500960424017837705a609441328cd119f606c40f980731efe3fba132c2951f4a06fc1328fcb03f23302132cfa50212021c1bb82d304a20b3c16a83c506860a54025802f00e61a343bb86ff0d6e09941bc8f5119990de6025802f00e61a343bb86ff0d161e24384816f05ee41b41bc84f31ee73dcc0e28ad884cb021c0178cf905ee0cb4677842104ca32527d2c08702120ddc16782d506860a54025863b1f493fbe31d80870686042416782d51f4b074c7d24fa9810e40ca7d2c02f0c76335c65f81f3036201cc7a08fa50d113df614e894086ef021c1a1863b1efa075c1bb4f7d878a01ec0438343052a012c017863b209a01cc344818f0f0e13cc38a85ab0b6a0f7c696838f1a2e0e4c0328c7086ef01ec14a804b005e335c66d8cbf03ea06c403986890f0e19d402180210046319c7be8c80852b04241bb8295039b0eb41d883af035e12fc0e68d2a9f43155c6954f97840e3e5a14ac377040e0a547cbc03b02120b0214acf5905293d7617b904e8d270cb400982f701d2327a15ec42101c90a5614a8d1506ee401414a816f1f510a561bb8295029e05347f78c98852b0ddc802869304b205bc025802f00e60a5434587890e120af468d8d210786345c17b8f5c857b0ddc802869304b2012c01780730d1e1d9c372868d0eee1bfc34587890d5a0a5403d8207007605bc7cb829d0252004c15e4f97a00a33941e1868f0ece1b9434687770dfe1a243c38715200a414c7cb8ce0852b1a4c1bb816f052a3e847f7cfef1a053e8625385e90be610cc7cc8c98852b012c01780730d161e2435686890f0e19d41a1807b02de3e8434787670e820ddc103816f096a12c420e84c705293fbe01d82671f253ea67ca8cde9d83053c0a88d1a8d271a4c1bb900519b2340c696c16f1f291a4e03d8377040e00ec173823b0b4606a20c7c68d0eee1bfc34587890d5a41b484b818f1a2d0dde7ac83768a03095c54343778d260ddc663850102de34b42ac8d211a2a17c42f48ec09a5b05bc02583c7078634546908d170a060bdc8368f5d0dfa34a63c4870886ef0ddc349c3ad07620ed42ac8d3286ef14041bb85591fb21a4a55ac20501111a4e08484c3082a1564025814f005e01cc34687770dfe333c34587890e121b0c35686890f0e1c5425f84c50c76332c69982bf193a109c696835507ba0e3c34983891a551a4e0b7804b156a413c3494ccf805e0d0c66743778a020f1c7ec804b029e00bc039868b0f121c241e1808702de18ec7d48343058634ac69483770aae34f27d4c3c70786012c0a7802f00e61a2c3c486ad0d121e1c33a816f1f42414c80f8fa89f430a747b6d09f02513d0601780730d121e1c33a8043000e1a9a280c5011e8234527aed04f18fd3d06280816f15b20a743494d3d83a6337a694c07b071e) (ReplayFast.packedGroup 6 0x3dbc14c81610266029466f8c9d009a01cc7c9868d04a23e3a25ac12702de0b0c35a81cd1fb212d2161c087024e402c16183c31f422b3225ac095075a021c084802f0c760a640b08133014a075c66f8ccb193a013412b866888ef0eb4093900b005e0f2402680730d1a1ddc35184730aae333423b8c9e88e700bc652847719a90f261d68087005e422c65f8c93009e095c0398f8b1e7d0a660938cb282df021c04081cd024e402c084863b0532058409980ad03ae3dbc02e81a909e605bc1e184b107830d0c04a83ad010e00bc336908b191201340118f3482df073414c816100ba020404381a91f260944279863b03ae3dbc1a18095075a049c01786b502de41e402680730d121a343c387770cea1bfc798416f8792049c35a80870c76042414c813303ae3dbc0528161012a0eb4017816f009a01cc344868d0f0e1ddc38a86ff0d4611cc0718ca082df021c31d8109053204cc0eb81270d6a058405283c119c90176043863b021204cc0eb80a502c2049c80585f50bd209f402e83c302de12c60a98ca5193e0a6e2ab8c9282df3dbc04a83ad024e402c017829b083a0134039868d0eee1a8c0b7802f0a06329423bc25701c50a6e2f485f10a3e02541d6866d199a08a614d8c9e80bb05842fa85e904fa17c428f80870c76042409981d71ede029400e812f026a0d0c04a83ad024e402c01786b507920e2c1c78297045241e402680730d121e1c340871507be2b640e2805d1802164420fcf6518f50a5e2f485f10a3e35046688ca10a060a6a114cf6f06860254093900b005e0a5c20e804d00e61a2434687870eee1c5437f83dd08ee12a4652822919a910766748503197d0a5e2f485f10a3e3dbc04a802f0582013414b42c1997e324c14dc25715290a661a18095075a01ec0438127201600bc3198c2b197a080c16090051f0232a47c885550aa20f0c35a8cb900e61a24346868f0f0e1ddc3b387150dfe1b943a08477053612c425a82930532131c20f841d0ee50b060938cbd201617c42f4851f194e140c80f8f91078630040938cbd194e140c2f485f10a3e080c04a83ad005e1ad41e48cb9108a0a5e03986890d1a1e1c3bb87150dfe11ca0e6c1270212082c04a81cd195e04cc00c82c1024e3fa46578fd1005e0eb41e283c71a2e346c68a82f718dd07360e68f970ab107360e68127078e1ad41d68081012a082c084802f159a32cc02681fb02c204cc0398c9d014a1a343bb86a301c6337412b8cca839b049c1e383c5039a17a42f98297196a34d40b08c9f08663e6214bc297200a049c1e386b5075a020404a820b021200bc3498161026602940d484f320da19b438081fb0ece339464986a505791a4e14b9005024e0f1c35a83ad00f602541058ca903f61a4c1c7839300ca318a14bc127078e1ad41e283ad012a082c0848297199a422c65a8d3503fe01343ea4297824e0f1c35a83ad041618ec384816103ae0a5c0fd81ff197d0a5e17b804f06860254105802f0c7619b403984f30d1a16ac3bb85c50dfe0a5c1964709824e0f1c35a83ad012a082c31d8ca703fe19b427984f90b56171465d41cd812a082c0938109039a32bc09980190582049c7f48caf1fa2402c01783ad078a0f1c68b8d1b194634521b8c13300320b020e6c095039a042476480950ab2073609383c70d6a0f141d68081039a07ec026820b005e01cc34687770d460dc43848cdd824e04240178cb302c204cc64e80a501c609447c94709824e04240178709196a34d40b08133193e029415e4371839a01340fd8127078e1ad41d6802f00e61a2c3c48663078a082c660804d024e402c084802f1966332c6958133031a0dc405280ad002e008c6434cc1824e0f1c35a83c5075a04243848cb51a6a33343eac1610266327c052825720c507361058109012a1f5480281cd1d92049c65481611926042409980ad1902008c805802f078a0f1c8458ce5159a328e1b88c6f868610840208bff865a2ff67af867495af18ec7ef47d58ab202541058127078a0f1c3ea8acd21161ad40ff83ad04161c22566c63b1a791f5631d8d3e8e13049c805836f0d251ad60a981571942058465c4693809e0d0c017863b0cda01cc27986890b561e1c2da90908cdb00bc027866d20d9049e04a81268ccb331c69085f10bd218ec28f8d150a062ff227dc0ff04f90de61da8f48852b00bc7784265a0b62c7a117c415098505be7e38cd4824f0a5409383ad00e20ec41da8d331a4a13ec67b83b5076234cc0b78ccb1a2a06c48468f7d1d95071e14e82571471049e11782950c8619140e385d3024e05bc0c78d32845f0a540938cf6838f049c08481c7042e0b4c11782631a0908be14a8cf7045e1f5427d422f8212085c1698251009600bc1e38ccb1a5e06c40f981511e8e01cc7bf8cde838f049c68a816f1f2a3e7c093c29502de17c42f486430c8a08bc2e981270d9e3d2428f818f1a3e3302093c2950c86191411785d302de09948028665024e053c35a4127845e0994802825902de0a5433281270686012c017863b00e61a2434587870f121c5438481c71a42336c2dd8f5d07be41dc68b41c7845e09948028259009600bc039868b0f121b0c35686890f0e19d40b782950c8619142e986650686071c14e869284cb0a543218645045e174c0b7804b005e3f641328073029e34840c78cf284cb190c32285d30686)))) (q (q (q (ReplayFast.packedGroup 6 0x1a2434686910f0e1ddc3a187150dfe1da41b885b705e20bf4658833d065a105421084c319710dde093802f02c232ac7c08cbd01260efc03986890d1a1a443c387770e8619d438a86ff0ed20dc42db82fd1a6d0dc60938cbd077e32ac04986430c8a0f0c2e98cb91862063a15ec3c5032101760e6816f024e0424017805d00d201bc35a83c3098616dc366841505e20bf40b08427196232ac6598ca7186a00940d88bff008501760b7901b024e017467b8cb31996024c0b083c080bb05bc0e6901b053218ec08482bd0266007402e838c8583108454142bda0360a64093802f197a32ac6538ebf077e024c0d8904306ee16dc17e8cb1067a3d04330800d03390a660938109005e0f1484685b7003a0bf40998cb1195632cc6538f81004a0cf404981b1008619d43c38689076201ca0e6c2bd1a56073414c82bd024e402c8028d330aae337a14cc2bd05320584160815319390b060b781cd057a3f6414c866d02c20b043728cf6858307347ec82bd05323f4c2638d32857b07340b7812720160b0480284b502c219b425884b5021204cc0568f6f1f0a00bc15e837119c2322420fc04d00463fc21b8cf6f005e013c03986890f0e19d4093900b021204cc056812f026a0dc46648557083d0af625a8109026602940b08f85024e402c0178477009e01cc34687770d460a6c15e85572102039215ec02f057a339214dc29b194911de0178ce1193e34d402684211a450c4e67c8cd70aae3402160c1cd02de11ec0b082c100ba1b32160c16f039a3f6423d8109026602942f481610cda17cc23b8551039a3f640b7847b02c219b40848133014a11dc7c2802f062601cc34687770d461a940e6816f1fb211ec0b085f50bd209f47e982c0862717cc2f484330be2147c0278d39193e34d47d9842110490b0623d81610cda042409980a508ee3e14017866305820c4c67c804d031a3ecc82044778c76021c0eb847688f717a42f8851f024e32f46538503024e11ec655422b868619820e6c16f039a06440b781cd04560a640b0866d203633dc66586cd078341cc64e422b839a05bc0c881cd04560584366816f0cda17d42f4901b04fa0f04108866319f21b966669073193d1b3609381090bd217cc2a886b48cdb04247b28cf48cc70bdc1db804f2036042409980a502c200bc03986890d161a343c387890eee19d433186a30d6e155433686a599223efc072466d821204cc05680a502c200bc0c680170046320c63e81b104ae3cea2aac109026602b466b8c81007e32fa1e0c109026600640b085e90c7617cc2d9808909e6022c1e085518986155425f43c1a036049c2f485f30d6a10cc14b8cf9199a327c69a81b10842095c4964297876e19b2115c1cd02de049c65a819105ee0edc0b781271956024c0848ca7036208ac25f8297099e32da14bc109098610540178345065a1bec3c38675008908ae0938ca703620a5c1088ca9031a0edc02781f50126402c017863b0d6a01cc353868909e61e1c2d486cd0e2a16d411581c506860f7c1b78ad8852f0bdc093900b0be217a431d85b30b5e146c29f834318720dbc4ad41cd82de049c084802f0c76020404383ad078e025435a81cd02c204cc05280ad03ae0f2414b8cf71a563274643804f00e61a2434687870eee19d4351803f01c6326c665429782de021c31d8109039a04cc0eb83c9015a049c1e386b501020a5c0d484f307810f26826905719ad0dc604a802f1902008c83a4297810e18ec084816f039a04cc0eb80ad014a058409383c70d6a02541d6802f20360f2402680730d121e1c33a829719f2333401f8c88852f0bdc1d6816f2036049c1e386b5012a00bc043863b0212073409981d702c2029405683c9009a01cc34687770dfe17d42f4827d20160d0c1e08cc1065a13cc82d8f73053d073609383c70d6a02541d68087005e18ec6558cb5197232cc0fa804f0cda0d0c17b807309e61a2434685ab0f0e1ddc2da87150dfe0f8c19684c9084232dc6478105195905be093900b021200bc31d81cd02de32bc7f48d2102663f4400e8297009a07f42ab8d17071a34541d683c3012a346c1a181551e690a5e63f816f839a042432386450c7605bc14b9005040e0dc425a8389071a41bc616429782de049c084863b052e15441c68cb30d2700740994551852e07347ec816f024e402c084855106e208146998fa102c233846498153098f042409980a502c2049c805802f009e0eec2ab8cbf1926095c07186a50ece1a3c039808d08e73d946334313824e1ad40848133014a05840178ce91a8211cc026903f0d4a1d9c34784c700e50a5e0e6816f024e0424017863b052e130c20a869307120e341c7801d05e20bf40998cb1197a3afc012833d077e0ccc37d87870dea0c4a349c16f02120a5c26184bf039a17a42f9855102c2155622b842e8aa3407c25a42978bd207342f8851f1fb205bc0938109005e18ec35a8297071a007417882fd026632c465e8ebf067a0efc19788450dfe1ddc346903c898f023420f4297839a3e1409386b51fb205bc8058109005e17d42f48095098e0584099837104fa029410282c1052e0134039868d0eee1bfc3518ccf08e610847c144c7812a3e140938cbd194e32d4281866c896b049c83242c3809a3f12160c5e90be2147c20e82c082df0eb404081cd024e0424017809502de0b0c35a84b5200a) (ReplayFast.packedGroup 6 0x72617b833f205d0646019901b029e06440e4829d04a60ebc04f804b19f6025c039868b0f121ab40308fcf026a322c05481228393094c67241918c8e19141d38191053a072463c825388f20444115c5f50bd2190c13a82ef04c907261c989c31576076c23c8cfa8323319c6728479032101b680d814f009600fc6218c45189200cc04b83af053a0634039868b0f121ab436181c903b630ec7e7809b187a01840548135024501ae036806b20e2407c8324229807e04220e6c5572069071e01f8c43187e12f4280406f84ae40e2035c06d010a15640358d171a4201bc2ab8c7e80df02142ac866508f2057c68d406b8bd201b404285590be2147c2fa806b199a34e47d9815b04fa08a2035c06d02be01b4042855900de407c0358ce480db407c036419187262e6a0b7cfab00b501b601f806d021331340888d0280db17a408485f10a3e05bc83285f500da09f414e8191199a327c69c8fb304ae28f20c8c16f021241942fa85e900da09f403781910bd217cc2a84191853a18ec0c88ad51472155c0e68cd483230a740c881c7039a41a466a41cd84ae3274652829b0a0640a20e3c07b010217a42f8851f0c8e191431d8a3f147a155c1b78cd51a6628cc27c83a11d9e350a0c8c03f0c76310c61f8c3718b505be08485f50bd201b413e8cdb197e324c12b85f10bd2337c28f841d152904262fa85e900da09f40848caf194e323c12b85e90be61b9c6598433058232e2084c06d0212082c2fa85e904fa17cc2ac86e70866049c0b78d17198e345468d8c99084211e453d8d031302065c5ef85a31d9905be2f985e90dce10cc14e8ad9209205bc6668d2b1a6a095c2108a3682df17cc2f48433209211e46688d2f04ae28dc20d81131a75049e2fa85e904fa00fc6218c3f189a12f40e341098bea17a413e8cdb19c232fc6498257192617a42f986e719be10cc672842108f229ea036c06d0212049c832406f853a18ec822806f1a81049e07e803f0be217a431d8c43189a314c62d829d0aae147c60e8c50821300e410580a3011200fc08480fd188104261e3803f1a4e042407e8c56821301b407e8479007e3e54626406f853a419a036c03f01fa3112035c5f10bd2337c28f841d04a5017668384791a1100fe01f8f5900d601740e6803e80d700fc02e810904260b4c13186eb007e0174084821305a609b4802816f1f1212d47ac819080bb00fc084863b00d601740b08133003a0e340438fb480bb00fc093863b00ba3bdc654405d80ba049c6558ca7036201ac659816f00de01a4036803f005e0a547a48ebf04563e7214ac16f00d201b401f81090c76085c1e282cf05a616bc16a82510b6a0a52035c03f0c763bdc035810900ba00fc093900b06e23d241898f651e7a0a642ab81db18e90a660848133014a04bc09a803f1ea601740b7806919021554011869682ff1d9c34d406b80ba00fc0938ca719563d1c0d88127196a05bc034806d007e042431d84b51952085c16782d305aa094414a806b0b6a1aec2d5874309e61c0c8368cb282df00fc0b7809502fe0ddc0e6c2bd0d9d05fe0b781090c7605fc099801d071a021c0e6417f82de017401f8127005e329c6598cab036207cc14c8f49077e140c7a3904282df025401f816f0212084c167900502fe3fb401f8127195207c47fd417f807e05bc0848213059e00ec017829f025e04cc052817f01120eb41bc8073009a013c8454379807e042410982d304a200bc34687770d46038c01f810904260b4c13181271fcd0dde7ac803e853f00fc0b7810904260b4c1318127195905be01f85f50bd205bc14f81610cda405481b82df04f10a7e049803f024e3fea0b7c03f02de07bc14f81611f690a7e01f810903de0b3c0938ca703e63f5c655416f853e00fc1bc816f06e300fc0b082171f690a7e0b7803f039a083c14f804d009e338214fc1272016017401f816f039a083c10b83131e9200bc03986890f0e19d42aa85571e6e33320e6c1611f6a00fa0b7c05d024e32ac65a8ca7075e06c40938cb5009e00fc084802f00e63d1c34684b519521ddc10b86b71f5e0b4a02ec03f024e04242fa85e904120b3c16982df1fca09e201fc127021200bc31d816f00ba32bc6798fe9026619b400e803f1a2e0e341c58d15010e0eb41e283c3071e2b5c0eb82591a42346c0268155096201ca01fc12700ba3fa465781090266029400c816f0cda402c027803f198e401466d83c90aae348410a81cd031e055468d8191878e06420c7c02f031e01ca0e6c3b71a29063e017868d0eee1a8c64d80e2807f013c093805d195e042409980ad190a04bc09a816f0cda3f44679803f0cee1e243418f6518e20e4c02c405d82de049c084802f0c76073402e900507920af40c7806900de1ad41e184c30b6e0e24366841505e20bf41c78161084e32ac6598cbd186a0cb423d86fa831f18ec0938109005e17a432186450be60a7c6998cf71966337c04981610266013400e838d07160eb41e1838f00e6174c69784330d1216ec0c7878717ea1c5425483e0853f18ec084802f0bd217cc1bb8371026619b400e80ad071a0e2c1d683c3071e10cc14f83c1096201cc026804908e512c6344847b8f0e1c5423bc343083f16ec1ef43c1805e33a420f8c8c853f049c8058cfb192a0a7c66b9047038a284a1b8c127021200bc6558c8f1f0232f404983bf00e6)) (q (ReplayFast.packedGroup 6 0x15bc2cb46e581260d5437246f385e60cba378c5870c9d1bae24d818a86030c0417f85fc8dd30e7c03246e782a21aaa372c5bb076a0f7a371c21705a109ee1f4830d07fd09ce13985ef04f5063e01d818e82df01240b746a780661a9a23bc09708ed198601a866089fb025427e42bf83fe0afa370c0351f851b561dc8f9a8d9f148477a46cd8762425a365c0491ed51b1e1aa8eee808700bc0214041805e0102022c02f0089158e31a85628abf18d42af45618c6a15822aec6350ab9156e31a855a88fb18dc23e41238096048a0cdc0330335016e024805a824b012c0924129809604a2197c035065d0dd60278374865b00d41964333806a0cca198c0350661067e019819e834700cc0d1419d80660672074c03101d1039601880e481cf00c407340e38062038a1b9c04f06e5016602480588807180420144018c021002310c5ff0c410a8631c82a0890318dc240447f8c6e11fa152c63905490a8e31c82a28c4b17fc31243ff8c020ffa361ceab11691b061568e9e8d771dfc395454f8f1e153a0c9c78f03251ade3c7870e8d6b1e3c36346b18f1e1ac2359c7770ea51ab63bb872e8d331ddc34c46ab8f0e4172258c78709611a963c387628d471e1c383469b8de61bc2348c6f30dc11a3e37986c08d1b1d343a5468b8e9a1cf2344c74d0e4d1a0e3a687128cdb1dc43ad46678ee21d42332c7710e21198e3cc87548cbf1e643a746418dd21daa319c6e90e8917d637487328b031ba438e45718dd21be22b7c7430ed115b63b387408ad71d9c39844b58f1212d22acc7890ded15563cb86408aa31e54320454f8f1a1902280c78b0c8113ee3c98640898f1e4432044bd8ebe160225ac7610b01064e3598192802f199c00b44b18cbe005a23dc0ab08eb00c47b444738c6e406220ec6511e0d069e01d81a6879318ec2b641ab807606aa0d6c03b03590f0631d856e81e700e407943bb8c7615c21bcc63b0ad50dde1b6805c835f0ec40d74371829e1ad2189c60f1e150b5e01f8c56858300fc62a42bd807e314a14fc03f18a10a6e01f8c4e853300fc6244295807e3112132c03f1885094e01f8c3e845300fc61d41cd807e31320e4c03f18b1071e272801e83531dc436541a18cb63ada0b0c4590213184431440738c960bba037c0f7049d01b63c386aa80bb3d6402bc0571a0e017402b8d0280bb01740b0805702b2046c2fa85e904ee1b540369005026600640d3821500e501b602e811b0bea17a40b0805704ee1b54321810905de05647b286470c8a01b41d3806e80af042402e803f0222314c626804f02b204bc09e81351eca058401f8c49187e319461d8c3d03ea00c40a980270342015c34187890d16094a0d0c03f03b63f4c6224109821200ec02e81610bea17a40d082771f250686084816980760a047c9410980ba05842fa85e904fa00fc0848159025e04f47b2811b0daa05842fa8169049d01be037826480db01b464b4191807e312a0b4c2e70222099401f86470c8a310c6298c3f04ae0dbc1d38a6a80e733642ab8d0e80df0dbc535406d84ae330a035c073212a1a2202ec06f00ba340c036805d8342071c03585f50bd205a40c8811101fa09dc02e81cd1a1d017610a803b0bea17a413b8265035a143c7e6805c832305a40e3819082d3068414e81c700d6401401f81a902d2312a0d4c03f1892314c321864518b6174c0e44169807e314410a803b0bd217cc0d481a70a1e099c7e68c3f097a315c2198168839b073468341c780d6071c0d08229007e314c8348c5a838f00fc14a806b0342071c114c111045108ae0ad8088845300ec2fa85e91f2603f413b41c7853a071c1039001007e0b9c62541c7807e028c323864518760e9c1c98abb097a057c1e38c2c834301ac01f9005188a044466c412781d602f2035c06b00df32b401f8111188101ae035822880db00fc0888c4c808f00dc023406b807e0a54036806b0c8619140e385d3094e406c0a7804b0bea17a4319806f03420eec14c829b04ea08ac23a812705ae3f546618c330a9e0dbc01980970b76094c32086890f1a1e1c3c787150e8e3b6c1ef84cb067e341214dc03f1f8201ac03686430c8a174c0d08299022200fc2fa85e90b7603fc13e8c3f04ae2a6a14cc29919dd073631d829d039906860d08d0e80df3f4c32182ef034219142e9806f0222072601f863b188a0a742ab8fdc838f071c01f8294838f071c035803f0536072462b429b8bea17a423c822b09f609920e3c64300d60bbc088827f01fe071a14cc03f022231220d0c03f1e85049e2dd8b3480df18ec189902315d101b684685f50bd201b40938ccd19c2056c13e806f193d049e31d806d010a020c2d785b300ee01f403585f50bd2190c322815b02be09f40d0829b024d06860af815b09e601dc03e901b007e311466b8cbf19ca324c14c803308f2095c673905b0dc606cc0d0429b8bae0a6629f804680db00fc036829598a6044468341c9822234220c8c64302220bba047c68f00e501b6035806d011e0444661408f80d601b40c883c7097e07240474253875e3ef20e4c09f02fa0182047c3c70986105425f84cf0066406c3238645074e023c019814f00960ebc1298c6d18ee025c039868d0eee07246394253875e0a740488393057e270c0ed80fd1929023e1e384c3082a406c0a7804b19ae319c671808f075e01cc3468cdf0eee) (ReplayFast.packedGroup 6 0x337e24d832699b700dc6bd833f1af9333e03f807504750dde1bb82bc991b121c6464c7186861ee2420c01b0b1a0c9a41cc35506ae3a6241bc33f1ab9209e3808fa31dd63e9c00580e4900b12fc21547f98bee17ac217451d83fe19f228cc51d0bd614623ebc49f14651ee61ab84ed1ce51e7e3cf803719ba365a3cfc343067e1e7a3d6c2d11b0d1e7e040807d006e12fc6ce81151afd1dd625087748c4f0534638432b8f5e0cac3eb86270f3e1ee403f807500761fe471085430f5a08ec66747f9806e0d0c19b84ed1af11ee631385430f721fe403f8075006e20e411d82271ae60d0c72547e399e635ea3efc7e30fbd1ffe01b8d7b068236023b8c015000e1dc23ebc79f19c21ebc040807d08ba13023cfc80908de1eba195c28d0f5e119c32a87af065618ac3078cdf19c21e7c738803b19ce389a3cfc46f100912c62c484f086570cac08587ae86571ebc237832b0f5e10d425885390a8611743eb83d70f3e20623ebc821106e0ca46ee479f90722104413848d07ce182c7828c3889630cac3d7843510061ffc22e848d1e3e2002195c5390f5e336c0118cf5007211742378095005a33dc7388df50686029c3cf80411002201433a832b0962066467487d699ef020403e84c099eb1ebc22e808100fa00ec2608e2699b71ebc040807d006e117466d47e387ae1f8a40bc8170f6133ce1a1834d1cd11dce3b9805899cf13e473f4ce1806e208e4118e9b06ae365a411c3430682368a3dec0371b3a0d0c74b47af99ba1eba3d6c5470a861eb41eb87bc8f6b0f9c1ff47af8f5e0a3c73c47af807200dc41187b919ba10ac3da8437087a1ec43d6836b06ca152418f87bd07aa1eba411ccf3051a1954316860f0bde32046748f1519ce208c6708437102d33ce01c8037051e046406c8ed499d3184c1418cd499cf00ec66e8e2699cb089c16e476985e61da2671cce3086e110c4004ce3900610e44104817902e065c3ed4ce18fbe065c41b4cdf810201f430884c09047208c3ee81970f693376040807d097d336e2608d7e99b339c42818e8099af376c6ab81b51ba9335601d8039048609e2668c4db0a35333e01b8d7b0362392a1c1c67b0e020d0c1c146618ace15a428a419d8cc20672666c2f306720cb2665c01b1d52103a664c07b00f216ca663c39d19830bf41c2412988f204a2074c14d015603a265fc3050bf917560fc81a28ba3174432485d48287050c095473b82a603a204cc099008d15961e28565060a0e1a336c66d0e751abe357813a997b18642fe4cbb85023c9265cc15d1885329e26d8ca695af2b5c2784cb78b22135c2ad4cb5862e007a659ce111c46155c7154cb1832e38a2657c60f195b19543154cab86460da2654cdef1c2e095c7234ca78a7613c2652c4591901328e2fd824e88ab11546404ca189261e2264fc5890c9d32762ce85ce99371e4c2654c9988be102a64bc615085d325624c844f1465324e2cc856f1fd51e263c484c6992317fc7db8c8f8a621882646c3e90801322e0e2836f1c8237b412b8e1299130dbc2b045098a1217f2337c66f09f515760e285018a021572643c1971c291b4e36d86d2990b0084020901d0d95320e3388400990318443164c7f859a13ea3cbc797098d1a2634483fe98fb1e143104c7b841a3d5263ccf4d01c531de1038f5498eb03bc1f6842e98e701340f88fea98e302ac6204c6f836e38a2636c15d0111319e0518c6582be0222631c34d1cd9316e10281ce98b300e42154c5787260e446d94c558bfe314e75682ad1f6d314615682251d8d313e2df82cd0f010eee1dd8587070931361c980588247053405581229897082411a4c4984120b42622ccff07bd1bee01586fa9887083c0444c418062348a61fc4e3187b185c2fe423d813a019211bc23d00f208da61dc46d1de530e61f38437080130de24c864e986b12642054c338c26150c328862a825702b40954c318bde3c62615c3c70b613076328864e97ff16242eb4bdf873a2b5e17e83268d131a242a84ad5890a132a566c54509e12aee0778619086529ee30c8276947f0c8c51ec3ed081d28e61918412946f17dc27882ff064d28ce1f6840c930318640778276916b195c327482589ba0de23eac61901de114c216479986463bea3cbc72308011e5632c864e8f271d1c3a487210efa10042ee86228f23137c00f45018cc614023c3c4870f0d1e3e7fc82da83d308940f4478d9f6e187a239c4730f171ce43c4c77d0c45196e32d864e8f0f0fa4240477f841e3ce2381c0330e063e8c7a28fa7001a06723bbc389071a0bf476b47739f621bf23b8c32f17fa010a36ac03108421b5477680e88ed713841bc4769804a0cf41978bfd00811d9e05c812a8ec73b7c779818a8ec302b40ac813d02551c4e2c2871286c30d84023475f82d613023adc301064d1d56176864e85d30ba4327475381460b8c11a475187d211f23a7c03902ce02223a6c021069a0e54020874ba03a01623a2c5cb0c9d1d0e2c383c08e833c7416c473d89ba13c2399c20b04691cc610585c5047108ae01c822a8e5f0944168471d82d61c72395c2f306591c9e2cf80888df30f1c37c471d842e3b92389c4dd07811c461ca80588e1f039435c81a2802f3bac00b470980f201dc16747078d563ccc33a870500860024196469581ca1a7c34a46ff884203a237dc3fd018d1be610b85b08def))) (q (q (ReplayFast.packedGroup 6 0x40c42eb4d678c2e09e2084c45d02111a2630086889acb14fc2e64cbf860632fa6aec6510a8617326adc5370a3217443d690169aaf021c03d8d569ab3086c2eb4d57846a3532341c0550aa21a0c1cc48cf919e355c465848f11b9355e24884971705233e249848d092a233a6a8c53f0a3135361e285d29a87185428a4d41963e3a8c58c48e9887623a269fc3e91a3534f610b85d29a7703d42154d398ef61b647514d3780f60e3269ac08505a134ce2658efd0c3d34c67878480901300b44044807805a201a67ac60719e934be1f9801e9a5b40843114d2b82da0222182c3050719346e31a84d70c0a179c68d4d27860a0bf42784d2587ea007a691c5f70bd610a2690c321194d347e21d87889a371dec3104d198a9e1dec3124d178a72136c3078514969310fc2248b488d9f0fd42fe46c78d9e1b1a38fc3e90f0e1c7c1ff4d15981630845bf8bf7065212a474b4c6398c635f2688c443086e2d62687c78f1d5934262a2832106cd341e21e8bb696bb110c222843716b934160ac818a99eb10fc3c44383812a0e0a658c52b196131d62298c748dab055436a4477876a11da14bc095052d1dc60518770884b181c212434f99ea0d3a094c15102511c4604887109a07195c2eb4d018b16175a3a6c0910e991b860fe86e09933126464c46c582ca1b1264ac1650259043e64a810e996f15d465b46e382d61b8a61cc48d18711b2e04686ca825f04c400e863b025e02141c6816300ad33ee31d807f0072006c040838d00763ed402b48258b0a209222ac65308a933de06c8cba99c708340e74cdf8a06067266dc77d0c411e2e303878b1d453166228840a96e3116c2154841840e06b23b8c2e70315067e3b8819e907317e428d43bb87760f22410c093033920562fd8278833b1dc40ce480f878e17560b584be831b06342ea45579cee3a0c2ab8e3c900b28242be8bd6884b10ec1f384248fff126420647df86861baa3decb730b222de23d6c61709b614523cfc79f0a4614c44af479f92c6149c5b846cf8f3e1b3a363c79f0d8e367a3cfc34310711e7632c85d28e5f02ec09946c5878612fa350c651051e18aa2d5c58709ca0dfc1bc45a982ce0b421cfc5a9010e16aa092c125102a10fc4094125888a10ec410402d824a00b41cf8343007200dc19f8d668c67127c20843d3890e0fa41ff41478ef6121c1f48146805b00b41cfc1150ffd0d4680986c518e50ba616f82d085231d942cc41478e420ffa016c125068600b2087c08100fa00e4402402d824a0cfc3ff8125021e0cd401b8351066e0ec46c7839f0522337c1e982e90e5e029c01b802d01c619a43508049009e000c7a58d511b360e740a342e9806e0b0403f80971aea18cc174472f866a00dc09283371b1e0a4466f810f017e020403e81550f7a336c62c43d3806e04943ff810f014e0ec43ce803b1ae201fc03e825104ae1eb2148c07d006e043c05f87ff014e04941a883b1066e363c3ef8d870f3a01fc39787ff024a0d4401b83371b1e043c05383b10f3a0a4403e8075031621041cf802d0cd205543cf439f807600dc6b8807f03e608046ba902b1b410a4601b82c107b20f4c0488097101e35446ba8291073e0ba23efc03700fa01d43ce818b108200ec6b882c1005a0acc0ff825702a61f7c33483d907a6025c4078d7505220ba2420c0490096354409f8d6a8f3b00ec01b8d71005a0b9c1708d751b0e07cc04b825702a619a4142879c8fbf0cd401d80390c9a21042c4840d0fbe17b42fd827c99b7210451984c298b3049401b82c10c9e134462c8cdb1b391ffe01b8ce3024a0cdc6bc84ed0ffd338e1a181248f7300e408c469582aa10840724125824a1a5467981250f721a5608a869519c604920a3c0750036018c1938135028d338e27688388d2b049408a86948f5f089415682dc8dd70d341ab8e908d2b0d541a68e8e852301f403a84a30dd5051e1fc80c6824b00dc0878d7b19f600dc67b8037066a01f403a801b086a04941fc844307fa111c6c58327028e1a5424d818b052220ea34ac841006e0a7c32782eb1daa13443298c591051051e19a812507f2006c01b83fd1b160c9c42084470886128c21a8037053e193c0a384a718b205f46714147806e365c26887af1075049601b807d00321a546a681251ad204fc0964125806e1a546a6807500c200dc01c8d65014e053407286a11e963d8434a8d4d010204d406381250056362c6638d9308f2365c03a86e9006e0a7c040807d028e193c26884be8d2b00dc01c8d65014e34046b4814d0d2a340a680c07d003204ca67dc0370072359420a8cfb1b2a10646808d969a07009c09b80c69a03020403e84c299bf006c24c8cde99f700dc08a8d7a99f313c42fb841099ef04546ca4745866e3642319c5c91d99043e0878633006e33dc6bd866b866e35e21acc6150a35043e1a683430c660d64734810f1bc10ba61748745199d0f8633583e08c6718cc67bc11506b1339e0e28ea498e312a4415463398e200dc1ac834302163562259c6a90c6612ca638c03718e235ea219c5ef086520de303862286b30d64126883699b710844154837906e0d0c1aa8de2906f00dc41b8d5a86b3336c1a183551cdd0d461a1833f19cd0d3e1a78e8f06b23a421a7c34f06a23a6267ac33d068e0d1474a4ce7806e1b3c6cf4ce183f23eb263ac61918e91fde3fb82251031) (ReplayFast.packedGroup 6 0x3e845bf8c21134e3f6454e852d190d39567ea84ed03562f7c2748fd30e261744664806506362f7c1658057061202644048fcd003e0fd42fe86031b42051c7d08b7f1842269c5768a9d0a5a0ad472a4fa1855a3b342ff86230f123fbc7f485791f423ffe15a8ae89ff715fc5a34ff98afe07b27f8cb730a5625927f7cecd0c4a1e243bd85790e422f641e98c0698a717fc5e18ae914862b7c31a8bbf18a53fb649c8945056a254a7e9c58903aa3ca67e988248dbb2eec79489a70dba1df47c54f718442078a6d0cf711b413fa63bd87850e421a6c16c82211fcf25fc1e9898e9fb3309c0e28aec9fab3f6404e8065046a0e7419282050e263f527f2c34106ae35ea7efc6190d9d3f6627685d11fb20f146634fdd8b1213747e94fd989da16242e884e91fa6332403283251fab33dc7ea4fd78d8e27c27eacd3f1dfb3bf45174d3f939e28bc5148a0d142e288c4de823f0bfe34fa7e9c3c11fa316840e74fcd848a007a68dc9cf143a28bc4f28bc30c720a9c5df84338bfe3bd43c440cd819a03b41fa84330179182e2ff8d1a8adb28bc50689f11426288c30f83e70ada182a7e5ca1d142e12a45094fc7943a27c41e78a009f87091c00f4e559caa36240d88e309f8308547aa4fbf879e2dfa7d9c48f1f653ef62bb8afe97472e8c1b78bfa9f6b0a9c3c64bbf891a2efa7d9c399079e15dc5bc4faf856a0a9c6874c71907a31c44194fab9b0239440d88e289f3b1284754801f01aa1032794cfab12a522d624e88b497773ecc7d78bba9a2b3e7456f4b5d9a2a3062593cb7f061a2f72588cafb160a0c345894abb8c323ca2547cabb08e129de5478a7695eb2bd457c8b1108862c9a57acb5d088e111457a4fb396fe2f742218c189f5f111c2228b6a9f5b2a1c7528ad8828f2cdc5968afb16262c7c0a38f269f5724e47528944815f02bc05885fc82f305e40234fa982ba0b3a709ce131c2e06d46b94fa58f3e25845b7852b16f53e8652f89390a5a2a527cfc28904e93e7655b83cf158102d605a842e9f3715ec3c64f998c0e18145f74f97841608ea709c1b3036e35ba650c5ff0876328232dc49d0cb537766ee8e129f2b3b8c3bb837b1dcd2ede5db844708762d625dbcb4f08822eda7c9caf108822c1a7c8c60915353e3e08383649f173bd430f4f898c6a2f627c3cc07090e2f627c2c07b098533d62ff8cf49f0712245ce4f818c2a17f4271801e9eff10ec5f54f7d86321042501c43f088a280a239c43f08e53dce2c583aa86a30fcc61f41f183e20d422b6c7290ef112be047856d095d36866d08bd0883b11bc20e4f1d9e3a305a7b8c48d090a2f1a60ec4a318393dbe308845908393db622c862e9ed712345024c1d8b1630727b4c6370c6a300a749c2271449141626b860d0b22065c2824cbf878612ea336c3c5197e0e322adc66d0ab537461868e9307263742239c60708e53d961108e9c925314c44944f5d878e12ea7a9c22713a13d46376900c9e9f0fcc1834f4d87860e227a4c2230b7d3d0e1a681bc9e830f5c6144f3f879e2de279dc3cf16c919be112866e9e732bec15689f095ef0f541e78af69e6f32d42784f35851218ba798c2250b7d3c7e2498b9e9e3b16446084f0f89b6350a566c5891599347e10a81a6972b181c68f4b83972a2e0a785cf0b0afe15dc5044f0b970a15e44f94f0782923c1604d80649dfb27c42948a2297072e0c5dfc48f090a2e025c1cb8309122efa77dc5dd0d1130f626d8c3c9d9b18d47664be997d215dc2bc89f897d32e742bf8a18979f2e8c1868b6a900b20142ba857914152eee5e8844916a92ed611181e4951f2a3c2218a5c96bb2d745844b6984420b625aec44915e12d5e538844714ad2d265ab8b5d16922eea38fc4870e3d2d5e5da8b5716d12ed65da8bcf08822d325abc43b088e2d5a5b4cb6908722fa25ddcbbb087a2d4a77ac6090c0a2a52779c5ff0f113bc603d84ba9ddf021c03d8238980b18dc31a8c04963b18dc31a8b1c94cb123c2428a6498470c9417e838697872f0c2bb857914012f0e514857f175d2eb65e185790aea28b24fdc9fb0aee15e42ba89fc944f308c2bc8575145527fe51385770af227fa513ca270afe2eb2772c5790aea26ea76ec4a101b611942094edb8b123072768c5750af2286a690c58d1a413b3e542848914cd3b3631b8c069d9711bc76e4ec98c6e368a760cfc906cd308e611857d144d2f0e612857d14512eae2468485178527ee4fd8bab0afe289275fc491091e234275bc2fd071527ee2bd857d13f53aae3048a989d3f123c2428b968273124409c4e9b87d611f274bc4a9150539fe73f8485091e2e6a73fcba309122fea738c8ad090a22ba3c6c5ff0f192e8639b862291fb162426d853709e123565d088d5091e23f25d0c49709222e82734c3c50ba139067208aff092e22ba720c48f0922229a432c49710c938f671e8ba3092e23fa71ec48f0922235a6aec5891ab9384e5e38489171128165028485140d37d66fa8485091623726facbbf0922236a6f0c4951bc134e669c861e9bdb355c1c44de3890e12345fc4de1890e12344784ddd890e124c5cd4ddb8c0a1e226d1c3e90d112e562438493091a2e526d0c487091a2fea6cdc6510a9218c26cbc09b00c1364e1e285cc9b23126c26a4d878a9235e623786309aeb08d42e84d71891a225232fc65f0ef135ae81285d69ad3)) (q (ReplayFast.packedGroup 6 0x52600d85c701a6051c0bc817b1ba6052447e8e59197a367c1a789f08293006c3c4814902b23be409943a99992174213dc58904f639a4783427b95ae137c1c5414781a605ec3c4801b0b12148429b862504f613b41d48bc3028e090c38f456d8ada3e820a3c17b0036374c06c858909da0ea42738149028e0564397456d8d2615b213dc17b0a42189429b80d30f12006c2c484ed09ce09ec12183ab0e3f15b468d86931f4109ee6e983ab17860e2c18180d9028f2e0c290824f022215b416085fd1a2a180c31c8fb481a7171c06985370b3a1742069c4dd0f12006c2c48809028e13c45df830905fa2da41b68fcd01a6374c0a4811b02f21b1c5aa871f16c9051e0bd87890b1217fc00d85210c4a1dec3c287210d3613b41d58da1028e2f3c13d8639054e34ac68c8ffb13e1374e08a8fe2997b396c6e981db03aa3912349c7850d3640344cb83cf12e1171e3c4817b0036162465e8d751a7e39fc02b864f0b961a4c2e38d5a8d2738d477e83a70d263c140508c87022a1b1c7d08fc69dfb03640a44e7f8b1239fc77e8f07871a137c18d84f09e0b01d403f82349dfb0e1c26f8ad69cff16242e5864f0b6e0e2418d83aa9cb33bf47d08e558a6614a44ce4d3f810e34fa65ec17b0b1213747848c9d840a082c1e44b2795ae20923c4c4a1093a2eec3c4849d094605b23c4c64b0b12327484c85890c96128c64e8b270bae148424184a10f113276593817b09461284241864b0b123c246b585210a6e1e2667b8788964f128c24e84a10c9605ec2c484dd197a32745df8ad70a4218943bd87850e421a6c0a38bcf1a5627c48068964880b051c5938404993b162429b8c9c9c6b020c7ab4ddb855a367615389ce9aeb1c246254d4199921cca202ca2f17662f742028c0a9a7f01ec11a4d2f9e8e3cf40ed82948e2300a43884cbd98b6162426e8bbf0792171456b4c239b3a38d40d88e5896d30bf400f47898bfe1e225abc0a701c9006e0bd801a964f2c9c5d9478997863b3477a861f0ef61c8413d8d3f05521e2213dcacb15b22adc13d8ac083a716dc02b401b83a6006c25080df08220fbc1f88809003d2c465ab844918452ace58886bd9fbe34ba336c2ad16d10c166be8e4d0362389200dc17d003508661f180c51e961c5a066c0771f09026606c811880bf03bc55d876f14f5006e066809900be128c00d81d30b1220247e6821909e217ac2f883a1060a19b40438d748433006c404801f013203340e988fd0b1214844048fcd1d9a36845dd8ab309460e841b68ee70d7a314c2ff86250ef61e1434d821919ee34fa629cfd9145d189e210862696bb2bb415a8a9c813303340e988fd00a2019404e8cc90ba2148404c4af5886a10ac5a44099977602640a346dd8bfe3462066c01b03a623f42c4863b09ba13c42908bbf06da314c1be8ec50b860eec0df81cf00fe020c7e6801f097e1b7457a8da1163e2c4c59b8b2907d218943bd86d90902350408d80cc8dbb148435ec0d3049e2eec6d086bd023603fc08a8cf7019a02f436e8b5d07ca18943bd87850db61b6434d8fad08fa40347e546bd80a232f435e877b0c4a28bc60589a717ba2dfc38f82211e8532f636c8cbd15961e1c56c4cbd8db21b6c35a82a7054a17942408a171ee2263a629c06500f60e125dfc4dd0b123ca2588c243197915b65828b29079e2bea04cccf71a3602640b6cc191f7e2eca04cc2ad1dea314c31c8bc30c4a1e343bd8bbf0d6a287460a81c503d5006e5dd85890132074c26f84f111fa2c4478284a30ada075400d83a106f605b22b6c5cb0c9e064408a82c082db3b346d08ab30ada05b2559c9e516622c4c59b8ab3165a0aa42bc86011bb515b667b82ca82db368476685211dd205b42388b5d0bfe18943bd87850d3608645118fcb0c0a15b210cc2ad201a153c2bc89a082db017c0b6808919ee3fd40d58ec50b860862588c58903a63c14251837f0741051e58881469a570f3c645ca01201a25c25e7cbfb17a22f3c1e9433b867636525aec4b916b9308e5288a57088a2972274c57f12e11016156857f1d91074e2c484e90a6e39540e98fb308091ade2f782431fa5101640484e9080a0c9c26d805f0a6e007c7e686b70bda146c61190090ba1308e2d285a31a551ade069824f027e03fc05e440586363c120e9c6b709d2136c29b8589086a3f542508325063a1024202806500ea01e403d809d0e1217442eb859d0c86074c6118f07003e3f3405985fd187a180c2898e7f153a2bb46138bb31916302a73fc5ff0c461dec7668bc31cfe153c7ebc2a9055a2aca7d9c325063a019403a8f9c990f007c7e68c868d6f1adc27480990a6e3f5a35bc4e909b614dc2c4830900a210d47ea8325063a10140328075013a17442eb859d0c863f342fe8603145e188c3bd86b7143a28a45008a1706de3eca7eec6171f8617f27eac4e909b614dc23886151faa027411a85a5040e145a7eac4e908e2185426d853719ee17442d28fd3834e146a274c58909da13a472ac6570bae35ac8004c8781a6093a274cfd509da13a472a8bdf1fa61c4c64380990d8e2eec7d0cb551e722de45b9896516d62dfc24686350af21814295878c9cab0c9418e806500f602742e88cc9070a3f72643c4351faa13b4274830917be11c47e98cf70e260b2c0d580571caa027411a806500fe0c6c7e6801f07ea17f43018da1028e) (q (ReplayFast.packedGroup 6 0x7a331c3c70b5d19060808db88b2f0b7c6d7459581e636922b7c2e71b5d08b604a804283e30d0c19f822d1a89005617d8da9012e1a9438a87651f4615bc1df803506860f8c00a84f318f63d546d5821318e636c40a98da50356099c6d7401586860efc366906d066200546db84ab03e236ea1ccc20504690cbe1318dae85f7060429a422d9b72045c6d74181812e08040d8834319bd053e33e8da48297052c6d8814f02a6369c6d280b303021b120a5c14b18c2396c16741f1876207c43b286a51f461c541978eb305e60e3c7a18db283e30f0c01d814b03ee16ec04b83b10b2a15340f8832f1f461c641f184c50d8a369c0a7814d1b623694109826d011206142d441f185e23b9a035c0ff1b5d005600781f70b76025c1d880351e6601ac2c0864107c600542cb41d998f636aa00ac48f05ee0bcc17d8015001e025c1d8803518ba317c2bb83990e1a199433184fb0ac2076411682a703e10a4614881b70a6b3514286c1111b5d0a462dd81f709ea0ec414885bb09ea0d0435985348a1314342844d8f866e0d0c6c75023888a26c280fcb2d15ca0ad454a4fab93ca3db64de82b5139d37665898b29088a2cda6eaca2f143a11145064a7b9f8629ea6e4c4a3074132160468c849b8702541aa83e319fe01026afd00307bd354e62083a51a93004c1964d479aa6357c6a481b31a8d357e0da81b71b85354e6e48f6d1aa535567098faa99af335c6aa8d5f036237626aacdd50366355280eca7915960ad4589501b95a22a0c15a8b18993b160c64e85a10b9d3cb63098f2c90e70ab415788728e8b0d041a18744a03320242c186510b9a167c6b58c670bad40561cd8f42a02717fc763500b8c9a175a650c607194140261f3843b08013c367568f0d1d4930de32b8c3698b30c8c62c50058932117c51c47d788a6156e06e87d688fb0dbc2bb855b08f935962c58d649bab06d40db8dd49ff717bc2fc851498a315f462846eb8a420d1c37548398bde20e27fac58d09e103b606880ed08a6046244ec6350aee125c2a7489b9fea2274246889a9feb124424a8ac69f072c2424888a89ce323d42488bfa963739c4248848b16353a7e74f8f8317f13fbe31a85751de53fa615884910a9d3f660c4847081cf029c0734bfd97fa399a3b9c0911cce0e4c3b94fd582a62d5a7e9c0951a551e3e304878e824b04944144fcb987e17327e3c5a50b9d39660158e589f7f13841e44f299e5221042e743879a4e0e1a619c28318653ed631c82a71d8d1a4e15486929f670ab416c4fad893e0c942054c3f878e30fa6e9c1971ba5074e0e982fd00ad1f561f687d49f431824647417989c205e27cec4a1082131661f68c588ed716743b54e07809a012c7034cdf877e337a7cdc08d00853e4e30681971ae93e1624f84129ee3180424a854e9edb06c46e34f57836e01127a3c2170b5d02ae05580e49e870f0c6604f3d85ee0edc1974e4580420102381c6090c0e294a151c23f054515c62b886868d4f08340d3459b8e060cbc00780150d4d097e105859b0861096e2c28e44802f097c12d8031002d3ca610a81ac95ab12a456a46718ce220da783cee31f862aea782c6111ed93bf67e6801f019e093a6bcc28f0ca235e2771c4e30a35017e121805e84b7096c12f815301c93b261e18384885b17ec2f7842c9a9b35342cf83789a3309fc79246df8bfe125c1578d1880bf0a0402f447f8dbe11fa410c1f3104125b62bd896c9d67025c20f4ccd877a333273fc3b108363332733c3b705ee0cb2059c0b31929396e172864e8dff055437f4e5985e60ce41fe83109c8b13741e44df59c4a095c7304ded8c3220aa6f0ce670a0639723d2c491091e1e926e9c23f04b5367e1918acc974312342228ba09907320c30f4d75847e0ad412d4d698b12355e1918ca690771054092881b086e20ea3bbc3890b161dda09cc2af02710e0e1d8838282f3160c0bc4d2f9bc237d2413c6131d6519a60188668874b00c441343a3874a19341d14d2b869a00940204d1b8912131a68ac0f3048a093a67ac4610ffd1e3e3c78620997b148c7cd4c3f8416319a5e7c49109950d3e6b485cc86770d3c6c7833b1b3d2d7615a82d8962317b42f780bc95e7137c18e84f0957f121c7644a778c3210ba45ac5130bf905ae0b582ce900f185c28d4803962229da400c5770f13123c67a472f89f2257a38fcb5d166d1b3e27683068adb090c61f401b803610d43c485890d9e037c519840d0be622d42b68807005a200c21f88008d9f05f45dd801a8d2707140f240d39f2610ec2238af280371624069865702f6006c3498ed71dc60c6c6ab85b71d891a4e349858901a6195c0bd801b116a37b402b87091aea011c35bc2991a5e08a2349c0d30b1218ec45a40d3901215b406945c78c6e18e456c456d8f12037c2028c87022a3e72202c31d07de104213dc57f0af22afa0bcc59d0791051e2bf85791601034e0bd80d3100e2cdc5ee8c19134e18042468405028e05ec59b8a2f134e2dfc60c878900363084296827b02f110165178221055a30146138aed0af23b1c15a8cf7153909ee2c483ab04420c6c7e68dd309da396c05086c682f32f74246840482931854367414789ba162429b859d0792338c28c40d38f12006c2c485c701a6051c13d80d9074e051c2e380d302f605242fc82430ba205e42d286b682f3396468d856d0c49) (ReplayFast.packedGroup 6 0x36ec02782f703e200442cd8feb0d563e9c27c8f450cea3e8c6de832d0d8a105c1288db9000e0d846a2401182aa369428686411a8a00447334071908236bc128826704c636940ec8db0806336940a9814e803336e41a28f75035636c41338da50836054c6a9400d9b6a0ec40cd82bf1b6a14340f88d45001a0046382867f008900366da808f1b5207c400c80111b7e00346dd8c3f1b5a066c2868d45104213e46de84f300d63694038803101d2063c15f81290e0e054c6d886f90b8205641e38089003a399c1968db705e60e146d9839b0295066e0088dbf011e36a40068dbb0032143461f8d45036236b2008c18f001a36ec00c819b1b5a03a40358da5011e36a415f80711b6a140c0088db118ce0b8c69f419b9b6a023c386418f81d2023c6d48db500d6369403882bf031e36fc28180111b6208243b28dac831f03a40478da900d6369403880a5042e08446d88dab02a6095c16140e99b6a01ac6d28c5d1b5d023e047800d1b7608346d5804d00e2081c6d6809700d636941098db102a6021c0528159045e3102047c08f1b6a01ac6d280a50a1a35141a18f5509e60cc43808eeb034e094439d8c5e811f14d40358da5082a0afc03880a5011e063c0a980e91b6104161e18ee0811f36d41a1800d1b7600740ac804f000636dc02083c3070a19fc25d838f0b0213141ee400d801a36a40cd8213020a00346d4819b042601ac6d281551b6a10840478da7017602e403880a518c21bfc3548705057e3f14026804f001e36ac6db833309e63fdc0d6856904de17f20cdcdb11b6a02940358da503361bfc35487051f1a00346d48155084200c403882bf1f8a1a94387419b801a36a4128806b1b4a05540d581a3034d00360358da5001a095c1028db0801b36d40cd8dbf0a0601ac6d28155084201c405282bf001a3f12102c29d1b5a36d40cd8dbf0a0608140ac825105d236ba102cdb500d636940528205041236ac6d882570b4e1bfa0cdc06b1b4a05546da842100e2029415f819a853b01ac6d281551b6a108403880a5012e14446df819b988204a6026804f1b5636dc08dc5671d7903361de8626811f046c0668dbf011e36a40358da5029a012c6da8071014a0afc1d88daf0c4e19a46dd825104ae1b8c6d8411b80d636940478da90252095c6d882511b5a046c0ac82d2825336b404b867d0251046e04b80cd1b7e023c6d4806b1b4a36d410b8db104ae0ec409440cd811e36a46da819b019a023c6d4806b1b4a08246d88257057e046a066c2bf1b6a023c6d480cd03370bec6d640cd80d636940478da9023636bc12b8db1019a07f208dc19b1b6903366da83bf00d636940a6804b00e2029412882bf0cd1023e04780cd012e31dc6d640cd8236023c0668597025103366da806b003205641d683bf077a36fc6dd8215035a022412380bd07ea0332047c6b3011d03a619781a6811f0afc2798db1011e36f4285850f01d236d46df819b877e04a60358da50096053405280710cd103a66da8dbf077e01ac6d2814d009600c403880a5003a05641288c2f1b5a025c0d386a7204e3ccc0438dab1ec21c1414e83bb071a36dc17b8129066608bc6dd408f9b6a0ec4035811b0a42066c10a82bf1b4a05340258db5006201c40528159011e3bac08286ff01d236ec20a83c70985066e5888ffb0a2a17dc05e4043985a36a2003c043000e066a2d3c6b90319165e12881aa8a230bec6da4203836a01120fdc5031b6901c60f78597034e080c6df8db503f6165c03880a502b23184128824718e613cc28785110b4e1d4c6de8fdf016e36942618dbb0dfe1aa438283410e5d31ce2cb81ef1ea9080e2cb81ef034e080c6d8832f0b2d22d636a8da483f7165c0f781d71b5607ec3598db08ea7144445a45979b5207cc6d681ff1b6207bc3a941d982a600c415f859718e619d433c8f5f0d3e038c0098db507621b3435284f303b131ce15f8ae180820d0c6da459782a6002400280e30d5231dc38284f30d9a36d207fcdb102a603fc6d241fd82b20ba20e5c343077e072c0ab81551b623694104859703fa13cc57041fd84120d0c1df81fd15c3028c15f823b020216d46dc841709922b8419841fd8a0636a4136884083970efc0fe804d1926072c2818c72839701340fe83bf006a0afc79987050d5619d41a181ca992700d415f8f330e0a1aac33a834309e6072e0e586cc98e731dc6d443a5874a0cb20acc1591b691cae2c083dc857f025429a415982b2056c6d2419f866e1caa0acc3b1033e36a4286815902be05746a28da71b7636c404a8421057d317e1978db08e5f1084198470f801e36ac19984f318f5067e04181699976069a082c251034d00f6128803d006a0ec404a81690cea19e47af8f6318be04146d2819f1b52098c63d8db10e1e36aa0cfc347036a13e40cf4105807a05a433a8f5f18be0d1c2908267020a36a41b581b50e5d05a61a180951eae01146d681b502d236a262fc3b11a8a13cc1a1833101fe369462ec41b022a36e2387c1530d490fde01d826b0bfa0c0405b8ea907ed0bd61d782f506e9068e279820d1b5601341038dad042a36fc01881ef012e0ed42dd8c928023054c0188257001a3e9c7e28fbb0022068a006c00b001a1c3a3b2c2130e1b0bec6d446e385be1b8a362c41508421652359cf751b5d190620b86408d4b01340fd8fa68cfb0ec46da46658602)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x84e01781b103e63dea106c56d003d0806100849f041a119c5d9420d84020834233846516fd08361008499079e119c60c42018402127c5d78499182a119479f42018402126424f8ba3041a19342038b9b086a11942298b471726181c109861f0f061a3456a420d8932127c5d1836f08ca3cea100c499093e0804106822d0aee3b342418435045e2dac2288beb0c0e3bcc24c82b1143908be100820d086a11945b284530f162d7a116c465168d0836766849f041a2f0c2038435093e2e6c2ff84830c9a084c11685510f1a1a2c2ee8481023a2b02116c49f05622802109c5210a5213c426d8ba8841b3b342038435079e12641e88c170aee23f46088529143a181424182b10f1908064838499041a242c24f88d711ea0dbc47f84830c9a084c46484511aae23bc48183eb0952135c100847c8427126424f88d7079e23fa106c49f11ae126447f8463079e2322103c2ad03da089411089a4840b116c2174203839e075410885aa840310fc30383eb1d4612a439c877d0d76187c27a842283ff11143c641fd869a39220fdc63905563bca0fcc5830ed619840bc41f58a62323c113901083e311bc309862e83b3168439341cb8c960eaa0d1c243050226020cec2431565066e3048a870c0e2f8c4198603031f03bc22b818d82ca0fcc217418189c614520b2c01f02b3033c65d414f84860a0455d414b84c23dd40e98fdf0cc9050612184db156504a624a88c0820b0f0c63240ff89522fd2074c165197d038e7e083c880e3363c1a68d9480d7114c5194043856215fc341403d863e3e12018c323081e17dc56640258b1e096a00cc3b302ae1aaa008c21718d9003604e80651ffa128c80087950471001e10390171a3208d2002c39f0b620f141e04003800e028c6d6800303ea36c40f98004800719f400140058d6636a2001c003000a0b846d740058006001c03c8159059d000e0358da5000e022c2868d45005e36c40a980031b52095c00240038006001c03c81a6800736c400c8da90022000c6d9800d009e36dc003807516d1002e267810480070044005800304a201ac6d28153000e022c2868d45069a31e4020401180d636940a98007011601e42868d45005e3e9c7d180251b663d546da84f3002100960038075001a31846d7826104d2199200cc25100d636946d88153000e022c2868d45005e001628e81b51b7a006435586690cea00145704019800e01ac6d2808b0a1a351400580e309da3bac6d9867b1a55005621f8445160d001e6da8025002a36a40f9850d1a8a06c404b81590302001c1a183b11b7e067427984f91b7a00646d58211011200e46d2803d0f3600c201ec153008636c200cc0151b5214346a28025036207cc1d880970686067427c8dbd09e606046df8007003236c410b803d00861d3c6d24043801a0564630814d02aa369c6dd86f90b8617043278141025900f600a8da9009a0ec42868d45068600940f981b1012e00c60178f78803300546d4804d076214346a28343004a07cc0d88097005e3de40a98128802b00942868d45006207bc10a8dbf076a16ec6da8015003213cc2cc40198a1a35140128097006207bc10a8dbf041a36ac6da83b5009a36bc08a8018806300ec0ac803101123d546de8db509e614346a28357004a025c1488dbf078a36dc83687050cfe3d5a018c0250a1a35146da83b11eaa13cc2878dbf03ee16ec00a8598804b36b40748db5006200946de850d1a8a056415f8343076200f46db906d1f461c640218dab156a30b46d48071029e16d41ef84ed18ad01c601c8da50a1a351407f829703fe01c207fc15300e1010e6da8031008603fc6d4814b025301ac6d240ff81d205646164043807a36dc6da80e902b2010c018850d1a8a07e414b8daf189603fa01ecdb5076214346a28343057e03a401880251b7a00bc0068159185a36a4094856f029e36ac11d803d1b5e08246df8db101fe1a947d18fbb06621b8420a825104ae16520a7c159199e2ad20a5c3b10a1a351415f802f1b5e0b7c6d880ff04ae1a947dd818c825303a40ac8c2d1b5236d401880251b7a17146d781291e060b7c01c8db11b4a095c6ad827f0fc104a60128dbd0b8a36fc2e485cb18c2193c2868d45073236ac0e58dbb07620afc01890150ed236ca074c56f1a7d023e29b8c7680e30b8c6d8403d8b8a3e5a018c0311b5200946de873103f636fa018c4f3007900962868d45004a13cc0188128807b14340388d448063009427c8db4804b14346a28025007636a40da87bb004a00c430b803b0a4220e401c82791b6a143401e8d44806336bc012803100fe07f2018c50d1a8a00ec6d481b500720afc6d881ff006100962868d45001a05646308025036a36a46d78c2d202e09a41d68261057e19946d987691b690096047852101d21464074808f0a4236d47fd850d1a8a0d1c0068c61202e185c3328db300220094382867f045903a62868d4501d204a60388da881d3023c6df850d1a8a080415f8db5077e0d1c0ce408f8a1a35140ac820b01120afc1ab83c51b6a36dc83687050cfe03a463b808f1b5103a62868d45078a36dc6da906d0e0a19fc1e38dbb06ae0afc0478da90a2601042868d45001a318400280251b66405c332825104d622d2047c50d04063512008c3b1066e1bca003cdb51b5207cc01a82bf075a01ec006815905f636fc1e283c71b6e) (ReplayFast.packedGroup 6 0x20a403f8075007600e43df823b032e37a470c841b1c3519c611387be8cc3036c42943079daa11ac01b854506d50a5e21d86710317125418340db851e00aa054c03908b629da04cc2a70cc100ae01587fb013202a406d818b1daa20f440982970f0a1a6c67b87db14f61fb20c5c0a9101201f403a845b0f7203640c540db901201f403a84650f72036c0c540a980562074404846b0151026601588090132206c23fc465015303743dc402b8132214c015883d0ff60fe4404803b007211ac3dc80bf01b21fbc23f843b106e02a46f98e250ef6095c3908a2b0f4111fe404846b0f72036401c87a308fe2dc4415447f8ff6129c23f47a381b21fec15782a70f452a0e290836a8fdf00e4404802b107a11ac3dc80bf0ff600ec1398cd5056637b4054c43b106e1dec3c287210d363c84804402b8056131467b8ed4805711143fd8809005602a410087dd0c461e1434d87ef14f70a9c09fc2b505b502a6222848d0072116c5b887b9094e02fc64d402b87ce123422288370ef61c8420087b500561054262807d00ea00e45418a7b1fa619dc7a5818b026a1d3406280a70152370409f8de6950708045d04a7b807200dc6b184211af528fe6fa8df29467037c6518f9c94571254804409999d2202403f80990a9201d411d87fb00fa00ec01c82d1109e1fa43e1822719510266404807d00ea00e401b846f01321d8a507c6570ba5101e01d803718450c1e21d87b485a71fcc6fe42018c0e18243ee40739e2a091406e8073080a007a039c0730fbe3c542fc864d080e13c2039cf150bf603742768411051603743ef80731e4a3c5477f85f90c9a05cc1698217040101ce3ef80dd1e2a17ec12285f9051601cc1838c5b16d2104432681850e6208061e48200860f3c542fd82450bf213b4183801e80e701cc27684108f3717e42f7879b0a351f7e06e828b0fbe1ee601b87b88fbf037478a85fb081e091418e801e8e8b1f7c3a28d9894071634192849f19f1268e1908ff492a3119401849219406283c21d8a06920f0e4c36548b5969239ea44cce95066e3a623ddc0ef07ed0e9635981070f75003e6a9800f074920e6026804b1c1105a60b4883906c521be4d28a2d10cb088459a4839821a1eea1dfc3bf06611f8621d8bec831b18640c647bb8f761f82419c221044e28aa306c6070c1920861d7839307ba400c02d445f88be1264209481597ea2c64113898a8f7704443dd40cd809603323ddc53b0f751fce3f9842108323a123f9ce8708363a2a3f0ccbb03551eee1278cbb0f37347c7fd47958c2e1e523cbc0d1081d1e56121904a8f17105c6f8474f8e9e05923b5c20507e634923b4ce7d0b7639323b2c44512f91d3e181856c8e8310ec222898282d30d7c0b4421593462484112895082d3041c0b482148e7b009c09b8c4c842b041c65d8107035604447fd824e82d308540b443e3876a16ec1f1473b891e219239cc63915d91cde2a38f048cc7198c4698491173d1cd62ff8fda8dcf012c373472f82c61d9a393c073030a0042387c4a916bd1c3624b849311791c1e79282ca8dff3bb405540b18bfa093c05886648de7195c24d85d7074e027437946f9882e10646fd46f380c20e9a371c5c504b51b861e28cc0807b119401e46d389923b0a362c2b50e823e4a35ec6610da63e4a35dc2b51e56198235cc3210b291ace04f80468d53181429586208d4b2f5c2bb8b868d270f141c2447f8fe61fa440e87a710660ad423f4683859e082469e467d966a29347d0895288ff125408e83e908fe0a8a257cfc30cf90ee60258479077212ba33ec6191ece29ea334c3ed1869198e247849711f5198615a82a28c833e0c24a848d115d18be55c84451579189e5c28575170d091e2fc82471e6d0a862f7842e82630a8c15080ab0d72338205cc0b9026118363048a828bcf181c5f140d181a2007a2e5c57d1e6108062508200840b185410245c98af21a4a2e1c5831a99108e0d88c6e85eb0e4417a42898caa108a0f8c28903e1067e1d8819e830318540c045c1893e3df22d5c08d1c89169e0108f9a8b3718547714599882e33322cbc451147d16562c2873c8ae3090c35e456f8656214a2b4c605197915463008b948a8313147b545358136018a055c14d015514762f688148a27168c6ad407180e20cfc6c7407180e20d241aa8d8a80e301c474745118cae3642035c0dd00d5143e3068dd28a1b196411985890a8a175a285c737106d14163078d171a3e3342271c607174112ee26d8cd10a2a0854331447d8c021e5a18ac3150815118e62786208847183c39a43ad856215f4263439b864a23f21bcc30911f90d8629681971c650d3e2a08eca868f15f45da4333a0320d3a197ce3f1b9e076c7294311984230a42c88c2683db0ac402a84971d7207b217dc4dd00360bce1908acc85d30f041bc82110b610b0e7e585d6857f149c282427784ee1dbc13c429d853a0b0c15f8a0d12460a3c17482f30a8227c2179ca230b6a10d46408655046e017c4de81970356385a174c43714250b0e50682c3057d0b8631c823f0bcd0b0e21b8a1305860b7e113892285873c4c4f242bf898a375214ec443141900a601483110ae2016214bc43f106d0a465bf826f96d610fc5af426b87ce181c641426984d221c4153886e84d30ab4154889884cf0ac415789da84c70e4c6c6422f871a0e8a116c2b515f5)) (q (ReplayFast.packedGroup 6 0x3b4290800711fa16241938a370b36069464b8a8f02d6068a076c8fd063611fc26d85210c2e20740038089033a162432186470b6e1a0c5ff9051074d022607786171302052c13e400791fa136c30b84f30b1209442908007011203b4579851b074a205c00f81f909723adc80781d3057a029416b826d053e1b5412940ed811223f430b85890a4228dc77c8471169233441d282c10419022647e84db0c2e1484192831b08e22d2428d83a5003e0b040578d18800f022430b85890a420a1436b83a5000e2bcc076801e800f0a1430b88fd0a421b5c1d28659064e2ffc119800703223b62044c5210c2e136c40e88fd063611fc14280ef130212bc163808890a718d4650484f874a0da2426c9dd05522aaa421cf770b991fee222897884d309a43fd883d85560ac44df483b94460aa4572483181ea09ca044c185011120ae246849312d520a603b8ef0903b168c28a481b8bfa191c206481986ee1ada40bc2e50ce105a60b48366902725cc21f8976901b0ab44e2480992b210ec4ab47fb855e09a23fbc487091a2b4a3f9c6570b1617323f7c6570146402c26a45198b4614623f6c6350aa11fa6078802a8fcf15fc0f647dd81d604623d0c2c701111c761578f708e1b0fcc38e4205840a1f7445e46698f461e84460425d84ba1c3459c444f889e19a23eec20509222d323edc65d1d891f2e35385188f872adc15588c8825304a43e188bc8ed71dac45e47c3892a122c5a5422d8f7229143dc822d153d1ee655b82b514bd1ec62448b3e8f4f124439a479785021e5a357c6af09011e96172840c8f47122c24b8b3c8f43122445d479781ba3c923c9c793092e124459f47939186123c45d479180f23b4a1c8c79107260e446e547919cd60e546e64037806e0e441ca8d4e8ee317dc28f476b918e10ec45f418d8c0e1cd2015c02b03191d3e015874e8e9300ac3cb474780561daa393c02b0e4d01ce0158072816300ac05840d180560342257c02b095d091e015824682cb00ac0b242c380560b0a0c7c02b031d05060158140820b00ac082414b8056052a38ec02b1f011b5e0158f06841b00ac10641d980560762332c02b0cc9004601580108ce300ac7ee466180561e422b8c02b1df915be0158c3e8a3b00ac5b4450b805615c2265c02b190d0676015819c894f00ac7e6447f80563f0a22fc02b1969101e0158cb8880300ac55a432b8056319a18cc02b18850c1e015909285db00ac38e42e780563c0a044c02b01110b960158ea8854321cc45282b113a1098e2bb8ca084bb125424988ba840b125424688c2840307141a341f58d1217747794129890e04a20e3c1c50d8104c6153823f056a18246ba855102620972090c6090e69047e08f81211eb506fe31b8b64803f00ac00f41b78a563d920d0c02b038d00960df802482ff160c2e941258b163b5a054c3190dad020632b85cc806f098c6a5402b806e05fc195802b1e2631c203ec58d034100de01b87c280eb19645ff403b9cde38942818e7c807317ec1504037901200dc22d817f105631c401b8853086a01d4241817f0a1620f201bc17f00560a2c23f8037024a00e466e8b70806f05fc040807d006e02a42608c7105cd00de015828b0f7202fc23f817f107a00dc40d803b105230e4390874715aa20c201dc02b051611fc01b881b0fce1ee405f803900ea120c0bf883d16e2129c26587470e4210041f282051086065c22f403780560a2c3dc80bf007211fc03a848302fe20f401b8b71094e132c3a4877d1d5a1e4c3ed4037840200ac01d8039006e0c147378e251afa37cc17181b51cc234cc12b84210fb901fe1f382e080eb0c1c23f817f00fa00ec0fa8407024a147403a81b7036a01fc3b8866080ff00ec01b807f1c2501d60bf840703ea049441e802b007600e401b867105ca0bb417582731aaa14ec03a87a518e2132c3a4877d1f1615ba03ac037007600ac33882eb05da35540fa84ed00ea018432483aa8ce300ac1458cfb007600dc327807f09d6355228ec40702fe1474040807d006e04542608c711afd01fe0158cfb00fe01d41768c9f047114760bf8407024a00dc015828b1af9049641d8124880f00e42038b70815300ac01d8039050a1474054445f80763892203c17f19b90b9e015840705ce39e2183c28b005507d60bd802a82ff0624015410f8cae327a06dc5910b95032e1d8832c805b148c30280ca805700ac140802c819715d42c88462805b00b440440538c6e346a016c02b0fd20c1c06d85ff0c12093401680530646117a029c7fb00761ec440c87cb0f4614c40fa857d08c6205c2c7853b0a3100b603a807f046a00b43fd803b007200dc68485890a8a254440680651a061ec43e5857f1a8e20f466b82ad0442009c0298055091e032c0bf867b008235846238d6d04ae3b1a06dc307021e036c2a287a11035043e183802b0f4e1fa401584650f4214ec2a388430ce2093408747bf8fe637fa22fcedd08be3b523d0c03708ca32aa338c02b051e19c43d047a7851e206a3d1c7f70f9519c601587fb051e19c4426430781b61fa41838853005600e401b8609022a05f441e848d088a2e8431184a70ef62dc4390836506121ed44154661822a386a183c7e90cc20c1c3d380370f4610d43fd8609055e0b74377877d150618823d1c7fb055e18246964307860e1f0c3fd8227109d01a603480408f43) (ReplayFast.packedGroup 6 0x217424b89548ccb06fc5b588c91fd227c22f4c5e90cc91bce26d84ae8dd71bac1a0834b1b1517a603a8777000e195c24c85210b12193c37985e919a11dde29980070d061ddc22084490806260a3bbc61d0d0601d429084db095e006c00382691d9a100c3068bc31c7a3bca3a4c4491a1d1a0e039807580ea1a0c5be853112c91d063a082a7055a272a3a0c9e105522aba341c0750ccb14bc29989a48bbf304c5928a8d14361b5c56e459b87fe07d228cc51916ea15e44f64377800e0dda28cc5750afa27aa1bbc92914b50a6624a849311a501d603a897f0a662d5203ac075000e100c14c844708762d7a14cc0750c3a006c14c82a10a661a0a14cc00700ea100c47e83090c3a006c1bb853305310dde30686230ef61c841bb849510d5100e47e84db0a42185435b881d0596074c2fe83f50cc90dde1bb83ff8bbe0ffa1bbc1f50f6a24642bc898680eb100c5aa840300ea10ec5af8521000e162432c86f30b360c6e145857080eb100c47e83090c3a006c03a829996be0a5c46440758a42001c2c486590de601d426d86150636166c28c86b7003e0e341fa85fd04ca0ddc0d982988807100c299897e8e4b12546b844038a66111c32c88fd0612162400385210de633442f785e90c9e120c5ff821b0516093c05f84030e4a06a449189a10b922512379d0171f8e069a18dc52109b6185440e88fd0612187400d80070e821d2435b831b0eb60c9c0e98f2f0b350c6e2c4831b071a1bca3a4cecd11fa0c2430e801b1a5e268430487490eca3bcc2bc89228ecb0aac15488568e93243c42c89410af20ac455f4741926a2434492857905522afc49746d7838a3c32352c6590d4a0bba35bc5210f351a960b982e68d1318e431a89c88a83150450284871429191618d8ff48c4f213c66845af8b5e14ac5e945d584da14ac2918ea68a2f189c2bd86a487cb0ab4153890f0a62272a136c3e504d908be179832109be08ba25dc48f090a2cf42978b98895f0c947fa43e58aea15f450f408981122f342478b868113123478f40078f2e001c04484af07c902c62498b988113185c1218089000e148414080b10c9219342c2824f0976042c26a40b18a420a0430b8089016211ac33883a9019e1f72058c52109b613c41848cf7011200ac058852f0a6204a40df8957122621744ad88090afa0ac46d140b1800e02c42998b7c8057115c077802a8163148426d84f10612185c1218cf70502001c48f8869131a25844be8495056218dc1f485170d123a9c31d80b08b5f25e4291897c8ae715cc2918979087626122b9c97d087626222b6c967092e2182294c49310bd146e4a789471292214c4a545178a5e111c4be44e98a5628821f9c3f309d2148c3fd899089d31d944ca43f38a6214ac607844517a50226044800707e612be298847d8a56307a1f9c089000e0f964d2852313390cee31a89a084f309e4298852b17a61234607427984f2148c4c8848d12f109e64ca848d12f909b660d857914410836106861d0f3e25842958b6e841b14cc297852913350696154891083032f9c29881278e82204a05ec4e91245022604484af017a148430b83a8817b14841b38089800e187429080890ae619142c2858d09de049c05e807b008e33dc0b2856d19760b9446783e51d9a02fc5a4847106761f0c30e8b4908fa2d5205ec6170179049e0448645028102f63d68cd1034a16ba044c4db0c2e001c29084f10112021c03d8239008e090c67b81650602018417e86b700ad022629084db09e2001c30e80bd011233dc09340898a42022400e83f3030208340d1863b1e8d022623f8327011217543ea40bd8a42136c27886170c3a0c9418d847f017a2d24238801f050209e205ec52109b613c418d847f01de09b41fa8cf7019e02f2136c52109b613c418d801e800f162413685170a42001c0408d030cae35ac28d8235199212bc2ca46d590d614ac48145178b12145c136451b8b1209b468c80cf0ce109f60688cf484db001c32b85210b1235ac2eb827d15e609b478442ff8a422bcc00f427d8c3a006c00380ed0a42185c47e827d003a0c6c17f82fd00ce334410683a51032015a13ec4db0cae1624290827d0fe63404379859d0b463ff43bb40d581aa3e72129c44508762e32003c51b04a6001a071cc7b01c51a0e43582af12a519c6290867084a71484140825309620c5c2b8467188be1984278464786463b722cfc59f19810b1e608852b132d0986191846504c107b62ff844508760b1c0f68b8c8b6f2f54295897e84a7094c07586608a37001c2c48517994e12be18b8164885f2b0c21f8ac687ef185c2d281a50a2d0ea61d28cd0874f2f4421f8bbc802b005458a843b161102f605e867084f303ac13c83a5058202bc08c42d797d2111478542c791d22372117c3a3045e34fc73442bd80c23ff41d4427d864e12c2003c00701d909b60688d1884c3148457984f10bee1d22129c5f90bd609da0b5c22f1b260e8a0a5c4a9182104be067801e80eb028403a40bd825e02f2076ce551fe1001e30e801b0b1223f400380ed024f136c290814b15e611fc40b801f05ca034409781268297136c30b8521064e28dc2388b4919a20e941608c3d1db21eec130811881db23f418d86170a42136c003851b003e18741928b4908e20e9416080af07ee0a0408c40078c2e03bc00383ed08a610ba003c0ef0c3a))) (q (q (ReplayFast.packedGroup 6 0x224298818108a220ac4bb848f12cd1146003807504f2148404485230a6210cc0c086090bfe153c3bd86231012049a13cc07504f20986130846501ba193451c4279811214c401880750a4610cc0c089990c6a182413c44338aea266469087ee85ff2f645658b1319ce28320c0c075030209f619190051932035e06b83ef003d06060be80890a62148c098899c8113001c018847d011201d421981810c8e1f745468d2114d2123c13e418188fa0bfc0c0408988a2182423e803100ea001c290851b0c8e1554690808904fa20245f3455588fa00c42aa863504f309e41f98ef288a311f417f81810bfe146c2aa863500621f8423e84510922153c3bd860907e6188a058c487016111f62b983ed02fa04c4018847d134915ce00380311f2205f401885ff0a360bfc09885730fc216bc2aa8623092a18d47db40df81be0b947ce427d8062146c7b48ef300623da400385210bfe176c30487d5152e26ec520827d1e1d14a64b7852b174d13a6274891e88a326542958c0e85ff00c403a832305ca326417f80070a42175422887d5086a146c2948ef30c6a155217fc4830cc6163417f45d58646103c3cc84df01a11556018899f0a56306a294c07506460b9464c851b0062148426d8d210f32198c21a87f28a3700c403a85d51a4227ea098c4f3006201d400385ff030234844fd81890ff61c8c298833b0a521554348851b026224ac4bd891719ce24f2098c5ff0aaa1a443398551125a04c449f4723800e01d401881810ff606246908f911ed20a644fd85ff0aaa3bcc34887228ff7148440447238e4610ec5eb8a7506ce2c3a391ca7f17e22c5c35bca1119ce2b3a1b3ca0b19ce2b220c0c0070a42202400380750d6e1fec2988d21006227ec1b385ff03020a2c12780bf0676131c3918817201225fa40bc96907aa260a409c5ff098e1df441b8ef30c1224b20c0c03100ea06043fd85311a4227ec1b385ff10261bbc2638635129e1ebc48e4813800e1df441b8ead12591fee29080070ff620267878d1f01d91fee00380310faa2f9c03a8d2113f60d9c3f9cf691de502d605a85fc8fc31f84291853110cd1f76546844514e90d9e0188075119e34843ee852306ce123424a88f686cf2f2424888de85330a641b347ef8aea25b23f0c8690a562402219c007086624da3eec7dd11c612445e647dd891a125447d45738ae614ac3f08bd28fab181c3048a7e886714ac54943a7972215dc5f84367970e125c471431585ca11942068465062a034203fc4d700fd0b1e1d384451efd05de2f9864e8103213415682a7138d00c60bb8521006216240408075006203541b38bc317063b340bb8007058e10cc41d852b12460aa44a240d59b3e0c8c2fb80d50cc102060408d030306350236ac579174916de2fc82450823117c5664367806201d4290832105e617e40f6cfe306c6045e08b8366806314840bb80310cae2ffc2c4808103123502018c5b700ea00c421a852100ea16dc0bb81ed1c7a1b520f6c58b093e07b2018c5210b122bcc068803085ff0bfc20847c397aa1114608473b8e7621fc15688b08e770abc15889dc8e5f2a242228a728de7339c56f45b782ee0b1c379817700ea14842db822f857a08ba2dbc8cf0da90b1e16384450b6d1bce03a828b0de51b560038ef50c461dec76685ff0daa2f0c0fd854f0e070ac44e746f38b120a4433841638e5e058c095c12b049d05de0bb8d6900e90c6e1548aa882ef05dc0be80751a422e0c0bb817d06351a0e7eb89e488072a442228a7886370c6c38180071d9a1cec16b8403002a049c49082ad0442404c37986828e77001c18d870308061cec3d8cfd71b3a279239dc0070c1a188c3bd8ecd0bfe2f0c2a747258e4a0ab415389a88e4b28c415489aa8e07348403a45e98bd2239424988d68bd3125424b8b888a271c945388491111d05de03a8d6902ed07b618f8ec1075505de0bb81ed090601d400385210b12348428988fd119e195c6818d6b1c6a0b440e98c9e82ef01cc0bb42e78e7625ac248885e82ef07b403a81770312233a0bbc6590a42359468085a305ce05dc69741ed863609a40f644c3855e1c0a0f6c0751a422f0c003831b080618342898d690b12148476681ed0cae340c6b58e35046a130c77941ed8c1a18742f48ef31baa0e9c093822103d9130e21a84c30fdd0c6e03a88fd062e0c6a381c2ad110d1bce15a901d088a2b7a341d01d088a2a422f4c61d149a18246ec8ef28adb3afc47c455d8aba298424b888e8abb1254249888c8a5315b424a852881db1854668407580ea03b225dca590af226b217fc0d705fd0dde2bf8577143d0a4600e857084fb163c2ae426f965615e44ee40758bd206fc03a852104fa1464379868304de1ddc21a83770c12118425d8f391de509be29080750bd209f4379829100ea17a413e868304de001c1f681bf0a320a843818ef30f2710d4202c0dd09321ffc20283f087db1264035426f8d0617a4150827d0a4201d400386f30a3206fc3c987b10c123bcc1378435000e136c03a861507da1adc06e881a8f63296c52783d514ad12ee25d87b116c11dde25080df0f490fc61f8801e85230a44298877685232d0c24b88c484fb17a403a80070c3a14842c4801b0de62bcc3dd82e50d060a84201827d0e06187400d81bf0f260a4477947bb8f76279c2bb89ea8f7715e42bf8b408eef) (ReplayFast.packedGroup 6 0xc4310877b0c6a089424a88870dae09e2112c609006218843bd86db05fd079608b8015006218d413481e50241045e0be851f002a00c408b8269044a3ebc44d42258c1218d439a81e58af23ebc4e7411787ce147c3048015006218843bd86b50c3a045c0f684510c7a18fc2a0833b044a07920f6c01b064216dc2a281ec822f00c400a851f07ce1824310877b0db618d430e85ff1bb61cd47f78579022e20144e582e10d6d045e00d82cb1f560c842a28813022e3a322f9cd21138117a65e1873487cf147c00a80310c6a17a41f38553970604821f3c609006218843bd85ff0af215dc78589f513860b861f38f0d0aa60b822f4cddb0029147e12a851e8b830b9467a451f81ba08bc00a86090062147c13486350b821cd42bc85770bbf3ebc4e145c19c7a147e40d81150eed124630e88d908821daa202c0310c6a17a409040538c1218843be877b0c6a17fc2bb889d00a6048424788f087e30fc4224844117190fc659d843f167d0de65dc844116a10d962c6846b06420d92173c5770dbd02c60588b8709122f120c5c095008101fe1bc87b4802b182403f80150316095431a80310c421dec3f788b9162620f47b8426f890e22b212ac4610809062e30483f1002a138c06980310c3e1dec03f825511fa0c245898b190e42062c45c42558c12034c018861f0ef618d445c825513ae15e417342558c1200c430f87790e521e04333863509221254137878d0542095439d426f806215e4137825513a1138e2c486570a8a340c6b5818704690fc62c4801508c203743ff85f3186d0d9676b8fc906c9005600a8ea100fe18d430480310bfe187c3bd87810ef2199c39483f10c8219cc13487350af21fbc43889d513a20a5c12a830911fa09ba248caf11616205c4a443f181ba2c6c1f88635006209a424843f18faa08be19285c107e218ca00ac07f0062119400a822f0c82182431087810cce1dec31a87990d86099c40c82bf0e7634841ea851e845f190430480310c6a08bc1348734845f15143ea8d21045d119606e84650646103c66583f084c718d4331407f82fa01fa0bbc5ed003d01fe594807f006218240bb863509c6098c0ff861d00361fba271c07f0c1205dc00a861d003612862ef83d71e71098e30e8af100360f5c587407f806218240bb80150c3e1dec2ff807f16122c541f3826315fe348459084d705c22aa2131c31b0c6a098a18dc31b13b501fe018860902ee005430f877b0c6a17fc2508d210d062c4c0ff857904de275c03f89be894300c430481770c6a128427187d503fd138e31a8b0710022bf2250c1770262128427184a9154e0aa44ec44a1954a0aa44eb41778eee119459484a10c3a006c32e8853064a16340bb877490af0c9406f485390a60f3c1eb8b0290a72bdc57740d79f5a0c9406b8f84909f213c7ff866d1d260b62427c91d133e250c1128b5c909b088450848098a76202241bc22313ad20ae4a68949122224ec40ec2a903fd177e58787410bbd206e519831d0995206631a85ff10b625343318910894f0c74253481789ae065c1948506902715142f684ca8ff70a9c156890e8fef151400d47f38362391a3f7c5790aea27823f0c48b0912235a3eec3d713f11f562bc857713a51bce3798a1c8bbf18d401889e10bbe15e40ff47998e6a3fbc2bc89e0838b2a8c0e289d48ee30a9c15689c28ecb274c1548aa08b3715fc249830d0b3509561f3860904a91cf62bb8a688abb18d42ae854f0e4715e42bb89ae8d7b123c090460b855e0ab443b42e78ae60b9a12ac4d70c160ca4283825508491a4615782ad10d919ce4eb88ab162a198e2bc8fe884f709ec4e4450b8be6142a322c2a70d791856048873c87c7025c1f145f78a763c3a076c53b01d917b626f86448b830fbc2e045018c6a14020c7c615031d084e04982128087125c02141ff891a07fa285c5f70a15141629c85048bab175415882a9113d17564e482ab110104c609889d505522a8a2d7c889056226aa133c267115d15ce4eb82b1115515b62b689df05522ab22b6c2ad054e27222aac9d5056222a228fc51f114e0ac44e9451f855a0abc43a451b8a36277c15888b28a370ab4157888089f717b43b844e98c2a17e428f44918f1a048453e448594d6125c44b445197ce114223eca8d091a29d2228c5df091a2c3c53a8bd714161b5c564441388262d7c21d8b5488672f2c24888e0882711042238bbc881739c4242848b11fd0f961f28495090e224a1f2ca6f0916223a19dc5410676378c0e287f686770cec0e28ac5090a2b1a19dcbab17950b9e5838f71115509e636d82ff1ee2228a130c26111e6122446842618916125c5cb41b39d7e15b424b8b9c8303183439a40898906102c06b841280eb06cc7264031830201d4018826102f60222130c18100ea14c40bd81a98eca2164158890e834b13a429185311235060603a80310e8214c41f281a5127504c61568a0c8113022445082a91105022615582b1139501d600380890a4614c40c0893300ea09840be813080eb098403a80890a4614c42198181000e17fc4958931126624d424681310c6a13ec486817b035224940e3892684c3098403a4181811214c419d845100ea09e46ab864d18b214841918d210112148c29884330302037c17285d5086a0b9c29880071025114622880890a620cea129c49304a5114603a82791a42)) (q (ReplayFast.packedGroup 6 0xc2402141258276048400a83e5027618d400a803100a604947728180824b00c400a805b024204ec271813f028e04e42bc84bb10da26cc14b830911fa04944dc8fc9065201c408a87e28273014c31a81570272294a0abc0530fd9051e53689b1111e28d452886070af211040fd413f80a618d4391813f0aa229244488a6314a6111c36f413f8c6a291c5368a61111e294422082e6827705f402d4139888e1b72090c05b0c6a0054018817d00a607941f68723090a0602040c5750e79016e02d8121002a00c430e81e50a2607b423e80810d921df4312813f0c410206040848d149626dc0e38a3a810326c452381c71469016e09080150c6a00c430e81e50e4a016c4018d210e5e181439a85790101016e00a803102421c940f2838f0c6a187431286dd0ef61e0c3c285791dca1ac4346869b136226ac3e387c9136e07b4436890d179e0b7416d83b302ae025c10e86ab0d02016c4d4811d1369016e09c805b027504fe40186051a421cba098cee50e69048600a8121028e04c400a8402826300c400a81310c6a04fa0a3c131002a18d4018814701ba1c8c39a86dd0bba10d40c08597147a0c240d98a4f0892299a0d9c6350bfe06cc44a89b7150a0dbc02141b38bfe11243698a54828f18d43238f1714fa04fe39186dc82630054392412194ca3b3a040d023136d014e34885ae802b014c04081e5002a3e1a040c053024200540be826080a70054304803100a618843c2869b010204c428d884e810302040f2860900a600c431087850d36048400a861d03da045c1b28bb7045e3ebc4e4408197860054098851b010104c60be8121802a071409081b303ca10cc246849511f1048600a81c50a361824018814700a618843bd87850db61a6c0f281ff024204fc56d8a19056a04c4752413f8c1200c431087850d3604fc1128445045f40347d78942827f04fc4e44225941240344bd41e581ba08ba0a3c015038a146c304803103ca051a0ffc609006218843c2869b0c721a248068942828f071400a89df028e146c3048031163a1cd20e2c0150c3a1824018856d038a07fc31087850d36089474f41ff964612342478b0d10ae2c020e2c0150ada18743048031038a18843c2869b03fe08960f6884e83ff182401881e58c421e1434d8ecd024204fc13d41c5802a15b430e86090062277c58e8735028e15f40f68b2e8263077416c408180623b3409040539662005630480310c6a005402981310c421dec0e287d7010207940ff85750e3a130c0908201890e23d20ffc0150262071402987d70102079430480310c421dec31a8909175a1c720f2c609006218843c2869b03c902060be8053002a1f5c0e28609026200c4310877b0db618d411282010aea07fc30486210f02199c15382ad04f21fec15f83d70be60202100c2010af23b444e584451f5d07fe0ff86f28403182401886210ef61b6c31a874106ce07fc56e8ce71435016e061805a838b04c40188053002a1f5c0e28269022e08047b6878e84031824310877b0db618d42bc8ce7113604820e2c0530c3a07b2098c053002a1f5c09881c50fde09a431a860900621cd4095c12b162507160188609002a014c3eb8131022e190413486350e6a15e44f2413182fa187402981ed0fde00543eb86350c1200c441586210ef61ad409881c503fe276c55482011649071600a80530fae18740f680310c6a18243f7882b0c421e04333874105fe09e415f84a11a422cb2098c9d5161e04c40e28346822f115c2c581168257125413741278ece04aa08bc511030e01847ca405380a600541f6817d04d23774018863517860482029c0150c6a00c40938053022e099c16b88cf0241099e018826708922fa4090848300d5099e01880dd00d6120c09085970f75045e13382af055a21f4224844510e6045c305426784ce112422282a10aaa045e06e859680a7049c00a860900623c5c17f80530c421dec36d811706760b8418d89f88677281c6738ac6822f1824310877b0db6111408b89f30637339c31740538062049c00a8f1705fe182402942ff8262111413cc31b054e203208bc6350aee1af2029c6350c42014c3bd84451f7a045a093c0150c6a18240188279024e09a417f88cf17861e3217fc6350c1200c422980dd00d628f4326864b09061e344fd8d2d09da3562093c279002a18d40188f17024e154c0188279002a3c5c09382ff0c6a15dc1708121091e281c36b8ac6824f187415382ad0ee21fec4e283d5024e1d0217fc5790bbd0b8631a85770926048213cc6350c1200c43ea82791c8209a43c642798faa005431a860900623c5c30f877b04f21e3408b8afd091e2c2213cc0310c1218d400a8f170faa20ac30f87810cce18743b281270e820afc040880907a23ce2093c01b08b620242a28081032e06ac71b41178bfe153c0ff849315fd014e31a8b0915fa15dc2478734802b005408b843500a6049c06b817d06ca104a129ca0d0876284a093c4350c1200c431087850d36035c490900d024d014e08b80530f26094c2bc85771e1610ec4fa4253802a045c029817d0f261014044c2af055a182c21d887880a7045c3048015006218843bd86db0c6a014c49082d7055a339c0908253085d014e08b84350c1200c431a80dd0eee09a402983f10646254404489fb0e69079650687af17b5045e0f2863d0c7e045c28f8609002a) (q (ReplayFast.packedGroup 6 0x5cc25f8238825f04e4021805f008604e41218d1906a204ba09cc0431e26071c117828b00e6061409f824f048a316c420854b04363bbc09c851d0e26051c1378fa503f6155c5b68b771962296209cceef0a96165409c8fa50862070a09fc1c7030a08bc145854b019e3bbc21881a10a3a2094137813e8343152c2ca81a0830b071c1458267049e1e6c145824f0086405c27481850e61071e039822f051607b42a581ab1aaa071c46781bf12ae258c4ae8445042509be2a580fe83db0a2c137824f045e1e6c276818103d909be11782670516152c0d58d5501fe2592133c0430497033c1258204847308e412785fb0bde3fca11cc0f5021610aa117c0730cb2129464f4225856201547fc421392c6257c4aa8961035215a2108c63b09c205260a482058e1a007a0ffc34d0686395a0e3c1c7079e0f5c4b741c7932a0f444b5404382f601cc02141c18b3a1f2c0bc41b383fe35ba0d0c139027f04fc74180310381046625c81c6811f023c27b84f91ce9023e71084f51c55010e359804280e339bc19b8e6c808701c408c808f019e010c2c1818502e607640d08177164d04660218071040a0a2c32c8583030a05cc7ec8119019e06cc17784e703b20f242e1831883670a2c2c185c5036610042b883811049081614586590b0606140b98211021618b42f582048423160c78c85f9040b07641e48c5b0f3907fe1a18e2083f706fc42e89571226255430087e6800b00141e44071851601c20e3c1571cf101c6038813b1fb2010c0b98119019e165428e8713104a071610881ce836706841e4413b851a04ea038c28b038a3f6427680430a9606cc0b981890ae204645a4824b038e338c1828070838f18ec389825b060614220e2c65503660a3417780430c76139c2758eff1cb60f241e083c50e4d06ce02180a318b61cc412d407180e2259205cc4ed00e1010e35980b9008606cc047c28b049e17bc350808e8367010c14580b90cb2033c0b981850312042c3b18b490582327c0bb84a480871acc02141199e4a0462021c1b30516010c0c48471169202e432c82ef038a0c142768c6312c9071629b876e808706cc1458043011f3c940c4847102e60462021c0f50172071404781b30a420a2c0df818905c6042c5a4820504e628fc52e89ad1116295c52984bb0562010a0e2c4ed051606020d9c54301731acc05c40c39d561e3205cc1b3018602e43638b788233345408c41b3817213b4061807116f102e60e280b8824f405c79782ee8173030c16a80b881871acc14580c3006218740e38127031222d2093c127038e030c30e8189169213b401885ff0c1a187c3bd80710a321992093c1c7018618740c48b4905820614030854b09d613b40d9874f024e396a0f6cb6b168e0f545be41c78186071630e8fd8838704fc74141c18f3e2dea0d9cd1901ea1e520abcb650e1e2daa001c0230042000a09fc7bd16f904e6375874482630a6c19b829e81ff3f946c083431ce5033607f8c16818706240618b7f1e823062061c28b01863c4414485ef073e093c08380cd1e3a39f46c18b6b068a39d2066c28b0caa030c78885ef049e0a241cf8edf0a4203342ba83d70f7a39f4686829d0262086c2df86650ed904c67f08fcf1dee0cba066c28b1e2217bc12781071dbe2df414580cd09da318a066c443087a2ee2061c0c30199049e1d184a4819b0334092c28b0a7232ba07fc0ff18110336066839f05163c7473a8b6b0516044c1a18d82819b0e7c32a828b027e04c4092817305de049c0808185047207bc1eb83db0f7a37e47078e75019a3a02092c28b0272055c1458163027e0e7c0d9817302160404089818505c61ef47978ddf1b060c640928e53107238ac7408023079a05541094131851604c432a828b0c56044c276818116f906ce145811309da06063f18cf30cd5055e0438fb8827f195414581730216130412780870bde18ac145810b030a093c08285fb0bf20914367801e81732cc409f80b8828f082c2d6413f827e309c0c48c1500e63c4c5ec843717e504fe613828b08de0d3c14586551e4606ac712813f0516195431685ef049e3c8c73080f51be6095c54c413f873e3094171876881732cc405c8c2700e63c4c0c4813f16b22d3c21b8b66827f04fc688843917c904fe6838bca8173309c05c84670fbd02e614580b902773b7c09cccad026317bc08fc10b049d02e614580b91e2217bc12784ed020e318c5bc40b9818602e45bc40c38216346205cc46d017223e41eb8904817314e4236828b0216093c12281ab003e07541788131182621244238a971836267c5eb8a2515ce0f641e581971bae384405c80c303860704601811f1c0504c61eb8993181a2a2c56d81970172380c08e8bf8824b37e42dd8dee82432e2c24588cc822f23942458bc6810321dc24b89f280b7016c24b848910f5016e43a848b13ed014e431848710c1010e303843f0f19005602180151531010e00a8121008604ec1f24043802a010c0908635006204ec04080531dca016a040c0810276005402186350062348477a80530261020608b80150086020409d81210c6a00c4029805a822f005402180810276049431a80310bfe014c39a8f911dea29344de85f70b1e19ba02dc6dd14f2111c52f404380b604940be8121002a00c42ff811700a615743bd86350bfe188477a819b137a29ac44b88fd06de) (ReplayFast.packedGroup 6 0x22e08d807b004201e41958e17013e35bc03b8e25094a16ac642867f03b6160470886e503a238ac27685670116073e1d78e2282370e3c08d802082df106c07b8dea80ef008403d8077099e12fa08dc3931c460e547a18e1e814710547334021839e0084710408b894a022c71483610b7a3112010c07700f201ec71383071b8a0dcc711848d06e6388c03b807900f60c1c6e2809f1ade028c70b83b30042076c708811b03a238ac2a681f70b7611dc37b871a804301dc03c807b060e371404f8d6f004200bc0518e170766129404586cb0d0a1a1c7d186790b020d842d383df043e05bc255819f09da387a1b9c0a31c2e01dc03c807b060e371404f8d6f0766129417b839307c6241c34286811f461a8c73384a906e50f8e1c984a5011601e40ed8e1103a215341ba870b0d4619e438a85a704460f7a0e7ce270136371404f80a307c6073c71143e3813e35bc0518e1707c60ecc252808b09aa0f7438b8fb109421b2a26ac07b091b0e3c1ca848c898703d46f5448d9982387a1f1ce2b07c6028c70b442387ba0e3c66043e3894a0f8c38c8679013e12321b0c4230b4d073e6b780211c2e129403c836103b6073c70844bb867e3882252c09f0365040e0818dea89473214250c1db02363842246c5ab1add121631d8c1d05f510b63098f9e881b183c31443878a8a0bec1a9859485c333c47da42d39a420e1a144c3d1140105d67318e5d082e398205cc65709aa02e4169817506263c8c0218afb093a23244b28a5f16ca2dcc1448ab682eb0b4c05c817516fd0b4e17082d30b8a0daa169c175020e1acc08880fd1e4a093c0c4842d0bde0b2c20e871f05a62fda0bac17501730cd435980b90d8d05d60c485110cae135424e840d0c9a175c24185c704d205d423ec5210bfe151429b82350f763eda206c0a303121cca169c40d05a5119e02182ca88af010c00a41c381ba0e2c0e144518ca63ac221fc57d1e9108463cd821088670a3c22a44038c1e100a218c53d0d4109ee298827a871717ec78c43858686000a11ac6210c0a2dca0ecc5891a4e0e2c1c2808700f602141e281d90ba2196411a4003800601020dacd771c3a06d4732442f8b12195c2e683c50aca330425843338b1219442a18332839719240e543ef8696329a0bfc17f0a8a316c1f785d082ff05fc00d4399839e316c0ea85a10b06173a0bfc42f008619441cc81cf03aa16840bf442f80f2073a1d1c43f1a710df6190801a85d30c8426e82f31a421634174807b06fa01841d143bd8d3e3d7c21083bd1a921a52206c6f90f7d0d5e2068837162d0d061ab83411b09104624d8146881b089c4264035805e00d46bd4405880a0f3c1e88a1a880b1f744fe40f181e20672201c5390c55100646389ef04421f9a078c4df0c3211fc078801e87ff18ec2c2865a87e3309c6298c2109ae14021f7cfd11d790f9e2f680d1140507c62a381f087cb15f463f8f4883b3160c0ec85cc83f3185c0fc43db8c72273a143c28707b311bc02143cd8ca2152431543a1893e0e821dcc0ef0e8d07261d281c88753020c04285b286fb161c1be8dc8874f162c32c8f00873f05d42e943819d12140c718437b8b463542182c5ff0dda1bbc182854e81030204249849510e9092e29f824a81530fbc05443798a76189a1b3c48b0d5d05460a883b886970d7c1d4432f84461f9a11dc0a304750c362498447061a0d2a13bc32f140103c6078827686770cec21d851686c30244410435389ba16141e0859f04b50d4631a8bf2869717fc181877b0c3e176477d43038e420c0a19dc33b0aea15ec5c7433b8a2e10ec1d34337866e10fc2248b5e866f2dac2208bea865f15fc2bd8a2c863730241e98bda863318e44a24187a03608b4194901e82eb05d40c381d8860b176466d430387fe153a17fc22700590bc61548a2c85df0afc4de42ab85561c0c45142ab85520aac44342e798b61b8a16bc25b104a073c0438cc0842b0b5c10a42e18b12151468142db88a628f216bc833166620cc16b41e78446079a13dc57d04f50a9e15386ba84cf1b74133873485af088c4f142c1844234b215fcfa10cbe0afa150c335008509be137891f0afe25ba029c053091612544ba429f8cc2104214ec32906c10a2608e864484f7088c23142798a421654018426f8afa15ec48a41fb863a034204ec061013a07ea100cbf308762f620d0c3790876111c5ad40898c3a0684044843b0ae5045e08b84950401099e30286090e5d092e2ce84e11a8507ee6648a0e830b06144f1818503f509162518146846708cc15482ad156108e60438d348467273415389e2840713dc27a8e2c82731394101813884632b7c59482b5152108be1d280fe84271dc43b2408981120ab40fdc2af110907b60f6835306920cfc74841ed91320d2c1a08e8e838f36241a18e888387119c206864b0c5906863058554830b0ac415688b682e718e457541478c761bc2002c1cf000904fe1548ae882730dfc3a1412f9dea1882021c6b302f60624145819100863c4c021812f00be04bc0a08042825f04bc14580430272196409f82ef0472162c32c880f0ba504fe09781390cb2162c1458043046208cc7fe8239020a0b0c27683a2827304e42a5828b027e04bc127824502ed04fe09c854b025e033c0bb413980860a2c09c824b049d04e6145812f008617e4122879b09da007c7a7837b0086))))) (q (q (q (ReplayFast.packedGroup 6 0x387c007800b0cea3f4c006400b882a002403d8e1e8013003c00080111b8a00247108091022635bc0d980030cea04046f583bd0016389a007c0011bae003c6e28e25004e0e3c1ce8e1f005235bc7e986770ab239647104029804e003c6e2839d1c3e0e3c71280011bae388472c86f51ebe39fc01a4027801e37140108064801f00046eb80271c0604dc007402786da00a40138e271c420f0c007813501663ba402c8dea8053388471280011bae003c09a81371c0603f46f5805900c6389c264802880c70f0c77440598002375c26280291c4e134464a84cd003a3b240a38ee680530ec40aa8062804f35bc0468e251c4600046eb8d6f004600bc1aa84c9076601046e186750cf63d7c2b58029004e387c2cc8e2080531cfc7af83b30992388c0008dd7078a388471584170b720efc27f80cb089611342c98621095a0be41fd86e71a61009e71284c91ade0d541d980011bae008c020867f0b02108a009cbfd0081003e01481b3005235bc00980011bae003c052802701ca0e4c28e8e22805300046eb800f014e00d2007c0011bae009c0148e250976003c6b786970b55003e00980291c4a01dc25d80011bae009c710800f071e0164063869d0bea3d0c71384170992112a02cc02900ee004c17e800f071e0fe4193835f00b238a404585b90dc238aa045ce21076200a471284bb012200046eb8027043101661c781db1c49003e71083b1002600a47128077097602440008dd7004e008402c809f0d0a1a1c7d186990b02031c1ee83f9099210dc7138331020a003c1af8e290b7a023c1058e16801f003c5af40778052389404880011bae009c0108e23072601643428699018e01dc6b7808b066a011a045c0011bae009c7128e230726024402c86870b020ebc1ee84370ee6388203bc35501c900a60898d6f012200046eb802700a2388434b8384802700046eb80271c3e1d343888d6f0d0a1a6400983490051004e70f87110d0a1a643a68d6f0002375c01380130053389406280011bae029c08140138e221a1434c809107fa1bec0098028806b03f46f5401180420e74032400985fa1054010804900ee0cd41ae835b1c4235bc01a8e29012a16ac1d880090cea1c647af832d0662004c047808b078a37ac2138e27002208aa03bc0771ade114c0074077882a0bf47108077012200046eb8027008219fc2c083b10cea3d7c19680130116026a008c01103de006470e408b87063bac1d880011bae00847ea86951c3a389c0828ec905da08241c78e2b083e385a007cbdf1b8a024403b82fd1c420ec408980fd082a38840108deb08561fe41e1810503de003c0a98e1d1dce101c00883ba80ef388419f81b300db044c7124063814e10842598694801b044c6b740019c42130c0858e25001a387c19c841b00023e3c5af40018216389420d80e100c637140068e1f000210ac25b8143033e380a031c10b1c4a003470f833900da000426283b105ea024407a83dd1ade1c6407b8fa31cfe37aa022c33f1c490036710810b1c4a01b4010833f008a1c6433c80a31c46018c6e285ab0019018e1ce8062808b388404580450216389419f83b1000213140838d6f012a0f741c7832709da0daa022c10b1c4a0cfc1d882fd1c46028c38c800d0002131404a8077008a0f72051c10b1c4a0cfc7d181f71ccd022e710810b1c4a0cfc1d8806d00021314010811b05fa02a471180631b8a02441c9808b07ba35bc38c81451f46028a08dc3f91c42042c712833f024605146b78095027a02540858e25067e0ec400084c500ee0f746e2838f023505161fc8e210216389419f83b1000213140b78b5f08960d7c18f872d1c523d7c73383311c461b84047412387f238840858e25067e0ec400084c5082a112c39686ad1ebe1c647338e231a760f0c7648cc7071e371404883dc8117042c71283550b5619fc2c0808d000213141ee83b5075e38ac71184a30116385a03bc06d0042018c0858e250002131404a835500ed042e000810d1ade1314710810b03660ec404a80f51c3e1024091838f07ba04f638c84ed0011048e07a8e1f012a01b400084c50042018c1938dc505fa16ac711867f07261caa085c46b000103d60368001098a0bd47e98cff09f901b603681451b8901de1c7839d039e0f72036c107026a000409e81710306380c2618d6f011a00bc02480f500ee01b207acd6f0cea06cc2d5406d829a1a7c03686ab08f6048c0f782bb04a20b2470e40e58b5602343a5400181ea37ac03b810b1c4a000420d8e2080033884000814d043d01161c98dc48003042c71281d1066a00040228675020e062c6b740459ebe1a7c196801301c900360838d6e801338a46b7802119863e8c33c85ab008201146e280091aaa1b34374808f041600320cfc6ff033d0bd6010838f00c60e546e241d1821607447128e21067e07dc5af41d1882a388417a8d6f07063bac01081d1027a010c68242f58042011a10fc7611c05046e08d81f78836130a08dc383023615ac711844b03b713247648e2683a3380c07a80ab1bd5046e1a28bfd0b55027e0488d5f00b1026e0808dea81170ed41d98e2b0ade389a014c395005101ee7af819f1c410086010809b1b8901de1d88e208043022c70f811b00f6008403c832b1c2e027c6b780771c4a12942d58c850cea19fc0ed86a30b02384437281d11c5615342b382f51c45) (ReplayFast.packedGroup 6 0x211408587fd00860ee4416410b820a1fac3e28fa110a102b63fe810b0ef6046c08e87f1020a001c02180ad1a310476082877b0236001c36c86db0d6a012c0278049009a010c68c80ad0f9e0aa415281eb0bca18f4240882e815b196414f8545015a0e64703411b8db61ad43fa80430fa6012c024804d05520a940f581e3047e15fc10d87e50fb219642a28d0082171dec35a87d3009201342be810b03d60aa43d5410b809201340f3410582161ea4082811b055e1ff208dc8550096013c024883506ce0fa41f5881f105a0446308807a821f1e5c3f5410b820a33dc3fa87d30ffa1ec402587eb056a0a8c36d86ed0cda1f12053c0a70111041642a810387b20222080c58d0c760bec3ed40f9858a1e8207ac4f91cdd03ce359819081af0f2434983c081a718641bc87e908bd02261468088816b0fd405a40898caa18c42a38042804703cc007c00f01f2034c07a80370676008c01885ff06a2062404480d711de2e4c40a87e6801f03d401b80d3067603e4011843b1f12003c21d88e50562094a069c201020603e407a8365020215d431a8607087603e40698490820703e40818bbc81a7010c011803101a60abc39a410381ea111c1b28b5e820303e407a803703420d9407a80371ed203e4011833b020210ec4718a0b0562003a080c03711da2e4401b85ff134a28443f3818906ad03e60be80f5858e03ce06e80731976005206bc7350c0e284a029ccf70029008e079817d086a008c07a805311ce122406b812080a703d424b848b01ae2e2a011c02301e610d421d844101f2125c245810102522e040c48d21006e04ac0298bc105fe2f12080c0d704fa1e8a07cc0f9118209f446d40f9891203e409488cb0312348401b812b00a6237c17f88e281f3035c13e8668804703cc13080f908761104080848b00462382080c36516c503e6475848b17c103d64778495177903ce20583370c8e3682078c96516fa088c7a940eb824a08da074c11d054d039e7008e7b01f23792072c0070c41032e1318f508193050407840c78c0e0e8a054c2ad015103162438750818700c406140b9888e166a059c601060502ae21d826a815315f40f440a788d2010a051c28f1035027e29b81c0813b40245e8409b8aee322204ac6210ef61e0435a82cd01231b0401285ca811f0c5c653408d803605fc1c3402183560082045c5450d7101ee14781c280ef0bcc2f5841c80db13746cf4063864609e202ec32300b901860e282d680bb14ec2ca40578a721032022c5430fed00de030806d00ae151401b849b0036011201bc06300ae1624276865700ba134c26680b90ba6018424e84990a8a01b403b85350d6634fc1c48281002a2ecc5bf8bdd006e0d546e8407780c6015c2c4853709da195c02e84d3099a02e42e98c7700c2127429a806d1eb234fc1c48077002a20c4792407787222eca031c06300ad017602b85450086015c03687f71b2e017403085450d6613b412a8ecd04d201dc098810e80ef1fdc2a2807700a9017602b85450d6613b429b80610cae16d426290070b8a31dc11e805d193d01de12e847c80bb01747ac82590536073414a822904ca3d341ca81af06e20134048803307c1015e2c4865700ee134c6b5807b0116193c7d48056811701ec32b858900ee175c26982e30eaa015e217805680f7195c2c480770b9a35ac2eb84d31e12060c3aa8ffd00f63dca03bc5890cae0b0c2c4865701721732036c5890a8601dc27886571aba175c03d806d058602e203dcf5900ae0f140e940778a86195c2f885eb0c5201b62698eda80d30b2c5af901b005d018e2a2804280c3195c208806080ab258c0df8b4513de231c57c8055044231a420040618b122efc21782e70cae0e7a02cc7f31aed01162c584ed0a6e02747b940418012117c1b4403594d60f5454d402f8682071a014c09705b9009e184827880470c942c6849f08c202a41d580611a6e0e82010c1970001004e3098f34802306ac000400f80620632006ced1143215f46094009801a0c5c004801e801b116c1b1400b85160a42004c11105210006006800b1c42002471180011bae03f46b781b300460254009400d9c42003c712800b001a03f46b783450002375c011815b082a002471183b7012a004402084370cee3d2c01080f3014a0322010ce21001e3894005800d01fa35bc1a280011bae008c04a80410cee3ec407580211b2e3712010c00b02b6002471180011bae18540968e028023002471180011bae008c04a80410cfe16041ee838f072614d46e2400f8202002a006c4150016056c00680f3003a132a006c0011e49002e7108deb001a002c20d806c801700340058deb0012388c710800f1cce044c022400f8002375c05380091c460bdc1db80210dfa1c046948eeb06ea039c34a80ab1faa09447138e031c3a0bb43bf8cb2801b37ac71080091c4600046eb8d6f0046003c0d9800d1ccd003e6b7800b1bd6388420a84210836389c71281b3099e057c0008dd7004600247118e2105ee0edc04a80410cea19fc7af86a30b023cf41ba83df0b223d74715400d8e021c14775867f00d22d5a005c38f0012388c010839300ca3712004ce21001e026c1d8800f001600440048e1f001a35bc7e986750d3e19e404a802f00421a5471384cf01d2041470181ef009605347d340118002375c053809a801b044c007400b8012)) (q (ReplayFast.packedGroup 6 0x2ec6fb84751c1901c629d84db1a16185c2c28595048e117c037c0af049d015629d87ac808f21bc82f82df13c9004e1408047001e01bc0ca80130a422594021805516fe08d43c086bf037227c41108afa80ab011c037800f0a4201545af819500262594021853701e206e45bf868f0c0e31f202ac0470486068c3b780f30131011e0a78243001e004c02a80ab1ace185c13a816700861c241678047042e064427d8c3c80ab3c94037801301ba11c45a48118802701bc0218c3301e208dc67780c9008630cc11b806f01e201bc41384b902ae393a007c00f00e2004c67b828100de090c021824f019e02a40038177046e019c02a40a9850201bc0078043046e03c4728400f801e017c038801305021e5c0548e7b006e2d22054c2810486093c067879700e2004c67b806f12ca06fc02180a8801f01c40098cf7050201bc4b281bf0486010c1278797019e003c054c00715f22d4c300840102ee2d12007c071050239ec6858243049e033c3cb801300de090c0fc8b7f040a003a038c2810486047a037c28100de060403782430086011c1d280a900e23c9407b810d1ace07b4055c0370a9502a61218709085901c602383a5029e20a4121806f049e03dc08680dd15ea01c2037c0ab0502090c03780ab01de0a040708243032202cc0b2831d0602184c1388001049e02fc07d84ed01aa001c0548c21169203d206ace731b020d1407340b38486185c18081648157010c14080ab0e12011c27680fe81570a0413984ed045d02a60038c210a4a14b401b89a48133136c0a4407d84721d7a03dc37f05d101b603d80dd1861015e3288d86807f00fc605806d050e2c7c01f8c0b00da184c02b8b6505060f3416a80a9142d01b64c78a87007e302c02b8b65051e0d3c04c404f88de022201fc05716ca00fc30486050bce2a1c6008007048617dc076850b0a7607243a9403f807e2fec2ff805716ca285c0278c0900da3b3460380310af218843bd8fe911ea03545e3881d15b101b602b8b650a8a285c01f8bfb00da13742ca8bc71b420bcc1848353088a2e6c0bf86230afe23d43bd82b10165013e50b803f17f6263c02b8b650a62323c111827b0f02163c35f83d503722e6c6908c01032e00b42818a87180e025412d8b1f04fe316c725403f931e066c01b8c09007e2c7c1138c8f0ef61ad40278a17180e172456c404f807e2c7c4c78037181214c40cd8095142d00fe01f804f150d00fe02b8b6504fa2f1c4c780371812285c111853103363464072827f017e1e0435f81bd007e01f40648ddd01562f8a02bc1111816046c3048251131e14cc02b86250f021afc19a8043163e005450b81b7012a300404f8c088237046c6008a87131e0444605853300ae18943c2869b0ef21ca43c086bf0ef61ad419a8043163e285c1108fb303720acc0ca814f050233dc5f1827311ea0ca40708225084a2e6c0f28bc682372a1c19a811b0a6e010c6048a87131e0444605853300ae18943c086bf163e089c14084ed046e07f40de411b8502044460582a1163e263c2998057066a342c73d82430192285c61e82e5044211c47288037046d0446087860f0862046c23681108237043c307811b051e114208dc10f0626044660483d717f5043e600898f021e302432885890a863cb40848f29150e0a745f1410f931e30041eb8bfb104e043a02bc0571816111c2248441178e2fec1f68be280af015c5e3844308722fec2198be280af263c21a8089163e046c543811117c610f45fd8653006e05f402b8c0911ea300411382af0d8a2b6208dc82717f6110c21e8bc718ea2f8a08bc5491af1043e543819702170a3c008410587f2045c056c17d1b4102a658f898f044208dc60480a917f60a3c6768ceb009a23d406c8cf70e0e2b6454382b51c8d01362be8fe9009902a64c7828f104e1144543860f01330084600404f931e094404c8c0b024a013c0cb8c008133094405480990516004204cc2510c12010c6908809013102a63048043131e06540cb8c011a4203b404ccbe315b2285c5cd857f131e18e4154878917f609f401b8ddd19223022027c28d024a0042026c6ed0f5d012e15483e480930414025877b0092039430288450c0e001c312882d0f2e207c222818f107d01263e2804b0ef6012408286a9108a01343f586091d5a188429988511016092c01b805d058d0136082804b0ef63e843f5404b809a1fd436d80ad00960264087404d903e1b64025804f0f0e20d2024c84b020a02b416a80150062012c02487590eba1df434580e50c4a17743028023108a01344088eb51069013621a81051a42156c4058447103d012608280ad05aa00540278049009a042c2ba85610bb603943bd86b501521f4a085c10b108a046c4288105015a0b5400a84db0a6e0fdc0828031009e01340eb81d91c85046e4288105015a0b5400a810b108a012c027804d023a176c2f080e50ef61b641cd8037023636842c784810abe15e43e6411d82162114027804d0ac6163c08dc105015a0b5400a85370f59042e027804d09ae15842bc87d2815b02b40858850815b1f1401b80ad023604140258835107e11cc416411b820a00dc354884509b614dc41f8eaf1016350c22d83590b4a034c0d3410b8ffa0414056810b01ca323c31186210a46211408280310a42010c10880630f6e10ec3d9410b820a16d405686070c0a) (ReplayFast.packedGroup 6 0x1c429082791346024202fc189132d015605b8d19017e01cc015877b0e420a04003804900aa017c0c489831b42027205bc953132e00dc4d280b70152267205bc60500561e041668007124601c406d89a08163120c18a8da0813318244de406b80d600fa048c317002d01a621c804c804309440108c2080c3191c024c013001d00a614280f91061005e2c284dd00c1003e02480b709ba18ec30e8017001e13b4014809f05ca013406e840f05b6186c2fe824902260602014c049002e003c05b8043009a01a401489e5018a18843c082cd0ef61ad427680df12a601de13480248053013402180b70092005c007806909da00a404a83d70c1218342278a90805301340218049001e01a44918237044e00a434787851f4226f2034c2371f22269431087810d7e011c014c4ed03fe06f2007c049002e02dc31d80430b2a003c25380290c421e1434d806900ee2cd48068a2c80ef013402180b70092005c00784dd095e165425380690c7600a431081fb00ee02542e0840480ef1e04166877b0d6a01344f284dd095e00941e8821280d3254c31d802900e1012605b804d0a4214cc297800f1349005e00b804d009213b43598180809301a40264019a01a26ba00bc0b70c7609240148043009a02c400b8047003218843bd87810ef21e1435a87210d7e0b34394869b009209a416c8071037a06e405c809117b62a6c22381b704ae307c04c8bf500ee0c6a05cca0d137a221c0cb825714460264509829700ef0cf42124071934a025449140498c3a05f408040299dea026430640198cfa254c4f28b350ef61e0435a82cd0f62009200bc38f016e010c30e804d0b6a006c04f80371dea0124310877b0f021de43c1803f0e421afc33386d10d1a00644a98a4d162622e45968b2907a63234060819715aa0c3c18581bb067a141c2f184d9002d00666d0804d0092010c13486370dba3bd431087850d361dec39080b70a9a032c1e98c8d061e0c2c00c807710d6265c4ce87c1127203043a48029056e0ae41e58d2d00e2077412084d90332064a00ccef50c421e1434d87830d1a1e0435f89bd0fa2288c4918887143a12f474e874900522f3c10e80188163010c02680b10172029429b803701661e1434d80c9191615fc1e78a1c817302c4021804d0172011429b803704d238f418280c901960c3464540cb808609a44bf80771419032658283cf165102e605880b70c76010c30e804d0a96026430680b9160a0f4459a40b98c421dec39080c901722f6a064c095051102e65168bb1055a02e2058c0b70b0a137431d8043009a16540078ad70eb608dc0528047104a180c67e858f08c62f6c59a8a2d153602c42238c54818b182452640a38b0a347c051406180c2035a05dc3d1009900f606e803c815715142c482f31a420c842f684dd057a072c0b540a38d4e3efa026c0bb01560134329828f08da18b43078b72809b004c0218afb009a02ac0df802f01462df46d08b5513e218043dc8c50809b2dac16a80c5015606fc464802f01d62df44f880f1009a0a3c67540c596e602ee279801312ca297c0cb8013021602ae05580431e7102de0218013002902ae0098b7f0156115a012c43f004a0d1a057c531012902ae0218afb16fe259400980ab16fa00dc007853700ee27c2007c0130086070400740ab92ca14c400989f114be182404a4049888e0122050c0c51d362ee2006c00d088a2012035c6370916153a034c6b301fd003e01b800f035602ac0358069016e003c51189bd022a32c2034c06b001e00dc017858900d2192c05580af035602ec0508e371446065c4de40bb806e02de1568076815f10d45dd8af301a21e92035c0690c9600dc4b280af08921104223898300d62f42057c99d12ca003c00a85950612137401b8f270ef61c844cb83cf12e212bc7f340ab801e06ac01b800f12a62cb45948afb149a14ac65881970892045471b40a18a5614cc4f4406980d2137464e8589015501de77a822100ee4084354407796e630442248d2c80d300bc0078015166e00dc0348601005e006c00780151832269c4858a2f0196309a034c589001e0054794802f17ba00bc00780151842006c0c2803707ce27fc46a82cb0e3e02bc1f88d1d198a13e4689402f8a86194403480771866141401790190b1202dc05040699866141401786510a8600dc05d8d5d078e01a40b084c0817730cc28286510a8616240ec8bbf016f0ea42e640a1805e19442a180370b12210a034c333005f00bc2a1813a805f30cc05b86510a86141408b858901423ca471a8c4900d200bc4b2828f036901a62a180b70ca204242828117014238d46248037045a01a4017822d0462208c254810e816f150c2c486510bad02ce015812e815f080c1c040ab9e12175a052c2770afe0292054c0a900250176015877b0bfe171c2a7402b8056001c07286070c4a0174209860517de02a6140806e80bb001c312802b00460394302860717de017400940a58afa2ec2015c797005501262248bd08057001c312843501ca181430e802b1776034c3e140198092006200bc049002d01c60248f5a80df01bc038853b02d101c629d861719a101be18b805508fe185c26d834b032213bc037867080ab015426d853b100e39cc03881690a7613bc0528e77078a0b4a052c53b066a13cc79e87011dd6091c29d8d0b187a117c12880a5016e))) (q (q (ReplayFast.packedGroup 6 0x9401b808b08e22d240098043013e00f40308071059601547178e85032e018c015407f8b6a01ca03dc14b17dd01e61458002803b00741ea802280ef0f5400e4073800e15f40124071805e00a2026c3430099019e1a2804c80cb0d34026406386520132004c5450011018605181aa80bf00bc0754021805e006a001c0030041016e0018a2680ab000c6104053800608ca028c0030e7101260018214808f000c188403d80061c7a01ac00318a500c6001816c805b000c602402b80062a02014c003134d009e0018b36804b000c614402380062eca00fc00315d900760018c188033000c54e401580062f72007c003121500360018c26800f28bc001c003001a00540038139048a0bac2654007800601840038003001a00541ff800f05522b7c00c83d515810066001800d055218740468aea801f1874001800d011a28b4001800d002a0ffc03240078006003400a83ff1b421874046800f003202cc3c082cd0ef61ad40038055003a00941ed80a504cd007600c861d00060034046800f000e3bd405281730e69006630e8003001a005404683ff001e01542958531041a0694294806307e62b8c5e98c0f0afe123c31c82a9004d0056001817d001a000c30e8101000e000c02f800f001a3bd402480610122368413c85c7014a1ec439a400799ee000e00680150092007c13e8007010200a400e8019001e000c2c284dd0c7606740718023046e3e64033802b0ef61c8402a8269008e28045098253141a32443da839518d5001e014800f00060064006858509ba038c011802b0f020b343bd86b5000e01dc02a4029803a0064006800f0006161426e801501c6007c0118237009209f4015877d0bfe1b0c14c84c7008e026200fc00f001a000c00c858509ba038c00f80239a32001403c80870051007e00a800300a2007600c801501490066001805d0091005e00e829e802b00540558048802b00541b28048802b0034024803d000600ac3bd86d90efa001c31d85ff1b4200fc31b84dd05d206741b68015002e0eb406680a0802f28740638a12802b23fc06388ee8007003c77a8049001a015400a8003152a225c52689bd0a561aa411080950ef61e1454d86b50d3602ac1128018800700540078ef5001a01540018037008e005c5968a23015e307a00bc52b032e40443544003802a09a4007800d03563bd402483350a9a01540588465002e14ac0cb86a900021e0412686bf037206ec02380930b6a02ac2a2806719a6371c00187350cee07841cb84b4802f09a40078055165a288c3e182c0802b00342c28049002a002c338401583120034024800f00aa17fc058800b0516007c14f801100f6029401f80b30c6e1dec3be8015032e225c5488fe91379005602d8c1e801f00342c280491a42023c00b8ca6801b0054039800d002a003c0bd85d4801b003401a802d001e012440480231a4236847668bc30185003e31a8035001a003c2ba8049006220240114031806a00c401680491a42014c6d086dd0552019650083d51439014e56f83d707aa01346908ac0801f18d4029800d005a3684018800f1f22026a007c03509b60034016800f05e614dc5e180651a86347c07640659b4200c401186dc80a700d4006802d1b4200c40248809004618943bd872100a60aa45168a0d00fe284a029caeb159601fc5684035801a00b46d0801500623b3401a805300ca09b40544053806a0034016801500aa3bd403280711452014c51640719d9a3bd46d0803100e22ba4154809b975a1cd2038cef51b4215e4029826705522baa032c00f00e20e9c17940359d9a00340168da1002a00c402a81ab006a003c2a2850d03aa027404d80b70af2099c1548a43032e019470a81df1b8d02de6d08ecd1dea2ba401882a90bd1026e7668031145236844e78a010aee099c26b80b30ef21b443bd8757007e026c149850f137902765118ecd1b4200c404e80a99076099a04ec3770da900d67668da1006217fc059877b13f6153c01a8adf0552287201acef5107600d4029813f145100d661282f115d60afc01a405b94460eb44814053813a0bba006ccf7002a3b3468c80bf005a014c015877b0e4236842ff82ab0a9e00344028c8d007d014e00a804900160a7a00ac049002a00ac3bd802d0bfe014c02d803d015636847668269175a153a02dc053005a016c024801500bb056414f405b802a27ec028c2691c7a0172016c03700b616345d680491a420c8476b805103120054023802b005a1dec35a8207016e2cd204cc28119d900b65148a2d005a288a02dc03f006e016c01580990ef628a45008a2d0eae0dbc65b80a91445016e02d81830029026601b809905522bac04c82ad00aa016c1118183016f2cc401680a91659026602d8bc300ba01846ee405b978600fc15587e100ba00fc3f082ab17863b3401b803100aa016c2ff87350c123e4444b832f14d5016e04c805b0e6902762c8827a80ab0154232804880ab251404e886b00aa0aa44914055863201542628da112fe248c22280270af215f42bf89a1134a12144b8409d826a06a402a8319013a26944bf8445026a13146d08027009202ac05e409d92fe0154222809d0b6a13146d0802704de348402440278dba009c0fa409d933a015430285230f4e15f449140718156003a02fc0150c3a023202ac05500be005402484dd132e00dc4a989390c12) (ReplayFast.packedGroup 5 0x366c2d88beb04720f1c73184c91cc100462378002801f000c00284f3035a00040048de108de000c044815d05a1001e000803b19b210643c54005807e000c04380830012002c25f800f002600547318011000e184400240118022004e001801300120d3c35982cb002f35dc0268e5c800f001c0cb807a801f000c00786110106021c00584bf000b117400b80d90009005e001800b1e261e42007c083010e002c25f8009001e398c00ac2cb0027040c00140098006040c004400f9d2e2a42004c0030012004c1a780030012090c1598613001609d467b87911ea9003600181f1002500260018fed001a0024307805f0a72136c6aa8d1f0a290026001802f046e3fb400680150012003c0d58001036213b40328e48802b000c0178547069e08dc007c1ab1aa90036001806d203a00bc7f6800b04621acc39b8547001a11bc11b901b035610dc00080751cf50036001860f080619241f74009800600bc7f682371f5600246b9400b80060054001800d0016003c22a901b00da11b4228901d0c1e01a40c38e6e801b000c007800b08da005c35982cb0019005e00180158a8e30ea007c0a7000500366bb8e6100ce3972005c827000500261118864800f262c2548996800b0e2c2144003800611940028037006207940014005800607940018465004602ec0124003801206240148003000a149c02a80090086348400e40058006002402180051a42008c0c48076800b001400c802900f20022002c0070b1e002413f8d190086000c2da806f008e161426e825b01c600141078830800f000c00a86010052001c00d80510096007a001c029004a003400780210016006400486590042049c021800306f61a92005c0210016000c00c400b8016002432c8021024e010c1bd875f0a7e005c0bd8163073205e41c680351c0a38ec71c8479007d0086004805d0085002e00480430016116c2a28040801f0624004400d851600260068025002a00840078027055e0024028871d0dda3394014402199ee007c01380ad059600f40068009009208dc170401b820a0052006c037000e0034016802700a636840048015005218042a78f50801b009c0068053002a1804003800905f6006c007806b0dd9006e8068028801b00340148007001e008c00a8601004e088402887e6801b00a40048023004e001c00a849304421804003805100a6003401a8eba801300242bf800680130024011400d89ba006c0bf8bbf159a1b8412d400980e600240558043002600fc013800f003203a400f4009801201cc1be8045074e12c2004c07f00c20034080805b00420024684400d805600342bc800680c300dc012402b80fe)) (q (ReplayFast.packedGroup 3 0x89c11d8e46800300440028013035a000400780031ede116478980090476016407e810700723c62008c013133a001e003800f88ce00243598016800f000c00284f3035a000400480071e263dbc0078f1b18563782007c003000e3c4c16584f3000e003c00281ad000200246f0400f800632943218f6f08b23c4c3088415000a06b400080330012097c2d8808504720f147308e5f1cc6391c69184c9012e07cc05a81510266382a003c00309e60014004800f002202246cd80070b6208e41e38174800f004400780030112001427981ad000200240058de10b5201f4003400f800613cc007846f00060014004800b0112) (q (ReplayFast.packedGroup 1 0x2fbc008800f000a0024005801700da11bc730823b086e391c589822717a5005e001804f001d002e0018013000e0044002800f009e002c60780091642) (ReplayFast.packedGroup 0 0x1828f001a0054001800f00ae000c00980070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31137 : (runProg 6 (evenMask 217) (s31137,get4 s31137 0) p31137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h40 h63 h64 h69 h76 h80 h82 h84 h90 h93 h94 h99 h104 h109 h114 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u81 := (R u114 (R u90 (R u82 Z899 82) 90) 114)
  have u86 := (R u114 (R u90 (R u82 Z908 82) 90) 114)
  have u66 := (R u114 (R u90 (R u82 Z910 82) 90) 114)
  have u26 := (R u90 Z1288 90)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s31137 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4478,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z1148 7),(R (R (R Z5267 u63 63) u86 86) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2159,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2159,Z2159⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7288,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4933 u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5479,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2320,Z6124,Z2320,Z2320⟩,⟨Z3372,(R Z7767 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z5048,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u65 Z1695 65),Z5604,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2631,Z6532,Z2631,Z2631⟩,Z3647⟩,⟨⟨(R u80 Z799 80),(R (R Z5157 u84 84) u109 109),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1909,(R Z5709 u109 109),Z1909,Z1909⟩,⟨(R Z2795 u50 50),(R Z6846 u28 28),(R Z2795 u50 50),(R Z2795 u50 50)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4594,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1193,(R Z5304 u86 86),Z1193,Z1193⟩,⟨Z2207,(R (R Z5868 u63 63) u127 127),Z2207,Z2207⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7590 u28 28) u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4976 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1469,(R Z5510 u93 93),Z1469,Z1469⟩,⟨(R u126 Z2393 126),Z6224,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3424⟩,⟨⟨Z618,(R (R Z5071 u84 84) u86 86),Z618,Z618⟩,⟨(R u114 Z1750 114),Z5633,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2666,Z6600,Z2666,Z2666⟩,Z3708⟩,⟨⟨Z942,(R (R (R Z5189 u63 63) u84 84) u127 127),Z942,Z942⟩,⟨(R Z1971 u104 104),Z5736,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2855,Z6880,Z2855,Z2855⟩,Z4062⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4698,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u57 Z1250 57),(R Z5428 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2250,Z5968,Z2250,Z2250⟩,⟨(R (R u62 Z3194 62) u64 64),Z7654,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z447,(R Z4994 u109 109),Z447,Z447⟩,⟨(R Z1578 u63 63),(R (R (R Z5541 u63 63) u93 93) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2452 u127 127),Z6408,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3515⟩,⟨⟨(R u80 Z682 80),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u40 Z1824 40),Z5659,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2700,Z6708,Z2700,Z2700⟩,Z3754⟩,⟨⟨Z1025,(R (R Z5223 u86 86) u93 93),Z1025,Z1025⟩,⟨(R u7 Z1997 7),(R Z5763 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2905,(R Z6907 u28 28),Z2905,Z2905⟩,(R (R (R Z4185 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u86 86),(R Z4911 u84 84),(R (R (R Z294 u66 66) u69 69) u86 86),(R (R (R Z294 u66 66) u69 69) u86 86)⟩,⟨Z1369,Z5454,Z1369,Z1369⟩,⟨(R u76 Z2281 76),Z6032,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3318,(R Z7737 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z493,Z5017,Z493,Z493⟩,⟨(R u80 Z1638 80),(R Z5577 u93 93),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2544 121),Z6472,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3596⟩,⟨⟨(R u71 Z742 71),(R Z5135 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1864,(R Z5680 u109 109),Z1864,Z1864⟩,⟨Z2744,Z6753,Z2744,Z2744⟩,Z3811⟩,⟨⟨Z1092,(R Z5244 u86 86),Z1092,Z1092⟩,⟨(R u40 Z2054 40),(R Z5792 u109 109),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u57 Z2945 57),(R Z7145 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4510 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1163 71),(R Z5273 u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2177,Z2177⟩,⟨(R u57 Z3022 57),Z7342,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4953,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u76 Z1430 76),Z5489,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2356 62),Z6148,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3382,(R Z7780 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z5055 u63 63) u127 127),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1712,Z5610,Z1712,Z1712⟩,⟨Z2640,(R Z6560 u28 28),Z2640,Z2640⟩,Z3663⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5162 u84 84),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R (R Z1921 u69 69) u109 109),(R (R Z5716 u63 63) u127 127),(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6854,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4614,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1203,(R (R (R Z5309 u63 63) u86 86) u127 127),Z1203,Z1203⟩,⟨(R Z2236 u99 99),(R (R Z5872 u63 63) u127 127),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z3118 u122 122),(R Z7595 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u1 Z392 1),Z4981,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 Z1509 62),(R Z5514 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2402,Z6248,Z2402,Z2402⟩,Z3430⟩,⟨⟨Z625,(R Z5090 u84 84),Z625,Z625⟩,⟨Z1773,(R (R Z5637 u63 63) u127 127),Z1773,Z1773⟩,⟨Z2674,Z6628,Z2674,Z2674⟩,Z3716⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R Z5208 u86 86) u93 93),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1975,(R (R Z5746 u63 63) u127 127),Z1975,Z1975⟩,⟨(R Z2872 u127 127),Z6888,(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4711,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5434,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2259,Z5988,Z2259,Z2259⟩,⟨(R u126 Z3201 126),(R Z7689 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z5001 u63 63) u127 127),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1600 u93 93),(R Z5548 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u40 Z2459 40),Z6420,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3530⟩,⟨⟨(R Z703 u94 94),(R Z5117 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u40 Z1829 40),Z5663,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2709,Z6720,Z2709,Z2709⟩,Z3760⟩,⟨⟨Z1044,(R (R Z5231 u86 86) u93 93),Z1044,Z1044⟩,⟨(R (R Z2024 u99 99) u104 104),Z5769,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z2917,Z6990,Z2917,Z2917⟩,(R Z4195 u86 86)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4918 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1376,Z5461,Z1376,Z1376⟩,⟨Z2285,Z6057,Z2285,Z2285⟩,⟨Z3324,(R (R Z7741 u28 28) u99 99),Z3324,Z3324⟩⟩,⟨⟨Z519,Z5022,Z519,Z519⟩,⟨Z1650,(R (R (R Z5583 u63 63) u93 93) u127 127),Z1650,Z1650⟩,⟨(R u114 (R u82 Z2596 82) 114),Z6492,(R u114 (R u82 Z2596 82) 114),(R u114 (R u82 Z2596 82) 114)⟩,Z3613⟩,⟨⟨(R u71 Z749 71),(R Z5139 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1868 u99 99),Z5691,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2764,(R Z6772 u99 99),Z2764,Z2764⟩,Z3824⟩,⟨⟨Z1100,(R Z5253 u86 86),Z1100,Z1100⟩,⟨(R u57 Z2089 57),Z5800,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2954 121),Z7216,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4551 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1171 71),(R Z5282 u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2187 u122 122),(R (R Z5846 u63 63) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z3047 121),(R Z7568 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4957,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u76 Z1439 76),(R (R Z5493 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2364 62),Z6184,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3388,(R Z7801 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z5060 u84 84) u86 86),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1734,Z5615,Z1734,Z1734⟩,⟨Z2652,Z6572,Z2652,Z2652⟩,Z3675⟩,⟨⟨(R u1 Z830 1),(R Z5173 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u40 Z1925 40),Z5722,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2826,Z6861,Z2826,Z2826⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4642 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1217,(R Z5418 u93 93),Z1217,Z1217⟩,⟨(R Z2240 u99 99),Z5910,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z3123 u122 122),Z7603,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u65 Z422 65),Z4986,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1520 62),(R Z5519 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2425 u63 63),Z6264,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3452⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5095 u84 84),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1790,(R (R Z5649 u63 63) u127 127),Z1790,Z1790⟩,⟨Z2684,(R Z6648 u99 99),Z2684,Z2684⟩,Z3729⟩,⟨⟨Z976,(R Z5212 u86 86),Z976,Z976⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R Z5751 u63 63) u127 127),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R Z2876 u127 127),Z6892,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z4727 u63 63) u127 127),Z247,Z247⟩,⟨Z1341,Z5444,Z1341,Z1341⟩,⟨Z2270,(R Z6004 u99 99),Z2270,Z2270⟩,⟨(R u126 Z3301 126),(R Z7695 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z470 76),Z5008,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1604 u127 127),(R (R (R Z5558 u63 63) u93 93) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u80 Z2490 80),Z6440,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3572⟩,⟨⟨(R u7 Z720 7),(R Z5125 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1834,Z5669,Z1834,Z1834⟩,⟨Z2723,Z6727,Z2723,Z2723⟩,Z3789⟩,⟨⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R Z5235 u86 86),(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨(R u40 Z2042 40),(R (R Z5773 u63 63) u127 127),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R Z2927 u104 104),Z7012,(R Z2927 u104 104),(R Z2927 u104 104)⟩,(R (R (R Z4249 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4924 u86 86),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1387,Z5466,Z1387,Z1387⟩,⟨Z2289,Z6068,Z2289,Z2289⟩,⟨Z3337,(R (R Z7751 u28 28) u99 99),Z3337,Z3337⟩⟩,⟨⟨Z535,(R Z5029 u109 109),Z535,Z535⟩,⟨Z1659,Z5588,Z1659,Z1659⟩,⟨(R (R u114 Z2607 114) u122 122),Z6497,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3619⟩,⟨⟨(R u80 Z788 80),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1888,Z5700,Z1888,Z1888⟩,⟨Z2771,Z6814,Z2771,Z2771⟩,Z3830⟩,⟨⟨(R u7 Z1132 7),(R (R (R Z5257 u63 63) u86 86) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z5811,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2958 121),(R (R Z7250 u28 28) u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4411 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4578,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1177,(R Z5294 u86 86),Z1177,Z1177⟩,⟨Z2196,(R (R Z5852 u63 63) u127 127),Z2196,Z2196⟩,⟨(R u121 Z3060 121),(R Z7581 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4966 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1458,(R (R Z5505 u63 63) u127 127),Z1458,Z1458⟩,⟨(R u126 Z2386 126),Z6200,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3415,(R Z7828 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5064 u84 84) u86 86),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1743,(R (R Z5624 u63 63) u127 127),Z1743,Z1743⟩,⟨(R Z2662 u99 99),Z6588,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3691⟩,⟨⟨Z932,(R Z5183 u84 84),Z932,Z932⟩,⟨Z1949,(R Z5729 u109 109),Z1949,Z1949⟩,⟨(R Z2850 u63 63),(R Z6867 u99 99),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4662,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z5423 u93 93) u109 109),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2244,Z5942,Z2244,Z2244⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7646 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4990 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1559,(R Z5532 u93 93),Z1559,Z1559⟩,⟨(R (R Z2448 u109 109) u127 127),Z6284,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3503⟩,⟨⟨(R Z675 u16 16),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1820,Z5653,Z1820,Z1820⟩,⟨(R u114 Z2694 114),Z6672,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3737⟩,⟨⟨(R (R Z992 u18 18) u28 28),(R Z5217 u86 86),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R u7 Z1992 7),Z5758,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u40 Z2884 40),Z6897,(R u40 Z2884 40),(R u40 Z2884 40)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨Z269,(R (R Z4907 u84 84) u93 93),Z269,Z269⟩,⟨Z1359,Z5450,Z1359,Z1359⟩,⟨Z2276,Z6024,Z2276,Z2276⟩,⟨(R u126 Z3305 126),Z7727,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z5012,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u57 Z2522 57),(R Z6456 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3589⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5129 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1838,Z5676,Z1838,Z1838⟩,⟨Z2738,(R Z6738 u28 28),Z2738,Z2738⟩,Z3805⟩,⟨⟨Z1078,(R (R Z5239 u86 86) u109 109),Z1078,Z1078⟩,⟨(R u40 Z2048 40),(R (R Z5785 u63 63) u127 127),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u57 Z2938 57),Z7105,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4327⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4928 u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1391,(R (R Z5472 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2310,Z6092,Z2310,Z2310⟩,⟨Z3353,(R Z7763 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z575 76),Z5038,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u1 Z1674 1),Z5596,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2623,Z6512,Z2623,Z2623⟩,Z3641⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5152 u84 84),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1897,(R (R Z5704 u63 63) u127 127),Z1897,Z1897⟩,⟨(R u62 Z2781 62),(R Z6840 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3858⟩,⟨⟨(R u7 Z1141 7),(R Z5261 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,(R Z5819 u109 109),Z2136,Z2136⟩,⟨(R u121 Z2962 121),(R Z7256 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4442⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4486,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1149 7),(R Z5268 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2162,(R Z5832 u109 109),Z2162,Z2162⟩,⟨Z3018,(R Z7322 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z330 71),(R Z4934 u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1424 90),(R (R Z5480 u63 63) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2348,Z6128,Z2348,Z2348⟩,⟨Z3373,(R Z7768 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5050 u63 63) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1703 65),Z5605,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R Z6536 u28 28),Z2632,Z2632⟩,Z3649⟩,⟨⟨(R u80 Z800 80),(R Z5158 u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1918 u109 109),Z5710,(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨(R u126 Z2800 126),(R Z6847 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4602,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1195,(R (R (R Z5306 u63 63) u86 86) u127 127),Z1195,Z1195⟩,⟨Z2210,Z5869,Z2210,Z2210⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7591 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1470,(R Z5511 u93 93),Z1470,Z1470⟩,⟨(R u126 Z2394 126),Z6228,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3425⟩,⟨⟨Z620,(R (R (R (R Z5072 u63 63) u84 84) u86 86) u127 127),Z620,Z620⟩,⟨(R u114 Z1752 114),Z5634,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2671,(R Z6604 u99 99),Z2671,Z2671⟩,Z3710⟩,⟨⟨Z943,(R Z5190 u84 84),Z943,Z943⟩,⟨(R Z1972 u104 104),(R (R Z5737 u63 63) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2857,Z6881,Z2857,Z2857⟩,(R Z4066 u93 93)⟩⟩,⟨⟨⟨Z164,Z4702,Z164,Z164⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2253,Z5980,Z2253,Z2253⟩,⟨(R u126 Z3195 126),Z7676,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z458,Z4995,Z458,Z458⟩,⟨(R Z1579 u63 63),(R Z5542 u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6412 u28 28),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3519⟩,⟨⟨Z683,(R (R Z5111 u84 84) u93 93),Z683,Z683⟩,⟨(R u40 Z1825 40),Z5660,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u114 Z2703 114),Z6712,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3756⟩,⟨⟨Z1028,(R (R Z5224 u86 86) u93 93),Z1028,Z1028⟩,⟨(R u71 Z2018 71),(R Z5764 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2909,Z6960,Z2909,Z2909⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z4913 u84 84) u109 109),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1372,Z5455,Z1372,Z1372⟩,⟨Z2282,Z6040,Z2282,Z2282⟩,⟨Z3319,(R Z7738 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z514 u12 12),Z5018,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u80 Z1640 80),(R Z5578 u93 93),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2547 121),Z6480,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3609⟩,⟨⟨(R u71 Z745 71),(R Z5136 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z5683 u109 109),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2745,(R Z6754 u28 28),Z2745,Z2745⟩,Z3818⟩,⟨⟨(R Z1097 u18 18),(R Z5245 u86 86),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u40 Z2055 40),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u57 Z2946 57),(R Z7154 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4511 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1165 71),(R Z5274 u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2183 u122 122),(R (R (R Z5837 u63 63) u109 109) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3032 57),(R Z7353 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z334,Z4954,Z334,Z334⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5490,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u62 Z2358 62),Z6160,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3384,Z7791,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z5056 u63 63) u127 127),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1714,Z5612,Z1714,Z1714⟩,⟨Z2643,(R Z6564 u28 28),Z2643,Z2643⟩,Z3665⟩,⟨⟨(R u80 Z808 80),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z5717 u109 109),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R u126 Z2812 126),(R Z6856 u99 99),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4618 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1205,(R Z5310 u86 86),Z1205,Z1205⟩,⟨(R Z2237 u99 99),Z5890,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R Z3119 u122 122),(R Z7596 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z398 1),Z4982,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1510 62),(R Z5516 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2408,Z6252,Z2408,Z2408⟩,Z3441⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z5092 u84 84),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1779,Z5643,Z1779,Z1779⟩,⟨Z2675,(R Z6632 u99 99),Z2675,Z2675⟩,Z3719⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z5209 u86 86),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z1976 u104 104),Z5747,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2873 u127 127),Z6889,(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R (R Z4135 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4719 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5436,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R Z2264 u12 12),(R Z5992 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3202 126),(R (R Z7690 u28 28) u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z5002,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5550 u63 63) u93 93) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6424 u99 99),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3531⟩,⟨⟨Z705,(R Z5118 u84 84),Z705,Z705⟩,⟨(R u40 Z1830 40),(R Z5664 u109 109),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2717 u84 84),Z6723,(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3762⟩,⟨⟨Z1047,(R (R Z5232 u86 86) u93 93),Z1047,Z1047⟩,⟨(R u40 Z2035 40),Z5770,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2922,(R Z6993 u28 28),Z2922,Z2922⟩,(R Z4214 u86 86)⟩⟩,⟨⟨⟨(R u7 Z311 7),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1381,(R (R Z5463 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u76 Z2286 76),Z6059,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3326,(R Z7742 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z522 76),Z5025,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u80 Z1651 80),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u114 (R u82 Z2599 82) 114),(R Z6493 u28 28),(R u114 (R u82 Z2599 82) 114),(R u114 (R u82 Z2599 82) 114)⟩,Z3614⟩,⟨⟨(R u71 Z751 71),(R Z5141 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1869 u99 99) u104 104),(R (R Z5692 u63 63) u127 127),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2766,Z6775,Z2766,Z2766⟩,Z3825⟩,⟨⟨(R Z1101 u18 18),(R Z5254 u86 86),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u57 Z2095 57),(R (R Z5801 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),(R Z7217 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4367 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4554,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1172 71),(R (R (R Z5284 u63 63) u86 86) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2188 u122 122),Z5847,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z3048 121),Z7572,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4958 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1449,Z5500,Z1449,Z1449⟩,⟨(R u62 Z2365 62),Z6188,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3390,Z7804,Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z5061 u84 84) u86 86),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R Z1735 u50 50),(R (R Z5616 u63 63) u127 127),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2657,(R Z6573 u99 99),Z2657,Z2657⟩,Z3677⟩,⟨⟨(R Z833 u18 18),(R Z5174 u84 84),(R Z833 u18 18),(R Z833 u18 18)⟩,⟨(R u40 Z1928 40),(R (R Z5724 u63 63) u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2832,(R Z6863 u99 99),Z2832,Z2832⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1228,(R Z5420 u93 93),Z1228,Z1228⟩,⟨(R Z2241 u99 99),(R Z5914 u28 28),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3124,(R Z7616 u99 99),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z424 65),Z4987,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1553,Z1553⟩,⟨(R Z2426 u63 63),(R Z6268 u99 99),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3479⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R Z5097 u84 84),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z1791,Z5650,Z1791,Z1791⟩,⟨Z2686,(R Z6652 u99 99),Z2686,Z2686⟩,Z3732⟩,⟨⟨Z977,(R Z5213 u86 86),Z977,Z977⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z5752 u63 63) u127 127),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R Z2877 u127 127),Z6893,(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨Z263,(R (R Z4730 u63 63) u127 127),Z263,Z263⟩,⟨Z1352,Z5445,Z1352,Z1352⟩,⟨(R u76 Z2272 76),Z6008,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3302 126),(R Z7696 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u90 Z472 90),Z5009,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5559 u93 93) u109 109),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u80 Z2493 80),Z6443,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3574⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u40 Z1835 40),Z5670,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2726,Z6729,Z2726,Z2726⟩,Z3795⟩,⟨⟨(R (R (R Z1073 u69 69) u86 86) u93 93),(R Z5236 u86 86),(R (R (R Z1073 u69 69) u86 86) u93 93),(R (R (R Z1073 u69 69) u86 86) u93 93)⟩,⟨(R u40 Z2043 40),Z5780,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R Z2928 u104 104),Z7032,(R Z2928 u104 104),(R Z2928 u104 104)⟩,(R (R (R Z4251 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4925 u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1388,Z5468,Z1388,Z1388⟩,⟨Z2299,(R Z6076 u99 99),Z2299,Z2299⟩,⟨Z3339,(R (R Z7752 u28 28) u99 99),Z3339,Z3339⟩⟩,⟨⟨Z545,(R Z5032 u109 109),Z545,Z545⟩,⟨(R u1 Z1663 1),Z5589,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6500,Z2613,Z2613⟩,Z3620⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5148 u84 84),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1893,(R (R Z5701 u63 63) u127 127),Z1893,Z1893⟩,⟨Z2772,(R Z6829 u28 28),Z2772,Z2772⟩,Z3833⟩,⟨⟨(R u7 Z1135 7),(R Z5258 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),(R (R Z5813 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2959 121),(R Z7253 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R (R Z4418 u63 63) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4582,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1182,(R Z5295 u86 86),Z1182,Z1182⟩,⟨Z2198,Z5863,Z2198,Z2198⟩,⟨(R Z3069 u127 127),Z7584,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4969 u93 93),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1459,(R (R Z5507 u63 63) u127 127),Z1459,Z1459⟩,⟨(R u126 Z2388 126),Z6204,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3417,(R Z7830 u99 99),Z3417,Z3417⟩⟩,⟨⟨Z599,(R (R Z5068 u84 84) u86 86),Z599,Z599⟩,⟨(R u114 Z1744 114),(R Z5625 u109 109),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2663 u99 99),Z6592,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3694⟩,⟨⟨Z938,(R Z5184 u84 84),Z938,Z938⟩,⟨Z1955,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1955,Z1955⟩,⟨(R Z2851 u63 63),Z6870,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4666,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1233 u84 84),(R Z5424 u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2245,Z5956,Z2245,Z2245⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7649 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4991,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1564,(R (R Z5534 u93 93) u109 109),Z1564,Z1564⟩,⟨(R Z2449 u109 109),Z6288,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3505⟩,⟨⟨(R Z676 u16 16),(R (R Z5102 u84 84) u93 93),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1821,Z5654,Z1821,Z1821⟩,⟨(R u114 Z2695 114),Z6692,(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3738⟩,⟨⟨(R (R Z994 u18 18) u28 28),(R Z5219 u86 86),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R u7 Z1993 7),Z5759,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u40 Z2888 40),Z6898,(R u40 Z2888 40),(R u40 Z2888 40)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨Z270,(R Z4908 u84 84),Z270,Z270⟩,⟨(R Z1363 u28 28),Z5451,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2277 76),Z6028,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u126 Z3306 126),Z7728,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z5013 u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5568 u93 93),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6460,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3591⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5130 u84 84) u109 109),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1858,Z5677,Z1858,Z1858⟩,⟨Z2740,(R Z6741 u99 99),Z2740,Z2740⟩,Z3806⟩,⟨⟨Z1079,(R Z5240 u86 86),Z1079,Z1079⟩,⟨(R u40 Z2050 40),(R (R Z5787 u63 63) u127 127),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u57 Z2939 57),Z7126,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4330⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z4929 u86 86) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1392,(R Z5473 u109 109),Z1392,Z1392⟩,⟨Z2313,Z6100,Z2313,Z2313⟩,⟨Z3355,(R Z7764 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z576 76),Z5039,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u1 Z1675 1),(R (R Z5597 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2625,Z6524,Z2625,Z2625⟩,Z3642⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5153 u84 84),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1898,Z5705,Z1898,Z1898⟩,⟨(R u62 Z2786 62),(R (R Z6841 u28 28) u99 99),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3859⟩,⟨⟨(R u7 Z1143 7),(R Z5264 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2149,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2149,Z2149⟩,⟨(R u121 Z2963 121),(R Z7258 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4466 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4494,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1158 71),(R (R Z5269 u86 86) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,(R Z5833 u109 109),Z2164,Z2164⟩,⟨(R u57 Z3020 57),(R Z7333 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4935 u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u76 Z1426 76),(R Z5481 u109 109),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 Z2351 62),Z6136,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3375,(R Z7778 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z582 76),Z5051,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u65 Z1704 65),(R (R Z5607 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2635,(R (R Z6544 u28 28) u99 99),Z2635,Z2635⟩,Z3651⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5160 u84 84),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R (R Z1919 u69 69) u109 109),Z5713,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u126 (R u114 Z2803 114) 126),(R Z6849 u99 99),(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4603,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1197,(R Z5307 u86 86),Z1197,Z1197⟩,⟨Z2213,(R (R Z5870 u63 63) u127 127),Z2213,Z2213⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7593 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z387,Z4979,Z387,Z387⟩,⟨Z1472,(R Z5512 u93 93),Z1472,Z1472⟩,⟨(R Z2396 u109 109),Z6232,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3427⟩,⟨⟨Z621,(R (R Z5088 u84 84) u93 93),Z621,Z621⟩,⟨(R u114 Z1755 114),Z5635,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2672,Z6616,Z2672,Z2672⟩,Z3712⟩,⟨⟨Z961,(R (R (R Z5191 u63 63) u84 84) u127 127),Z961,Z961⟩,⟨(R Z1973 u104 104),Z5743,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2858,Z6884,Z2858,Z2858⟩,Z4078⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4707 u63 63) u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5431,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2254,Z5984,Z2254,Z2254⟩,⟨(R u126 Z3197 126),Z7683,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4999,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1584,(R (R Z5543 u93 93) u109 109),Z1584,Z1584⟩,⟨Z2454,Z6413,Z2454,Z2454⟩,Z3524⟩,⟨⟨(R u80 Z689 80),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1827,Z5661,Z1827,Z1827⟩,⟨(R u114 Z2704 114),Z6713,(R u114 Z2704 114),(R u114 Z2704 114)⟩,Z3757⟩,⟨⟨Z1032,(R (R Z5228 u86 86) u93 93),Z1032,Z1032⟩,⟨(R u71 Z2019 71),(R Z5765 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2911,(R Z6961 u28 28),Z2911,Z2911⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R Z4914 u84 84),(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨Z1373,(R Z5456 u109 109),Z1373,Z1373⟩,⟨(R u76 Z2283 76),Z6052,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3322,(R Z7739 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5020 u63 63) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u80 Z1642 80),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 Z2550 121),Z6484,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3610⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R (R Z5686 u63 63) u109 109) u127 127),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2757,(R Z6757 u99 99),Z2757,Z2757⟩,Z3821⟩,⟨⟨(R Z1098 u18 18),(R (R (R Z5246 u63 63) u86 86) u127 127),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2083,Z5798,Z2083,Z2083⟩,⟨(R u57 Z2947 57),Z7168,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4514,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1167 71),(R (R (R Z5276 u63 63) u86 86) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2185 u122 122),Z5843,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3033 57),(R Z7360 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4955,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1433 90),Z5491,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2360 62),Z6168,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3385,Z7792,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5058 u84 84) u86 86),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1723,Z5613,Z1723,Z1723⟩,⟨Z2644,(R Z6565 u28 28),Z2644,Z2644⟩,Z3671⟩,⟨⟨(R u1 Z823 1),(R (R Z5169 u84 84) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1923 u69 69) u109 109),Z5718,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6857,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,Z3874⟩⟩,⟨⟨⟨Z88,(R (R Z4619 u63 63) u127 127),Z88,Z88⟩,⟨Z1206,(R (R (R Z5311 u63 63) u86 86) u127 127),Z1206,Z1206⟩,⟨Z2238,Z5902,Z2238,Z2238⟩,⟨(R Z3120 u122 122),(R Z7598 u99 99),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4983 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1515 62),(R Z5517 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2422 u63 63),(R Z6256 u28 28),(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3443⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z5093 u84 84),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1787,(R (R Z5646 u63 63) u127 127),Z1787,Z1787⟩,⟨Z2676,(R Z6640 u99 99),Z2676,Z2676⟩,Z3725⟩,⟨⟨(R Z968 u84 84),(R Z5210 u86 86),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1977,Z5748,Z1977,Z1977⟩,⟨Z2874,Z6890,Z2874,Z2874⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4722,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5442 u63 63) u127 127),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R Z2267 u12 12),Z5996,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3207 126),(R Z7693 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z467 76),Z5003,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5551 u93 93) u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u80 Z2484 80),Z6428,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3545⟩,⟨⟨(R u7 Z716 7),(R Z5120 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u40 Z1831 40),Z5665,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2719,(R Z6724 u99 99),Z2719,Z2719⟩,Z3763⟩,⟨⟨Z1049,(R (R Z5233 u86 86) u93 93),Z1049,Z1049⟩,⟨(R u40 Z2038 40),Z5771,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2925 u104 104),(R Z6995 u28 28),(R Z2925 u104 104),(R Z2925 u104 104)⟩,(R (R Z4223 u86 86) u109 109)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4922 u86 86),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1384,Z5464,Z1384,Z1384⟩,⟨(R u76 Z2287 76),Z6060,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3328,(R Z7744 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z523 76),Z5026,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u80 Z1652 80),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u114 (R u82 Z2602 82) 114),(R Z6495 u28 28),(R u114 (R u82 Z2602 82) 114),(R u114 (R u82 Z2602 82) 114)⟩,Z3615⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5144 u84 84),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1871,Z5698,Z1871,Z1871⟩,⟨Z2767,Z6807,Z2767,Z2767⟩,Z3827⟩,⟨⟨(R Z1102 u18 18),(R Z5255 u86 86),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u121 Z2112 121),Z5808,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2956 121),Z7232,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4382 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4562,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1174 71),(R (R Z5285 u86 86) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,(R (R Z5849 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u121 Z3058 121),Z7576,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4959,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1450,(R (R Z5502 u63 63) u127 127),Z1450,Z1450⟩,⟨(R u62 Z2367 62),Z6192,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3412,Z7813,Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R Z5062 u84 84) u86 86),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1740,Z5618,Z1740,Z1740⟩,⟨(R Z2660 u99 99),(R Z6576 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3689⟩,⟨⟨Z917,(R Z5175 u84 84),Z917,Z917⟩,⟨(R u40 Z1937 40),(R Z5725 u109 109),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2848,(R Z6865 u99 99),Z2848,Z2848⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z5421 u93 93),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2242,Z5918,Z2242,Z2242⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7627,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4988,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1554,(R (R Z5524 u93 93) u109 109),Z1554,Z1554⟩,⟨(R Z2427 u63 63),Z6272,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3498⟩,⟨⟨Z652,(R Z5098 u84 84),Z652,Z652⟩,⟨Z1818,(R (R Z5651 u63 63) u127 127),Z1818,Z1818⟩,⟨(R Z2689 u50 50),Z6664,(R Z2689 u50 50),(R Z2689 u50 50)⟩,Z3733⟩,⟨⟨Z980,(R (R Z5214 u86 86) u109 109),Z980,Z980⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5754,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2878,(R Z6894 u99 99),Z2878,Z2878⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨Z267,(R (R Z4731 u63 63) u127 127),Z267,Z267⟩,⟨Z1355,(R Z5446 u109 109),Z1355,Z1355⟩,⟨Z2274,Z6016,Z2274,Z2274⟩,⟨(R u126 Z3303 126),Z7703,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z473,Z5010,Z473,Z473⟩,⟨Z1606,(R (R Z5562 u93 93) u109 109),Z1606,Z1606⟩,⟨(R Z2501 u104 104),Z6448,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3575⟩,⟨⟨(R u7 Z723 7),(R Z5127 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u40 Z1836 40),(R (R Z5671 u63 63) u127 127),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2732,Z6735,Z2732,Z2732⟩,Z3801⟩,⟨⟨(R (R (R (R Z1074 u69 69) u81 81) u86 86) u93 93),(R Z5237 u86 86),(R (R (R (R Z1074 u69 69) u81 81) u86 86) u93 93),(R (R (R (R Z1074 u69 69) u81 81) u86 86) u93 93)⟩,⟨(R u40 Z2044 40),(R (R Z5782 u63 63) u127 127),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R Z2929 u104 104),Z7096,(R Z2929 u104 104),(R Z2929 u104 104)⟩,Z4319⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4926 u86 86),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1389,Z5470,Z1389,Z1389⟩,⟨Z2304,Z6080,Z2304,Z2304⟩,⟨Z3351,(R (R Z7753 u28 28) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u1 Z1666 1),Z5591,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,Z6504,Z2619,Z2619⟩,Z3632⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z5149 u84 84) u109 109),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1894,Z5702,Z1894,Z1894⟩,⟨(R u62 Z2774 62),Z6835,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3835⟩,⟨⟨(R u7 Z1137 7),(R Z5259 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),(R (R Z5815 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2960 121),(R Z7254 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R (R Z4419 u63 63) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4586 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1187,(R (R (R Z5297 u63 63) u86 86) u127 127),Z1187,Z1187⟩,⟨Z2200,(R (R Z5865 u63 63) u127 127),Z2200,Z2200⟩,⟨Z3071,(R Z7588 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z363 71),(R Z4972 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1461,(R (R Z5508 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u126 Z2390 126),(R Z6208 u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3420⟩,⟨⟨Z609,(R (R Z5069 u84 84) u86 86),Z609,Z609⟩,⟨(R u114 Z1746 114),(R Z5628 u109 109),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R Z2664 u99 99),Z6593,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3696⟩,⟨⟨Z940,(R (R (R Z5186 u63 63) u84 84) u127 127),Z940,Z940⟩,⟨Z1957,Z5734,Z1957,Z1957⟩,⟨Z2852,Z6878,Z2852,Z2852⟩,Z3915⟩⟩,⟨⟨⟨Z141,(R (R Z4670 u63 63) u127 127),Z141,Z141⟩,⟨(R (R Z1234 u84 84) u86 86),(R Z5426 u93 93),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨Z2247,Z5960,Z2247,Z2247⟩,⟨(R u62 Z3191 62),(R Z7650 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z436,Z4992,Z436,Z436⟩,⟨Z1574,(R Z5535 u93 93),Z1574,Z1574⟩,⟨(R (R Z2450 u109 109) u127 127),Z6292,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3509⟩,⟨⟨(R u80 Z679 80),(R (R Z5105 u84 84) u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1822,(R Z5655 u109 109),Z1822,Z1822⟩,⟨Z2697,Z6700,Z2697,Z2697⟩,Z3739⟩,⟨⟨(R (R Z996 u18 18) u28 28),(R (R (R Z5221 u63 63) u86 86) u127 127),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R u7 Z1995 7),(R (R Z5760 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u40 Z2897 40),Z6899,(R u40 Z2897 40),(R u40 Z2897 40)⟩,(R Z4178 u84 84)⟩⟩,⟨⟨⟨Z271,(R Z4909 u84 84),Z271,Z271⟩,⟨(R Z1364 u28 28),Z5452,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2278 76),Z6029,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3315 u127 127),(R (R Z7734 u28 28) u99 99),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z5014,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5569 u93 93),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6464,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3593⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5131 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1859,Z5678,Z1859,Z1859⟩,⟨Z2741,Z6744,Z2741,Z2741⟩,Z3808⟩,⟨⟨Z1080,(R Z5242 u86 86),Z1080,Z1080⟩,⟨(R u40 Z2052 40),(R (R Z5788 u63 63) u127 127),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u57 Z2940 57),(R (R Z7130 u28 28) u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4334⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4930 u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1393,Z5474,Z1393,Z1393⟩,⟨Z2316,Z6104,Z2316,Z2316⟩,⟨Z3357,(R Z7765 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z5040,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u65 Z1692 65),Z5598,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2626,Z6527,Z2626,Z2626⟩,Z3644⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5154 u84 84),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1900,(R (R Z5706 u63 63) u127 127),Z1900,Z1900⟩,⟨(R u62 Z2787 62),(R Z6844 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3860⟩,⟨⟨(R u7 Z1145 7),(R Z5265 u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,(R Z5828 u109 109),Z2151,Z2151⟩,⟨(R (R u121 Z2964 121) u122 122),Z7261,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4506,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1161 71),(R Z5270 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2173,(R (R (R Z5834 u63 63) u109 109) u127 127),Z2173,Z2173⟩,⟨(R u57 Z3021 57),Z7341,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4936 u63 63) u86 86) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1427,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1427,Z1427⟩,⟨(R u62 Z2354 62),(R Z6144 u99 99),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3380,(R Z7779 u99 99),Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z5053 u63 63) u127 127),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1706 u99 99),Z5608,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2637,(R Z6548 u28 28),Z2637,Z2637⟩,Z3661⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5161 u84 84),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R Z1920 u69 69),Z5714,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u126 Z2806 126),Z6852,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4610,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1200,(R Z5308 u86 86),Z1200,Z1200⟩,⟨Z2222,(R (R Z5871 u63 63) u127 127),Z2222,Z2222⟩,⟨Z3117,(R Z7594 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u1 Z389 1),Z4980,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1504 62),(R (R Z5513 u93 93) u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2401,Z6244,Z2401,Z2401⟩,Z3428⟩,⟨⟨Z623,(R Z5089 u84 84),Z623,Z623⟩,⟨(R Z1760 u66 66),Z5636,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2673,Z6620,Z2673,Z2673⟩,Z3713⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R (R (R Z5192 u63 63) u84 84) u127 127),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z1974 u104 104),Z5744,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2863,Z6885,Z2863,Z2863⟩,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4709,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R u121 Z1277 121),Z5433,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,Z5987,Z2256,Z2256⟩,⟨(R u126 Z3198 126),(R Z7688 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z462 u12 12),Z5000,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1585,(R Z5544 u93 93),Z1585,Z1585⟩,⟨(R u40 Z2456 40),Z6416,(R u40 Z2456 40),(R u40 Z2456 40)⟩,Z3528⟩,⟨⟨(R u80 Z693 80),(R Z5116 u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1828,(R (R Z5662 u63 63) u127 127),Z1828,Z1828⟩,⟨(R u114 Z2706 114),Z6718,(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3759⟩,⟨⟨Z1038,(R (R Z5230 u86 86) u93 93),Z1038,Z1038⟩,⟨(R u71 Z2023 71),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2913,Z6969,Z2913,Z2913⟩,(R Z4193 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R Z4916 u84 84),(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨Z1375,Z5457,Z1375,Z1375⟩,⟨(R u76 Z2284 76),Z6056,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3323,(R Z7740 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z517 u12 12),(R Z5021 u109 109),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u80 Z1649 80),(R Z5581 u93 93),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u114 (R u82 Z2590 82) 114),Z6488,(R u114 (R u82 Z2590 82) 114),(R u114 (R u82 Z2590 82) 114)⟩,Z3611⟩,⟨⟨(R u71 Z748 71),(R Z5138 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1867 u99 99) u104 104),Z5689,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2761,Z6760,Z2761,Z2761⟩,Z3823⟩,⟨⟨(R Z1099 u18 18),(R Z5247 u86 86),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u57 Z2086 57),Z5799,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2948 57),(R Z7178 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4526,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1169 71),(R Z5278 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2186 u122 122),Z5844,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z3046 121),(R Z7361 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4956,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5492,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u62 Z2362 62),Z6172,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3386,(R Z7799 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5059 u84 84) u86 86) u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1727,Z5614,Z1727,Z1727⟩,⟨Z2646,(R Z6568 u28 28),Z2646,Z2646⟩,Z3672⟩,⟨⟨(R u1 Z828 1),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1924,Z5721,Z1924,Z1924⟩,⟨Z2825,Z6859,Z2825,Z2825⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4639 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1207,(R (R (R Z5312 u63 63) u86 86) u127 127),Z1207,Z1207⟩,⟨(R Z2239 u99 99),Z5906,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z3121 u122 122),Z7601,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u65 Z421 65),Z4984,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 Z1516 62),(R Z5518 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2423,Z6260,Z2423,Z2423⟩,Z3451⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R (R Z5094 u84 84) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨Z1788,Z5647,Z1788,Z1788⟩,⟨Z2683,(R Z6644 u99 99),Z2683,Z2683⟩,Z3727⟩,⟨⟨(R Z969 u81 81),(R Z5211 u86 86),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R Z5749 u63 63) u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R Z2875 u127 127),(R Z6891 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4726 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5443,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2269,Z6000,Z2269,Z2269⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7694 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z5005,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5556 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u80 Z2487 80),Z6436,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3550⟩,⟨⟨(R u7 Z719 7),(R Z5123 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1833,Z5668,Z1833,Z1833⟩,⟨Z2722,Z6725,Z2722,Z2722⟩,Z3784⟩,⟨⟨(R (R (R (R Z1070 u69 69) u81 81) u86 86) u93 93),(R (R (R (R Z5234 u63 63) u86 86) u93 93) u127 127),(R (R (R (R Z1070 u69 69) u81 81) u86 86) u93 93),(R (R (R (R Z1070 u69 69) u81 81) u86 86) u93 93)⟩,⟨(R u40 Z2041 40),Z5772,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2926,(R Z7000 u28 28),Z2926,Z2926⟩,(R Z4243 u86 86)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4923 u86 86) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1385,(R Z5465 u109 109),Z1385,Z1385⟩,⟨(R u76 Z2288 76),(R Z6064 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3335,(R (R Z7750 u28 28) u99 99),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5028 u63 63) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1654 u94 94),Z5587,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u114 (R u82 Z2605 82) 114),(R Z6496 u28 28),(R u114 (R u82 Z2605 82) 114),(R u114 (R u82 Z2605 82) 114)⟩,Z3616⟩,⟨⟨(R u80 Z787 80),(R Z5145 u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1879,Z5699,Z1879,Z1879⟩,⟨Z2770,(R Z6808 u28 28),Z2770,Z2770⟩,Z3829⟩,⟨⟨Z1129,(R Z5256 u86 86),Z1129,Z1129⟩,⟨(R u121 Z2117 121),(R (R Z5810 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2957 121),(R Z7238 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4386 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4570,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5291 u63 63) u86 86) u109 109) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2194,(R (R Z5851 u63 63) u127 127),Z2194,Z2194⟩,⟨(R u121 Z3059 121),(R Z7578 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4965 u63 63) u127 127),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1455,Z5503,Z1455,Z1455⟩,⟨(R u62 Z2368 62),(R Z6196 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3413,(R Z7827 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5063 u84 84) u86 86),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u114 Z1741 114),Z5622,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2661,Z6580,Z2661,Z2661⟩,Z3690⟩,⟨⟨Z926,(R (R (R Z5177 u63 63) u84 84) u127 127),Z926,Z926⟩,⟨(R u40 Z1940 40),(R Z5728 u109 109),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z2849 u63 63),(R Z6866 u99 99),(R Z2849 u63 63),(R Z2849 u63 63)⟩,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4654,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1230 u84 84) u86 86),(R Z5422 u93 93),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨Z2243,Z5930,Z2243,Z2243⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7628,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4989,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1558,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1558,Z1558⟩,⟨Z2434,Z6280,Z2434,Z2434⟩,Z3501⟩,⟨⟨Z657,(R Z5099 u84 84),Z657,Z657⟩,⟨(R u40 Z1819 40),(R (R Z5652 u63 63) u127 127),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u114 Z2693 114),Z6668,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3735⟩,⟨⟨Z989,(R Z5215 u86 86),Z989,Z989⟩,⟨(R u7 Z1990 7),Z5757,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u40 Z2881 40),Z6895,(R u40 Z2881 40),(R u40 Z2881 40)⟩,(R Z4155 u84 84)⟩⟩,⟨⟨⟨Z268,(R (R Z4904 u84 84) u86 86),Z268,Z268⟩,⟨Z1358,Z5447,Z1358,Z1358⟩,⟨(R u76 Z2275 76),Z6020,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3304 126),(R Z7705 u99 99),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z5011 u63 63) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1608,(R (R Z5563 u93 93) u109 109),Z1608,Z1608⟩,⟨(R u57 Z2518 57),Z6452,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3579⟩,⟨⟨(R u7 Z725 7),(R Z5128 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u40 Z1837 40),Z5673,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2735,Z6737,Z2735,Z2735⟩,Z3803⟩,⟨⟨(R (R (R Z1075 u69 69) u81 81) u93 93),(R Z5238 u86 86),(R (R (R Z1075 u69 69) u81 81) u93 93),(R (R (R Z1075 u69 69) u81 81) u93 93)⟩,⟨(R u40 Z2047 40),Z5783,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R Z2930 u104 104),(R Z7097 u28 28),(R Z2930 u104 104),(R Z2930 u104 104)⟩,Z4322⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4927 u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1390,Z5471,Z1390,Z1390⟩,⟨Z2308,Z6088,Z2308,Z2308⟩,⟨Z3352,(R Z7757 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z574 76),Z5037,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u1 Z1672 1),Z5595,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,(R Z6508 u99 99),Z2620,Z2620⟩,Z3633⟩,⟨⟨(R u80 Z794 80),(R Z5150 u84 84),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1895,Z5703,Z1895,Z1895⟩,⟨(R u62 Z2780 62),(R Z6839 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3854⟩,⟨⟨(R u7 Z1139 7),(R (R Z5260 u86 86) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2131 u109 109),(R (R Z5816 u63 63) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2961 121),(R Z7255 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4430⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R Z4587 u63 63) u127 127),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z1189,(R Z5303 u86 86),Z1189,Z1189⟩,⟨Z2206,(R (R Z5867 u63 63) u127 127),Z2206,Z2206⟩,⟨(R Z3092 u64 64),(R Z7589 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4975 u93 93),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1464,(R Z5509 u93 93),Z1464,Z1464⟩,⟨(R u126 Z2391 126),Z6212,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3422⟩,⟨⟨Z615,(R (R Z5070 u84 84) u86 86),Z615,Z615⟩,⟨Z1749,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1749,Z1749⟩,⟨(R Z2665 u99 99),Z6596,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3707⟩,⟨⟨Z941,(R Z5187 u84 84),Z941,Z941⟩,⟨Z1969,Z5735,Z1969,Z1969⟩,⟨Z2854,Z6879,Z2854,Z2854⟩,Z3927⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4671 u63 63) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u57 Z1248 57),(R Z5427 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,Z5964,Z2248,Z2248⟩,⟨(R u62 Z3193 62),(R Z7651 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z440,Z4993,Z440,Z440⟩,⟨(R Z1577 u63 63),(R Z5538 u93 93),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6404,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3512⟩,⟨⟨(R u80 Z680 80),(R (R Z5106 u84 84) u93 93),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u40 Z1823 40),Z5656,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2698,Z6704,Z2698,Z2698⟩,Z3750⟩,⟨⟨Z1023,(R (R Z5222 u86 86) u93 93),Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R Z5761 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2900 u64 64),Z6900,(R Z2900 u64 64),(R Z2900 u64 64)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨Z288,(R Z4910 u84 84),Z288,Z288⟩,⟨(R Z1365 u28 28),(R (R Z5453 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2279,Z6031,Z2279,Z2279⟩,⟨Z3317,(R Z7735 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u90 Z485 90),Z5016,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1637,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1637,Z1637⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z6468 u99 99),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3595⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5133 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1860,(R (R Z5679 u63 63) u127 127),Z1860,Z1860⟩,⟨Z2743,Z6746,Z2743,Z2743⟩,Z3810⟩,⟨⟨Z1084,(R Z5243 u86 86),Z1084,Z1084⟩,⟨(R u40 Z2053 40),(R Z5791 u109 109),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u57 Z2943 57),(R Z7136 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4342⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4932 u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u90 Z1421 90),Z5478,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2318,Z6120,Z2318,Z2318⟩,⟨Z3359,(R Z7766 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z5041 u63 63) u127 127),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u65 Z1694 65),Z5601,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2630,Z6528,Z2630,Z2630⟩,Z3645⟩,⟨⟨(R u80 Z798 80),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1903,(R (R Z5707 u63 63) u127 127),Z1903,Z1903⟩,⟨(R u62 Z2792 62),(R Z6845 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3861⟩,⟨⟨(R u7 Z1146 7),(R Z5266 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2157,(R Z5829 u109 109),Z2157,Z2157⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7262,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4474⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31137 ok31137)
