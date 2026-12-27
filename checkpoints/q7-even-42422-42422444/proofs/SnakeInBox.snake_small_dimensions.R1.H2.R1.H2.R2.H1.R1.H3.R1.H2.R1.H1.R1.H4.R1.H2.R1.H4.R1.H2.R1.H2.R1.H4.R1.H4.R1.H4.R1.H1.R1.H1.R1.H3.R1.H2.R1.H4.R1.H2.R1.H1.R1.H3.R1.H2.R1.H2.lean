import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s19651 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 7896107269240841109532) (lf 548869) (lf 548869)) (node (lf 11611185315) (lf 8412697198885266473044) (lf 11611185315) (lf 11611185315)) (node (lf 1958095) (lf 107763280150566) (lf 1958095) (lf 1958095)) (lf 3244303)) (node (node (lf 80999653353768227677749252) (lf 8043699245025388494892) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 1130512367248523272) (lf 3288719399) (lf 3288719399)) (lf 2040009) (lf 3375445)) (node (node (lf 14295408787) (lf 954862085505450036) (lf 14295408787) (lf 14295408787)) (node (lf 172627486654490) (lf 138003609010238) (lf 172627486654490) (lf 172627486654490)) (lf 1099004218327990436) (lf 954857688331354156)) (node (node (lf 121506840682645) (lf 1035933474525855808) (lf 121506840682645) (lf 121506840682645)) (node (lf 8412670172896167501956) (lf 14899314700) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1859763) (lf 119855828156506))) (node (node (node (lf 1597587) (lf 8486466129995403804700) (lf 1597587) (lf 1597587)) (node (lf 1324083581831888902) (lf 1117009264277127252) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 1728595) (lf 11812012080) (lf 1728595) (lf 1728595)) (lf 3391773)) (node (node (lf 1302673) (lf 963864885371519020) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 1130507970141470742) (lf 16040452263) (lf 16040452263)) (lf 14832853149) (lf 3440993)) (node (node (lf 1252047976952643590) (lf 9150611980239078457396) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1581121) (lf 76974940848136) (lf 1581121) (lf 1581121)) (lf 1071983720075411622) (lf 981883684142137396)) (node (node (lf 4228112411) (lf 8486466154184659615816) (lf 4228112411) (lf 4228112411)) (node (lf 57729259987013) (lf 96766955749396) (lf 57729259987013) (lf 57729259987013)) (lf 16577781975) (lf 1117018061242564708))) (node (node (node (lf 13221601413) (lf 9150620974244193681436) (lf 13221601413) (lf 13221601413)) (node (lf 11141415048) (lf 1026940568922259546) (lf 11141415048) (lf 11141415048)) (lf 186922681647172) (lf 3178801)) (node (node (lf 2214731785) (lf 94566456573996) (lf 2214731785) (lf 2214731785)) (node (lf 1450129) (lf 1103490771363348516) (lf 1450129) (lf 1450129)) (lf 1008928926440472734) (lf 3375481)) (node (node (lf 10805747849) (lf 7896125303430559924288) (lf 10805747849) (lf 10805747849)) (node (lf 13624713411) (lf 96766150443016) (lf 13624713411) (lf 13624713411)) (lf 827469) (lf 981896878281670732)) (node (node (lf 10625612834976808796176) (lf 1117002667207360584) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1646729) (lf 7305631313796454940698) (lf 1646729) (lf 1646729)) (lf 2007229) (lf 7527046286976412385308))) (node (node (node (lf 9740205138888510980100) (lf 8043645201829859950636) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3020251173) (lf 1035953267077333092) (lf 3020251173) (lf 3020251173)) (lf 9076798001593970114710) (lf 3408193)) (node (node (lf 10403094675) (lf 900818888634728500) (lf 10403094675) (lf 10403094675)) (node (lf 1098981675319574676) (lf 1103490772168654896) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 15504023779) (lf 774704907143184412)) (node (node (lf 981870491076804746) (lf 8412679173491640680512) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125907840311491) (lf 7453178237092054122508) (lf 125907840311491) (lf 125907840311491)) (lf 974899) (lf 1117009265149542484)) (node (node (lf 2617548835) (lf 1008918475173527628) (lf 2617548835) (lf 2617548835)) (node (lf 5167996941) (lf 93469226123296) (lf 5167996941) (lf 5167996941)) (lf 3350935) (lf 810733701947621404)))) (node (node (node (node (lf 1106053) (lf 9150485866255372320796) (lf 1106053) (lf 1106053)) (node (lf 125905692565667) (lf 8412724220483030745172) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040714439) (lf 11140923430) (lf 16040714439) (lf 16040714439)) (lf 3195157)) (node (node (lf 95118293049477) (lf 918828889097732140) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243499) (lf 16442818572) (lf 4228243499) (lf 4228243499)) (lf 190221619183642) (lf 3539285)) (node (node (lf 14295474325) (lf 9150548929844295155764) (lf 14295474325) (lf 14295474325)) (node (lf 12953559197) (lf 134703328591940) (lf 12953559197) (lf 12953559197)) (lf 57731273482311) (lf 1035922479140667403)) (node (node (lf 121506572181645) (lf 105561572851776) (lf 121506572181645) (lf 121506572181645)) (node (lf 98530627489893313900199942) (lf 122055186776076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2007269) (lf 1035951068658057312))) (node (node (node (lf 1409359877) (lf 8412697168098940895260) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 1008923972731666518) (lf 1368227) (lf 1368227)) (node (lf 5839151171) (lf 14899773508) (lf 5839151171) (lf 5839151171)) (lf 3178785)) (node (node (lf 1433739) (lf 9150566939844758159404) (lf 1433739) (lf 1433739)) (node (lf 1369121227842879504) (lf 1130496975293464602) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 14832804045) (lf 3391845)) (node (node (lf 14429642899) (lf 1116991671688314932) (lf 14429642899) (lf 14429642899)) (node (lf 175926222913568) (lf 7231790284410349322248) (lf 175926222913568) (lf 175926222913568)) (lf 66527500755045) (lf 98965375500340)) (node (node (lf 12819112095) (lf 8412724213885960978504) (lf 12819112095) (lf 12819112095)) (node (lf 1477237857281687620) (lf 891794097059708948) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 206716307161192) (lf 126450951569419))) (node (node (node (lf 7231862348606289805445) (lf 7084360466799689891884) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7181017131) (lf 1117012562409242714) (lf 7181017131) (lf 7181017131)) (lf 14295916741) (lf 3391797)) (node (node (lf 10805715085) (lf 7896071253637961613364) (lf 10805715085) (lf 10805715085)) (node (lf 1482931) (lf 16443031590) (lf 1482931) (lf 1482931)) (lf 23623114784) (lf 3473785)) (node (node (lf 87970997764232) (lf 8486421113790339317824) (lf 87970997764232) (lf 87970997764232)) (node (lf 14161600707) (lf 14899281928) (lf 14161600707) (lf 14161600707)) (lf 69826438324327) (lf 1117004867103031372)) (node (node (lf 12953329823) (lf 9150539935839179931724) (lf 12953329823) (lf 12953329823)) (node (lf 99740291179273090748661770) (lf 91269800181786) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1720444884563640382) (lf 8264916049926136627228))) (node (node (node (lf 1187977) (lf 864785693569187884) (lf 1187977) (lf 1187977)) (node (lf 3020201997) (lf 1117019159479009382) (lf 3020201997) (lf 3020201997)) (lf 16711950551) (lf 3547567)) (node (node (lf 14161240211) (lf 7896125296833490157620) (lf 14161240211) (lf 14161240211)) (node (lf 12819259543) (lf 16443277380) (lf 12819259543) (lf 12819259543)) (lf 15504007331) (lf 1026906486276390940)) (node (node (lf 18143888236557) (lf 963875881829974080) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377215173) (lf 7305631306099873546252) (lf 125908377215173) (lf 125908377215173)) (lf 2023669) (lf 1026938372113596502)) (node (node (lf 12013838499) (lf 1026932873683042380) (lf 12013838499) (lf 12013838499)) (node (lf 13758980237) (lf 14899478560) (lf 13758980237) (lf 13758980237)) (lf 3178761) (lf 7527136358968959959068)))) (node (node (node (node (lf 1597573) (lf 918820093004709916) (lf 1597573) (lf 1597573)) (node (lf 15369347237) (lf 8486529211176512684116) (lf 15369347237) (lf 15369347237)) (node (lf 1843407) (lf 108863060230186) (lf 1843407) (lf 1843407)) (lf 3227927)) (node (node (lf 7526974222789667537028) (lf 8265096202707324796972) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 134699570495500) (lf 7449600047) (lf 7449600047)) (lf 122610245001371) (lf 3359067)) (node (node (lf 117108525670533) (lf 9150566944242804670516) (lf 117108525670533) (lf 117108525670533)) (node (lf 864795044384964764) (lf 1130534361642156102) (lf 864795044384964764) (lf 864795044384964764)) (lf 61029808136231) (lf 1116987274916986924)) (node (node (lf 8117414157133615939724) (lf 9150503904843137646664) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127008023044291) (lf 7453178241490100633620) (lf 127008023044291) (lf 127008023044291)) (lf 8523817079) (lf 1117015860944044043))) (node (node (node (lf 4630618117) (lf 8412724189696705167388) (lf 4630618117) (lf 4630618117)) (node (lf 15503581351) (lf 9150621006130030886998) (lf 15503581351) (lf 15503581351)) (node (lf 14295916739) (lf 13288407110) (lf 14295916739) (lf 14295916739)) (lf 3195173)) (node (node (lf 1695879) (lf 1008900881645305900) (lf 1695879) (lf 1695879)) (node (lf 1450159) (lf 138003608715290) (lf 1450159) (lf 1450159)) (lf 123710025195679) (lf 3457387)) (node (node (lf 10671546515) (lf 7896107289032050409536) (lf 10671546515) (lf 10671546515)) (node (lf 9445602264933595480224) (lf 666607518621007880) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 7449960523) (lf 954868679756480523)) (node (node (lf 14966579355) (lf 1026930673317609544) (lf 14966579355) (lf 14966579355)) (node (lf 13490512069) (lf 87970996813846) (lf 13490512069) (lf 13490512069)) (lf 140754200477940) (lf 1117019160754192486))) (node (node (node (lf 319495) (lf 8264952087519248678956) (lf 319495) (lf 319495)) (node (lf 95669055742090) (lf 9150612004428334268512) (lf 95669055742090) (lf 95669055742090)) (lf 1761367) (lf 3359035)) (node (node (lf 11879587985) (lf 8486367063997741006900) (lf 11879587985) (lf 11879587985)) (node (lf 1466515) (lf 1130534359494672422) (lf 1466515) (lf 1466515)) (lf 15101321377) (lf 3219847)) (node (node (lf 6107127827) (lf 8043735284817523802176) (lf 6107127827) (lf 6107127827)) (node (lf 46734412161093) (lf 81373255860236) (lf 46734412161093) (lf 46734412161093)) (lf 131407076245678) (lf 963886874261880843)) (node (node (lf 15100813469) (lf 963882478899740748) (lf 15100813469) (lf 15100813469)) (node (lf 120410282221763) (lf 999892586099720218) (lf 120410282221763) (lf 120410282221763)) (lf 2105569) (lf 9150359765465805717532))) (node (node (node (lf 352267) (lf 8265042159511796252716) (lf 352267) (lf 352267)) (node (lf 103915460010125) (lf 1103458883646619656) (lf 103915460010125) (lf 103915460010125)) (lf 2040023) (lf 3260743)) (node (node (lf 29139004465157) (lf 918833287144243252) (lf 29139004465157) (lf 29139004465157)) (node (lf 135252682358950) (lf 16845979722) (lf 135252682358950) (lf 135252682358950)) (lf 6778806309) (lf 1116978478823964700)) (node (node (lf 1279039888305635340) (lf 9150566950839874437184) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 117111747289221) (lf 91268860657676) (lf 117111747289221) (lf 117111747289221)) (lf 2056439) (lf 1008926169741606923)) (node (node (lf 8338730055520019054755) (lf 1117004865827848268) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 990904631520952460) (lf 93469494558756) (lf 990904631520952460) (lf 990904631520952460)) (lf 3293449) (lf 8265006121918684200988)))) (node (node (node (node (lf 1204363) (lf 8265096193911231774748) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 9150621005030519259220) (lf 125906229502117) (lf 125906229502117)) (node (lf 1843401) (lf 130853293113386) (lf 1843401) (lf 1843401)) (lf 3195163)) (node (node (lf 647199) (lf 9150539918246993887276) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 1130496975025029142) (lf 11745452199) (lf 11745452199)) (lf 9224362949183415074970) (lf 3539291)) (node (node (lf 1237015) (lf 1008905279691817012) (lf 1237015) (lf 1237015)) (node (lf 11732696719620923834398) (lf 138004683014254) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 135805726941383) (lf 918833289358835764)) (node (node (lf 2214846491) (lf 8486457146985404858440) (lf 2214846491) (lf 2214846491)) (node (lf 8486466154191170060422) (lf 7305631310497920057364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8523800663) (lf 1035953265466703883))) (node (node (node (lf 11074084997) (lf 8486529180390187106332) (lf 11074084997) (lf 11074084997)) (node (lf 11879620745) (lf 8412724223781565628506) (lf 11879620745) (lf 11879620745)) (node (lf 14430134419) (lf 15972810856) (lf 14430134419) (lf 14430134419)) (lf 3211559)) (node (node (lf 7600842271574581133446) (lf 1026915281496997932) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460909) (lf 1130507970812559392) (lf 12953460909) (lf 12953460909)) (lf 1008928926708973774) (lf 3359091)) (node (node (lf 1237141) (lf 8486403099391829803072) (lf 1237141) (lf 1237141)) (node (lf 4765294659) (lf 87970057289736) (lf 4765294659) (lf 4765294659)) (lf 13355938164155175485482) (lf 981894679258415176)) (node (node (lf 8191210140627843104918) (lf 9150620998433449492552) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490512009) (lf 122055857864726) (lf 13490512009) (lf 13490512009)) (lf 2105589) (lf 8456585223))) (node (node (node (lf 1368199) (lf 810742499382820908) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 1117015860944126048) (lf 26941055131685) (lf 26941055131685)) (lf 14967038151) (lf 3506491)) (node (node (lf 1812111379) (lf 7896107282434980642868) (lf 1812111379) (lf 1812111379)) (node (lf 1387137825643986964) (lf 1130512369530224682) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1843361) (lf 3408255)) (node (node (lf 120407060603027) (lf 954868681233039424) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926090784102505085681668) (lf 6272586616372495335436) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2105521) (lf 1035944471588290644)) (node (node (lf 12953329809) (lf 981896877409255500) (lf 12953329809) (lf 12953329809)) (node (lf 981896882577490058) (lf 7453376403172240179226) (lf 981896882577490058) (lf 981896882577490058)) (lf 3187075) (lf 7822230220953321111580))) (node (node (node (lf 1400971) (lf 9150485875051465343020) (lf 1400971) (lf 1400971)) (node (lf 846771849111306380) (lf 16442785800) (lf 846771849111306380) (lf 846771849111306380)) (lf 2040021) (lf 3162443)) (node (node (lf 10182981046450943836164) (lf 8265096207105371308084) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107989973884518550) (lf 16846274670) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 13134550210374361710628) (lf 900814492534374444)) (node (node (lf 86322065875085) (lf 8486529200181396406336) (lf 86322065875085) (lf 86322065875085)) (node (lf 7822338331541218279556) (lf 96766418878476) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2056419) (lf 1035947770391609434)) (node (node (lf 55528894275589) (lf 963886875604074580) (lf 55528894275589) (lf 55528894275589)) (node (lf 7449731143) (lf 11006705700) (lf 7449731143) (lf 7449731143)) (lf 3244301) (lf 9150449837458353291292))))) (node (node (node (node (node (lf 548883) (lf 8265042150715703230492) (lf 548883) (lf 548883)) (node (lf 12148056227) (lf 981901274113589332) (lf 12148056227) (lf 12148056227)) (node (lf 13893198023) (lf 108862791794726) (lf 13893198023) (lf 13893198023)) (lf 3293455)) (node (node (lf 81000833945388945089052676) (lf 8265060173910305767468) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 138003608567816) (lf 4228259887) (lf 4228259887)) (lf 1117015867253227720) (lf 3391829)) (node (node (lf 117108525670547) (lf 8412679166894570913844) (lf 117108525670547) (lf 117108525670547)) (node (lf 172626681348122) (lf 134702925938750) (lf 172626681348122) (lf 172626681348122)) (lf 134155788124324) (lf 981879286095626284)) (node (node (lf 103914654638221) (lf 9150620994035402981440) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630279) (lf 9396092940) (lf 1630279) (lf 1630279)) (lf 1728691) (lf 119856096591962))) (node (node (node (lf 1597603) (lf 963856089278496796) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 9150566962934502342742) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5839167571) (lf 130853695766576) (lf 5839167571) (lf 5839167571)) (lf 3440925)) (node (node (lf 1433745) (lf 8265123224305089069100) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 1130514567211335702) (lf 16040583343) (lf 16040583343)) (lf 15101305045) (lf 3490145)) (node (node (lf 1252047977422446598) (lf 1026919679543509044) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 35738356162593) (lf 5682263782215928414216) (lf 35738356162593) (lf 35738356162593)) (lf 1108012517094375590) (lf 1026919677798285323)) (node (node (lf 4228112407) (lf 963880278534307912) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 108861583835156) (lf 40136939708425) (lf 40136939708425)) (lf 2023655) (lf 125352782102539))) (node (node (node (lf 11074183301) (lf 1035913684658733084) (lf 11074183301) (lf 11074183301)) (node (lf 11812520072) (lf 9150612001129799385178) (lf 11812520072) (lf 11812520072)) (lf 186922681647124) (lf 3211569)) (node (node (lf 3288473609) (lf 1116987274044571692) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 138003608797220) (lf 1466419) (lf 1466419)) (lf 1004422578034032798) (lf 3408249)) (node (node (lf 1319061) (lf 8043699256020504772672) (lf 1319061) (lf 1319061)) (node (lf 14161584323) (lf 107761266884616) (lf 14161584323) (lf 14161584323)) (lf 827437) (lf 1035940071326973963)) (node (node (lf 10625756950164884652048) (lf 8265096220299510841420) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1663051) (lf 7453205266386399789082) (lf 1663051) (lf 1663051)) (lf 1810621) (lf 7822194192156302082076))) (node (node (node (lf 9740205138888510980100) (lf 8265006130714777223212) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 1117018059967381604) (lf 26941055082509) (lf 26941055082509)) (lf 14430150857) (lf 3440961)) (node (node (lf 14161191059) (lf 9150485879449511854132) (lf 14161191059) (lf 14161191059)) (node (lf 1098977826827436180) (lf 138003608895536) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15369789635) (lf 810733698323546123)) (node (node (lf 981871590588432522) (lf 8486466149786613104704) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182403) (lf 6272613637970259607564) (lf 125908377182403) (lf 125908377182403)) (lf 811059) (lf 116556688949259)) (node (node (lf 2885984291) (lf 8486529206778466173004) (lf 2885984291) (lf 2885984291)) (node (lf 5167947789) (lf 104464342564896) (lf 5167947789) (lf 5167947789)) (lf 3449251) (lf 9150395794262824747036)))) (node (node (node (node (lf 1138821) (lf 900805695837372444) (lf 1138821) (lf 1138821)) (node (lf 125906229436579) (lf 1008922871877861460) (lf 125906229436579) (lf 125906229436579)) (node (lf 16040845519) (lf 130853024677926) (lf 16040845519) (lf 16040845519)) (lf 3227925)) (node (node (lf 112711552835717) (lf 9150503889449974857772) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468971) (lf 1130507969470382092) (lf 7449468971) (lf 7449468971)) (lf 190221619118106) (lf 3359063)) (node (node (lf 12147925125) (lf 8265123228703135580212) (lf 12147925125) (lf 12147925125)) (node (lf 12685058221) (lf 1130514570432561222) (lf 12685058221) (lf 12685058221)) (lf 61029942616135) (lf 1035922481624170540)) (node (node (lf 6936696433977169445004) (lf 8265060189303468556360) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217785703672605851654) (lf 6272586620770541846548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2007253) (lf 1035951066443415563))) (node (node (node (lf 2483101701) (lf 981870487788011548) (lf 2483101701) (lf 2483101701)) (node (lf 1433767) (lf 8486529212276024311894) (lf 1433767) (lf 1433767)) (node (lf 6107586627) (lf 13154189380) (lf 6107586627) (lf 6107586627)) (lf 3211553)) (node (node (lf 1695883) (lf 981879285223211052) (lf 1695883) (lf 1695883)) (node (lf 1369129474381430800) (lf 16845586458) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 14832803997) (lf 3359079)) (node (node (lf 1302679) (lf 98964503085108) (lf 1302679) (lf 1302679)) (node (lf 869299194305052832) (lf 7305577260705321746440) (lf 869299194305052832) (lf 869299194305052832)) (lf 57731273498697) (lf 1116991671687872523)) (node (node (lf 14966595743) (lf 1008916274808094792) (lf 14966595743) (lf 14966595743)) (node (lf 12101532526851584983048) (lf 122055723646996) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 206716307161192) (lf 126453166194790))) (node (node (node (lf 1105927) (lf 7379508371979579588652) (lf 1105927) (lf 1105927)) (node (lf 7181000739) (lf 119855224012890) (lf 7181000739) (lf 7181000739)) (lf 14832804037) (lf 3424565)) (node (node (lf 11879456909) (lf 8043645206227906461748) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 16845684774) (lf 12148170915) (lf 12148170915)) (lf 23623114784) (lf 3506553)) (node (node (lf 1269787) (lf 918839884214009920) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 9127657480) (lf 15235342531) (lf 15235342531)) (lf 13503516619794991923246) (lf 112158642372615)) (node (node (lf 15100813471) (lf 954875279644983372) (lf 15100813471) (lf 15100813471)) (node (lf 99740291233317385855918090) (lf 7305658335394219212826) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 210015244697662) (lf 8412490002516081475612))) (node (node (node (lf 1646729) (lf 7527172396562072010796) (lf 1646729) (lf 1646729)) (node (lf 97318390292645) (lf 126452293779558) (lf 97318390292645) (lf 97318390292645)) (lf 1843415) (lf 3195205)) (node (node (lf 7748434236364146507923) (lf 8043699249423435006004) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819161239) (lf 16845930564) (lf 12819161239) (lf 12819161239)) (lf 1035953273856082082) (lf 1035913683047514123)) (node (node (lf 15944730714125) (lf 8265123235300205346880) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853765) (lf 7453205258689818394636) (lf 117111478853765) (lf 117111478853765)) (lf 2007267) (lf 1035945568885194763)) (node (node (lf 15235063971) (lf 1035940071595622476) (lf 15235063971) (lf 15235063971)) (node (lf 14832738501) (lf 10738270240) (lf 14832738501) (lf 14832738501)) (lf 3211529) (lf 7822284264148849655836)))) (node (node (node (node (lf 1204359) (lf 9150503880653881835548) (lf 1204359) (lf 1204359)) (node (lf 12148056197) (lf 1026937270387376212) (lf 12148056197) (lf 12148056197)) (node (lf 1679561) (lf 111062083518506) (lf 1679561) (lf 1679561)) (lf 3277079)) (node (node (lf 7527046280383705464964) (lf 8412670155297269645356) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 16442884116) (lf 11879702699) (lf 11879702699)) (lf 9224371956933029675210) (lf 3391835)) (node (node (lf 117110136348821) (lf 981883683269722164) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564735) (lf 138003609108554) (lf 1564735) (lf 1564735)) (lf 108203214782563847118798918) (lf 94566456066059)) (node (node (lf 8117414155484147122316) (lf 918844283602698312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127008023109831) (lf 6272613642368306118676) (lf 127008023109831) (lf 127008023109831)) (lf 8121147495) (lf 1117015862219309152))) (node (node (node (lf 2483200005) (lf 8486511165991677591580) (lf 2483200005) (lf 2483200005)) (node (lf 11879637157) (lf 1035945570495938646) (lf 11879637157) (lf 11879637157)) (node (lf 14295916691) (lf 130855172161606) (lf 14295916691) (lf 14295916691)) (lf 3227941)) (node (node (lf 1433759) (lf 1008900882987483180) (lf 1433759) (lf 1433759)) (node (lf 12953460909) (lf 1130496975696117792) (lf 12953460909) (lf 12953460909)) (lf 123710025162911) (lf 3285391)) (node (node (lf 14429642899) (lf 8043681241621995257920) (lf 14429642899) (lf 14429642899)) (node (lf 1153027620231053472) (lf 82472499068936) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 7449960491) (lf 1026926277485690944)) (node (node (lf 12819095703) (lf 9150611991234194735176) (lf 12819095703) (lf 12819095703)) (node (lf 110514274869385) (lf 91269531746326) (lf 110514274869385) (lf 110514274869385)) (lf 2056411) (lf 126452293746699))) (node (node (node (lf 581639) (lf 8412526040109193527340) (lf 581639) (lf 581639)) (node (lf 94569476931722) (lf 1026943868799320160) (lf 94569476931722) (lf 94569476931722)) (lf 1540295949585891398) (lf 3391803)) (node (node (lf 1319057) (lf 864790091615698996) (lf 1319057) (lf 1319057)) (node (lf 1482805) (lf 1130500274902138922) (lf 1482805) (lf 1482805)) (lf 15101321377) (lf 3416479)) (node (node (lf 85232590831888008332066826) (lf 8265096213702441074752) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 7305577262904345001996) (lf 55530505183301) (lf 55530505183301)) (lf 2105583) (lf 981901276328181844)) (node (node (lf 106113677893777) (lf 8265123241897275113548) (lf 106113677893777) (lf 106113677893777)) (node (lf 8043708269824413548682) (lf 108861986488346) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2105537) (lf 7084360458003596869660))) (node (node (node (lf 614411) (lf 8412616112101741101100) (lf 614411) (lf 614411)) (node (lf 846773498580123812) (lf 1130491476527284232) (lf 846773498580123812) (lf 846773498580123812)) (lf 15101239497) (lf 3293511)) (node (node (lf 46731190509573) (lf 9150503893848021368884) (lf 46731190509573) (lf 46731190509573)) (node (lf 135252682358934) (lf 2007262) (lf 135252682358934) (lf 135252682358934)) (lf 7047258181) (lf 85770362912779)) (node (node (lf 1279038238836817932) (lf 8412724209487914467392) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907840311429) (lf 93467883945996) (lf 125907840311429) (lf 125907840311429)) (lf 2023651) (lf 1008926172627337306)) (node (node (lf 1351717) (lf 112158642618444) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 765702103586127908) (lf 1695823) (lf 1695823)) (lf 3326217) (lf 8412580074508629049372)))) (node (node (node (node (lf 1335435) (lf 954848890023739420) (lf 1335435) (lf 1335435)) (node (lf 125905692565637) (lf 1035944470984310868) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646737) (lf 909820590197129258) (lf 1646737) (lf 1646737)) (lf 3244315)) (node (node (lf 81605370723245044590002182) (lf 954857687458938924) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 1130500273559961622) (lf 12819226795) (lf 12819226795)) (lf 15101305051) (lf 3318163)) (node (node (lf 1252017190627065862) (lf 9150593965840568942644) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12953575599) (lf 5460866824533992112136) (lf 12953575599) (lf 12953575599)) (lf 131407143297191) (lf 954862082686615563)) (node (node (lf 2214846487) (lf 9150539933640156676168) (lf 2214846487) (lf 2214846487)) (node (lf 8486466157489772093574) (lf 7453205263087864905748) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 7986798679) (lf 1035953267949748324))) (node (node (node (lf 13221568645) (lf 1026906484061798428) (lf 13221568645) (lf 13221568645)) (node (lf 96768164659336) (lf 1008926170412744794) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698569923) (lf 7453376426261984362564) (lf 14698569923) (lf 14698569923)) (lf 3309863)) (node (node (lf 1140957193) (lf 1035922479409578028) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 1130512368859136032) (lf 11879686289) (lf 11879686289)) (lf 8265145767599913156766) (lf 3424627)) (node (node (lf 10805764233) (lf 900825485704495168) (lf 10805764233) (lf 10805764233)) (node (lf 5033730115) (lf 90169080578056) (lf 5033730115) (lf 5033730115)) (lf 876645) (lf 109960223342664)) (node (node (lf 1318945) (lf 1035937873914544200) (lf 1318945) (lf 1318945)) (node (lf 1646789) (lf 6272613645666841002010) (lf 1646789) (lf 1646789)) (lf 2105565) (lf 8456585227))) (node (node (node (lf 1630343) (lf 7527136367765052981292) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 123153758896224) (lf 26941055131661) (lf 26941055131661)) (lf 16577716439) (lf 3522875)) (node (node (lf 5570207763) (lf 8043681235024925491252) (lf 5570207763) (lf 5570207763)) (node (lf 169328347742228) (lf 1130514568553513002) (lf 169328347742228) (lf 169328347742228)) (lf 1859683) (lf 3441023)) (node (node (lf 711654513434574986) (lf 9150539929242110165056) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111478853827) (lf 84671790792716) (lf 117111478853827) (lf 117111478853827)) (lf 17181819056) (lf 1035944469373550603)) (node (node (lf 15101075617) (lf 8412724216084984234060) (lf 15101075617) (lf 15101075617)) (node (lf 981897982089117834) (lf 999910178286026778) (lf 981897982089117834) (lf 981897982089117834)) (lf 3195139) (lf 8043591149838238384156))) (node (node (node (lf 1663115) (lf 900814491930394668) (lf 1663115) (lf 1663115)) (node (lf 846773498580074636) (lf 16845438984) (lf 846773498580074636) (lf 846773498580074636)) (lf 16711950537) (lf 3195211)) (node (node (lf 10182981059645083369476) (lf 8486457135990288580660) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228210715) (lf 1130511271360757822) (lf 4228210715) (lf 4228210715)) (lf 125909316706469) (lf 900814492802809900)) (node (node (lf 103914386186389) (lf 1026926275271098432) (lf 103914386186389) (lf 103914386186389)) (node (lf 8412634141899923931268) (lf 792710507210866700) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2056403) (lf 119856096428122)) (node (node (lf 10773132750418740527108) (lf 9150548947436481200212) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1695947) (lf 93469628776486) (lf 1695947) (lf 1695947)) (lf 3260685) (lf 864776898818342940))))) (node (node (node (node (node (lf 548899) (lf 8412616103305648078876) (lf 548899) (lf 548899)) (node (lf 15369281699) (lf 9150566961834990714964) (lf 15369281699) (lf 15369281699)) (node (lf 14966972619) (lf 111061815083046) (lf 14966972619) (lf 14966972619)) (lf 3326223)) (node (node (lf 81000834017446539126980612) (lf 8412634126500250615852) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 137997836943368) (lf 7449485359) (lf 7449485359)) (lf 1794139) (lf 3424597)) (node (node (lf 117110136283283) (lf 8486466143189543338036) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953559221) (lf 1130534361105285182) (lf 12953559221) (lf 12953559221)) (lf 1892455) (lf 1026915282369413164)) (node (node (lf 121506840682637) (lf 1035933475868033088) (lf 121506840682637) (lf 121506840682637)) (node (lf 47833655337027) (lf 130851279847436) (lf 47833655337027) (lf 47833655337027)) (lf 9224480056518695862450) (lf 1026943869403299936))) (node (node (node (lf 7158066364012550996100) (lf 963856090620674076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1324114368627269638) (lf 981902374967394390) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 6107603027) (lf 14899724350) (lf 6107603027) (lf 6107603027)) (lf 3490077)) (node (node (lf 1695889) (lf 8412697176895033917484) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 138003608682518) (lf 1450033) (lf 1450033)) (lf 15101305037) (lf 3514795)) (node (node (lf 10671546515) (lf 9150620987438333214772) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028272) (lf 5903624711100845686792) (lf 175926223028272) (lf 175926223028272)) (lf 1108016365720617126) (lf 1026919680415924276)) (node (node (lf 10805829787) (lf 963880279876485192) (lf 10805829787) (lf 10805829787)) (node (lf 57729259986953) (lf 9932963860) (lf 57729259986953) (lf 57729259986953)) (lf 2023639) (lf 125353654730852))) (node (node (node (lf 13221666949) (lf 1116978477548781596) (lf 13221666949) (lf 13221666949)) (node (lf 11812503688) (lf 1026940570264436826) (lf 11812503688) (lf 11812503688)) (lf 1531270608053633044) (lf 3309873)) (node (node (lf 3288604689) (lf 7527136372163099492404) (lf 3288604689) (lf 3288604689)) (node (lf 434227) (lf 1130496976098770982) (lf 434227) (lf 434227)) (lf 1843297) (lf 3424633)) (node (node (lf 1220745) (lf 8265060184905422045248) (lf 1220745) (lf 1220745)) (node (lf 15235326147) (lf 108860778528776) (lf 15235326147) (lf 15235326147)) (lf 630829) (lf 112159515033676)) (node (node (lf 10805829789) (lf 8412670172889455689804) (lf 10805829789) (lf 10805829789)) (node (lf 58829979623499) (lf 90170288537626) (lf 58829979623499) (lf 58829979623499)) (lf 1153058959936684220) (lf 7895981168451274506268))) (node (node (node (lf 1188989884648439812) (lf 8412580083304722071596) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3288703013) (lf 125352782151780) (lf 3288703013) (lf 3288703013)) (lf 16711868629) (lf 3506497)) (node (node (lf 10403111059) (lf 900818889976905780) (lf 10403111059) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 134701986414640) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15369789603) (lf 810733704162213916)) (node (node (lf 1286173) (lf 963875880487796800) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 87970325725196) (lf 117111747322053) (lf 117111747322053)) (lf 679987) (lf 1008923973335646294)) (node (node (lf 2886000675) (lf 1026932872340865100) (lf 2886000675) (lf 2886000675)) (node (lf 1495237412451287052) (lf 107762877497376) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3514795) (lf 810733703289798684)))) (node (node (node (node (lf 1204357) (lf 7822338307344378200092) (lf 1204357) (lf 1204357)) (node (lf 12148121765) (lf 9150593983432754987092) (lf 12148121765) (lf 12148121765)) (node (lf 1695949) (lf 96768432144426) (lf 1695949) (lf 1695949)) (lf 3162391)) (node (node (lf 112711552966797) (lf 918828890439909420) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243495) (lf 1103490769752735756) (lf 4228243495) (lf 4228243495)) (lf 1558295504352788506) (lf 3424599)) (node (node (lf 14295408773) (lf 8412697181293080428596) (lf 14295408773) (lf 14295408773)) (node (lf 12685058205) (lf 138003609075782) (lf 12685058205) (lf 12685058205)) (lf 61029942616103) (lf 94567328989228)) (node (node (lf 8117288054694580748428) (lf 8412634141893413404744) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217821735768159698950) (lf 7231817312605183361044) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2007221) (lf 123152416636939))) (node (node (node (lf 4630585349) (lf 9150566931048665137180) (lf 4630585349) (lf 4630585349)) (node (lf 1892519) (lf 1026938369899003990) (lf 1892519) (lf 1892519)) (node (lf 14430150867) (lf 111063962566726) (lf 14430150867) (lf 14430150867)) (lf 3244321)) (node (node (lf 1302663) (lf 8412724198492798189612) (lf 1302663) (lf 1302663)) (node (lf 11879702701) (lf 1130507970409906202) (lf 11879702701) (lf 11879702701)) (lf 14832738461) (lf 3457383)) (node (node (lf 14429708439) (lf 7527172407557188288576) (lf 14429708439) (lf 14429708439)) (node (lf 1153027620231151792) (lf 7453151213295266594824) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 66527500755017) (lf 98964502642699)) (node (node (lf 10671579287) (lf 1008916276150272072) (lf 10671579287) (lf 10671579287)) (node (lf 1477237857281671176) (lf 84672461881366) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 25233924214) (lf 1117019160485757030))) (node (node (node (lf 73735) (lf 7527082324569524437036) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 1117012562812010586) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14295802005) (lf 3506485)) (node (node (lf 1187981) (lf 8265006135112823734324) (lf 1187981) (lf 1187981)) (node (lf 12148170899) (lf 1130507971215212582) (lf 12148170899) (lf 12148170899)) (lf 23623114784) (lf 3539321)) (node (node (lf 1946378259) (lf 9150503900445091135552) (lf 1946378259) (lf 1946378259)) (node (lf 15235375299) (lf 130851011411976) (lf 15235375299) (lf 15235375299)) (lf 16040911055) (lf 112158642372619)) (node (node (lf 10805813393) (lf 8412679180088710447180) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385788735498) (lf 93468823470106) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2105593) (lf 8486276978811053899804))) (node (node (node (lf 106507) (lf 7822320301741961707564) (lf 106507) (lf 106507)) (node (lf 103915460059277) (lf 1117019159881777254) (lf 103915460059277) (lf 103915460059277)) (lf 16711868617) (lf 3162439)) (node (node (lf 1220629) (lf 8265060178308352278580) (lf 1220629) (lf 1220629)) (node (lf 16577454231) (lf 16443293766) (lf 16577454231) (lf 16577454231)) (lf 1876069) (lf 85771235967004)) (node (node (lf 18143888187405) (lf 8412697187890150195264) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571875973) (lf 90169349013516) (lf 125907571875973) (lf 125907571875973)) (lf 2007251) (lf 1035945571368353878)) (node (node (lf 11476983971) (lf 9150621000632472748108) (lf 11476983971) (lf 11476983971)) (node (lf 13758931085) (lf 122056528953376) (lf 13758931085) (lf 13758931085)) (lf 3227913) (lf 7896071240443822080028)))) (node (node (node (node (lf 1335431) (lf 918820094346887196) (lf 1335431) (lf 1335431)) (node (lf 15369412773) (lf 9150611997831264501844) (lf 15369412773) (lf 15369412773)) (node (lf 1843405) (lf 14899560490) (lf 1843405) (lf 1843405)) (lf 3293463)) (node (node (lf 7527046286980775231620) (lf 8486457131592242069548) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 16845537300) (lf 12819243183) (lf 12819243183)) (lf 9224371956933029675162) (lf 3440987)) (node (node (lf 117110136283269) (lf 8412724202890844700724) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592303) (lf 134703731245130) (lf 4362592303) (lf 4362592303)) (lf 108203214755541699262988326) (lf 864790088797028363)) (node (node (lf 8117414157133615890572) (lf 8265096218100487585864) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7896134315035445444742) (lf 87970862596116) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8121147479) (lf 123153758814219))) (node (node (node (lf 4630683653) (lf 1008892085552283676) (lf 4630683653) (lf 4630683653)) (node (lf 11208532105) (lf 1117010363385987158) (lf 11208532105) (lf 11208532105)) (node (lf 14698602707) (lf 13556842570) (lf 14698602707) (lf 14698602707)) (lf 3309861)) (node (node (lf 1695903) (lf 1026915280154820652) (lf 1695903) (lf 1695903)) (node (lf 11879686289) (lf 16442982432) (lf 11879686289) (lf 11879686289)) (lf 122610245099727) (lf 3309935)) (node (node (lf 14429708439) (lf 8265042170506912530496) (lf 14429708439) (lf 14429708439)) (node (lf 1153027620096835744) (lf 5903651732698609958920) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 7181262891) (lf 1035933474257109003)) (node (node (lf 14966579351) (lf 1026930674659786824) (lf 14966579351) (lf 14966579351)) (node (lf 1646791) (lf 108861718052886) (lf 1646791) (lf 1646791)) (lf 2105595) (lf 136347495776267))) (node (node (node (lf 1122439) (lf 810742498040643628) (lf 1122439) (lf 1122439)) (node (lf 95668988559498) (lf 9150621011627589025888) (lf 95668988559498) (lf 95668988559498)) (lf 1540295949585891350) (lf 3440955)) (node (node (lf 1450129) (lf 9150449850652492824628) (lf 1450129) (lf 1450129)) (node (lf 169328347856932) (lf 16845717546) (lf 169328347856932) (lf 169328347856932)) (lf 1843421) (lf 3359103)) (node (node (lf 87421711769747) (lf 8412670166292385923136) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042054213) (lf 7453151215494289850380) (lf 55531042054213) (lf 55531042054213)) (lf 17248936113) (lf 1008922873824018516)) (node (node (lf 123705863938193) (lf 8412697194487219961932) (lf 123705863938193) (lf 123705863938193)) (node (lf 927853687049044106) (lf 14899429402) (lf 927853687049044106) (lf 927853687049044106)) (lf 17248821441) (lf 7379508363183486566428))) (node (node (node (lf 1155211) (lf 8486403088396713525292) (lf 1155211) (lf 1155211)) (node (lf 792728653582860428) (lf 1130494775062216712) (lf 792728653582860428) (lf 792728653582860428)) (lf 1843413) (lf 3342663)) (node (node (lf 46732801187861) (lf 918833288486420532) (lf 46732801187861) (lf 46732801187861)) (node (lf 135251876954262) (lf 2056414) (lf 135251876954262) (lf 135251876954262)) (lf 7047258149) (lf 810742494416699403)) (node (node (lf 1279039888305586188) (lf 8486511185782886891584) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125908377182341) (lf 7453250294686092181516) (lf 125908377182341) (lf 125908377182341)) (lf 2023635) (lf 1026940571136852058)) (node (node (lf 55528894275619) (lf 1117004866230616140) (lf 55528894275619) (lf 55528894275619)) (node (lf 5302214727) (lf 96768029491236) (lf 5302214727) (lf 5302214727)) (lf 3178765) (lf 8486367050803601473564)))) (node (node (node (node (lf 1597579) (lf 954848891365916700) (lf 1597579) (lf 1597579)) (node (lf 125906229436549) (lf 1117009263874359380) (lf 125906229436549) (lf 125906229436549)) (node (lf 1843345) (lf 111062486171696) (lf 1843345) (lf 1843345)) (lf 3277083)) (node (node (lf 1187979) (lf 8043744281021662281772) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 16442900502) (lf 16040452267) (lf 16040452267)) (lf 14832853205) (lf 3375457)) (node (node (lf 10256777031044682629126) (lf 1008905281033994292) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953575583) (lf 5682227753418909384712) (lf 12953575583) (lf 12953575583)) (lf 1108016365720846534) (lf 963869282075574283)) (node (node (lf 4228128799) (lf 954873080621727816) (lf 4228128799) (lf 4228128799)) (node (lf 8486466157489704943750) (lf 91269397528596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16712130791) (lf 125353654567012))) (node (node (node (lf 10000375941) (lf 9150611967044938924060) (lf 10000375941) (lf 10000375941)) (node (lf 11812520100) (lf 9150593986731289870426) (lf 11812520100) (lf 11812520100)) (lf 14698569875) (lf 3195179)) (node (node (lf 2214731789) (lf 9150620983040286703660) (lf 2214731789) (lf 2214731789)) (node (lf 12953460881) (lf 138003608764448) (lf 12953460881) (lf 12953460881)) (lf 1008928926708973726) (lf 3506547)) (node (node (lf 1319063) (lf 9150485886046581620800) (lf 1319063) (lf 1319063)) (node (lf 5033746499) (lf 91268592222216) (lf 5033746499) (lf 5033746499)) (lf 876621) (lf 109960491778120)) (node (node (lf 53328528793629) (lf 1117002666804592712) (lf 53328528793629) (lf 53328528793629)) (node (lf 13490495625) (lf 87971265249306) (lf 13490495625) (lf 13490495625)) (lf 2105533) (lf 6641602571436743295004))) (node (node (node (lf 1122313) (lf 7822284272944942678060) (lf 1122313) (lf 1122313)) (node (lf 3288703019) (lf 1117015861346893920) (lf 3288703019) (lf 3288703019)) (lf 14967038103) (lf 3244351)) (node (node (lf 1812127763) (lf 8265042163909842763828) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 138003608846378) (lf 103915996881045) (lf 103915996881045)) (lf 6913040483) (lf 3506559)) (node (node (lf 8043492070650799079562) (lf 954868682575216704) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907571876035) (lf 7231817308207136849932) (lf 125907571876035) (lf 125907571876035)) (lf 974947) (lf 116557561544788)) (node (node (lf 8265006124671624773776) (lf 1008918473831350348) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1679437) (lf 90170691190816) (lf 1679437) (lf 1679437)) (lf 3227907) (lf 8412526031313100505116))) (node (node (node (lf 1155085) (lf 7822338316140471222316) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 1103489669972656136) (lf 1433647) (lf 1433647)) (lf 1843401) (lf 3293515)) (node (node (lf 10537312403) (lf 954862084163272756) (lf 10537312403) (lf 10537312403)) (node (lf 172627486720042) (lf 1130512370872401982) (lf 172627486720042) (lf 172627486720042)) (lf 134155788370116) (lf 918828891043889196)) (node (node (lf 88521223348365) (lf 9150611986836148224064) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412670170696942895236) (lf 108861046964236) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2056371) (lf 1117012562409111563)) (node (node (lf 10773348923200854310916) (lf 963886876946251860) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1695943) (lf 96768163708966) (lf 1695943) (lf 1695943)) (lf 3162383) (lf 7527172387765978988572))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8486403079600620503068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 981901275455766612) (lf 99517413499043) (lf 99517413499043)) (node (lf 14966972615) (lf 14899527718) (lf 14966972615) (lf 14966972615)) (lf 3178773)) (node (node (lf 95118293082253) (lf 8486421102795223040044) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 1103478675124649996) (lf 3154468903) (lf 3154468903)) (lf 190221619183690) (lf 3490133)) (node (node (lf 12147990677) (lf 963869283418030132) (lf 12147990677) (lf 12147990677)) (node (lf 12953559213) (lf 1103490773510832196) (lf 12953559213) (lf 12953559213)) (lf 61029942616163) (lf 1035922481355735084)) (node (node (lf 103914386137229) (lf 1116998268758081600) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630687899719) (lf 909804097522712588) (lf 56630687899719) (lf 56630687899719)) (lf 2040053) (lf 1026943869671735392))) (node (node (node (lf 872488965) (lf 8265123215508996046876) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 8412724221582542372950) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6107619411) (lf 108864805060676) (lf 6107619411) (lf 6107619411)) (lf 3522845)) (node (node (lf 1302667) (lf 981879283881033772) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681342992) (lf 134700241584150) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15101304989) (lf 3539297)) (node (node (lf 1237139) (lf 1035926878798266420) (lf 1237139) (lf 1237139)) (node (lf 175926223028256) (lf 6124985639985762959368) (lf 175926223028256) (lf 175926223028256)) (lf 9076870067985174806694) (lf 1035926877187244043)) (node (node (lf 10805829783) (lf 981894678385999944) (lf 10805829783) (lf 10805829783)) (node (lf 57729259970569) (lf 999907978860085268) (lf 57729259970569) (lf 57729259970569)) (lf 2039929) (lf 126452897759334))) (node (node (node (lf 13221798021) (lf 85770363551772) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 1035947769519194202) (lf 1400875) (lf 1400875)) (lf 186922681532436) (lf 3375413)) (node (node (lf 9731940489) (lf 7822284277342989189172) (lf 9731940489) (lf 9731940489)) (node (lf 3557187603) (lf 1130500274633703462) (lf 3557187603) (lf 3557187603)) (lf 2883681) (lf 3449251)) (node (node (lf 1319049) (lf 8412634137495366893632) (lf 1319049) (lf 1319049)) (node (lf 13624729795) (lf 111059801817096) (lf 13624729795) (lf 13624729795)) (lf 1957999) (lf 1117004865827602443)) (node (node (lf 123705863954589) (lf 954875278302806092) (lf 123705863954589) (lf 123705863954589)) (node (lf 99739700883462732043010058) (lf 7305649328194964455450) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 210015244697710) (lf 8043555121041219354652))) (node (node (node (lf 1122437) (lf 8486367059599694495788) (lf 1122437) (lf 1122437)) (node (lf 3288702989) (lf 1117018060370149476) (lf 3288702989) (lf 3288702989)) (lf 1761493) (lf 3522881)) (node (node (lf 12013756563) (lf 7822338320538517733428) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675319459988) (lf 16845881406) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 15504007363) (lf 981870490002604060)) (node (node (lf 18143888236565) (lf 9150548936441364922432) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840344261) (lf 7231844329804901122060) (lf 125907840344261) (lf 125907840344261)) (lf 1666396739890462770) (lf 1008923970718318603)) (node (node (lf 11476967587) (lf 9150611993433217990732) (lf 11476967587) (lf 11476967587)) (node (lf 13758980293) (lf 108862389141536) (lf 13758980293) (lf 13758980293)) (lf 3383707) (lf 7379562406379015110684)))) (node (node (node (node (lf 1335429) (lf 8412634117704157593628) (lf 1335429) (lf 1335429)) (node (lf 11611185285) (lf 1008922873220038740) (lf 11611185285) (lf 11611185285)) (node (lf 1695945) (lf 792726999885283370) (lf 1695945) (lf 1695945)) (lf 3211543)) (node (node (lf 6346382602072256233604) (lf 8043735273822407524396) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 1130512367516958732) (lf 7449468967) (lf 7449468967)) (lf 122610245066907) (lf 3490135)) (node (node (lf 14295670933) (lf 8486484157588052852788) (lf 14295670933) (lf 14295670933)) (node (lf 12684992669) (lf 134703462809670) (lf 12684992669) (lf 12684992669)) (lf 57731273252903) (lf 1116987273641295883)) (node (node (lf 8117414157133615939732) (lf 918844282260521032) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127008023060679) (lf 7305604288900155785236) (lf 127008023060679) (lf 127008023060679)) (lf 2023543) (lf 1117015861950873696))) (node (node (node (lf 1409392645) (lf 981870489130188828) (lf 1409392645) (lf 1409392645)) (node (lf 15503515811) (lf 9150611998930776129622) (lf 15503515811) (lf 15503515811)) (node (lf 14698586323) (lf 14899789894) (lf 14698586323) (lf 14698586323)) (lf 3277089)) (node (node (lf 1433735) (lf 8486511174787770613804) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 1103490770692259866) (lf 11879702701) (lf 11879702701)) (lf 123710025195735) (lf 3441003)) (node (node (lf 1761431) (lf 7822320312737077985344) (lf 1761431) (lf 1761431)) (node (lf 1153027620231151776) (lf 999880490263674888) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 66527500738633) (lf 954868679756480519)) (node (node (lf 12819095707) (lf 8486529204579442917448) (lf 12819095707) (lf 12819095707)) (node (lf 13490512069) (lf 7305604289999667413014) (lf 13490512069) (lf 13490512069)) (lf 25233924200) (lf 1117019159478976523))) (node (node (node (lf 188423) (lf 8043591158634331406380) (lf 188423) (lf 188423)) (node (lf 783720904639398026) (lf 1026943867457142880) (lf 783720904639398026) (lf 783720904639398026)) (lf 9003002017000365523092) (lf 3522869)) (node (node (lf 1187977) (lf 8412580087702768582708) (lf 1187977) (lf 1187977)) (node (lf 1466531) (lf 138003608813606) (lf 1466531) (lf 1466531)) (lf 1843423) (lf 3187075)) (node (node (lf 6107144219) (lf 918839885556187200) (lf 6107144219) (lf 6107144219)) (node (lf 1613893) (lf 6272559594774731063308) (lf 1613893) (lf 1613893)) (lf 16040911023) (lf 112159515197516)) (node (node (lf 12953329821) (lf 963882477557563468) (lf 12953329821) (lf 12953329821)) (node (lf 120410416455883) (lf 7305676349792728727578) (lf 120410416455883) (lf 120410416455883)) (lf 17249018049) (lf 774704904928591900))) (node (node (node (lf 221195) (lf 7896107278036934131756) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 136347898544234) (lf 97318390243469) (lf 97318390243469)) (lf 1761481) (lf 3211591)) (node (node (lf 29139004465171) (lf 8412634130898297126964) (lf 29139004465171) (lf 29139004465171)) (node (lf 104465551376534) (lf 16845946950) (lf 104465551376534) (lf 104465551376534)) (lf 7047258211) (lf 1116978477548142603)) (node (node (lf 1279039888305635348) (lf 981890278997311552) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125908377247941) (lf 738667311682322444) (lf 125908377247941) (lf 125908377247941)) (lf 2007219) (lf 1117010363385823243)) (node (node (lf 15235113123) (lf 1035940072937799756) (lf 15235113123) (lf 15235113123)) (node (lf 14832738445) (lf 91270471270436) (lf 14832738445) (lf 14832738445)) (lf 3260681) (lf 8043645193033766928412)))) (node (node (node (node (lf 1597575) (lf 8043735265026314502172) (lf 1597575) (lf 1597575)) (node (lf 15369281669) (lf 1026937271729553492) (lf 15369281669) (lf 15369281669)) (node (lf 1679505) (lf 11409358890) (lf 1679505) (lf 1679505)) (lf 3162395)) (node (node (lf 253969) (lf 954857686116761644) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 1130507970007253012) (lf 16040468655) (lf 16040468655)) (lf 9224371956933029609626) (lf 3490139)) (node (node (lf 7822230220957683957892) (lf 8486511179185817124916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8523358271) (lf 1130534361910591562) (lf 8523358271) (lf 8523358271)) (lf 131407143526599) (lf 900818886352863243)) (node (node (lf 1302559) (lf 8412670170690432434248) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 7231844334202947633172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8523800679) (lf 1035953267681312868))) (node (node (node (lf 9463472261) (lf 1008892086894460956) (lf 9463472261) (lf 9463472261)) (node (lf 11879637129) (lf 117656200757334) (lf 11879637129) (lf 11879637129)) (node (lf 14430134467) (lf 1818728) (lf 14430134467) (lf 14430134467)) (lf 3162407)) (node (node (lf 1695919) (lf 9150611975841031946284) (lf 1695919) (lf 1695919)) (node (lf 1450157) (lf 16845635616) (lf 1450157) (lf 1450157)) (lf 122610245099679) (lf 3482023)) (node (node (lf 10134659209) (lf 8412616123096857378880) (lf 10134659209) (lf 10134659209)) (node (lf 1597507) (lf 84671522357256) (lf 1597507) (lf 1597507)) (lf 61030076604459) (lf 1116998268757737483)) (node (node (lf 14966841503) (lf 1035937872572366920) (lf 14966841503) (lf 14966841503)) (node (lf 13490512009) (lf 10067181590) (lf 13490512009) (lf 13490512009)) (lf 2056381) (lf 136348770959466))) (node (node (node (lf 1237127) (lf 9150395803058917769260) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 1035951068054077536) (lf 1417261) (lf 1417261)) (lf 1540295949585793046) (lf 3473723)) (node (node (lf 1543675923) (lf 7527172400960118521908) (lf 1543675923) (lf 1543675923)) (node (lf 169328347856916) (lf 1130507971483648042) (lf 169328347856916) (lf 169328347856916)) (lf 2105569) (lf 3383707)) (node (node (lf 120407194837147) (lf 8486457142587358347328) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042086981) (lf 7305586270103599759372) (lf 55531042086981) (lf 55531042086981)) (lf 1958065) (lf 1026937272601968724)) (node (node (lf 123708011454621) (lf 981896876067078220) (lf 123708011454621) (lf 123708011454621)) (node (lf 981897982156300426) (lf 7305793443383040573466) (lf 981897982156300426) (lf 981897982156300426)) (lf 3162371) (lf 7527082315773431414812))) (node (node (node (lf 1269899) (lf 900814490588217388) (lf 1269899) (lf 1269899)) (node (lf 846773498580123788) (lf 1130500272620437512) (lf 846773498580123788) (lf 846773498580123788)) (lf 1745097) (lf 3457353)) (node (node (lf 10182836931262867980292) (lf 8043735278220454035508) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135252682260630) (lf 2007144) (lf 135252682260630) (lf 135252682260630)) (lf 6778560549) (lf 810742500255236140)) (node (node (lf 103914654638235) (lf 1008911878103760960) (lf 103914654638235) (lf 103914654638235)) (node (lf 8412670172896167502018) (lf 765688909446594572) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2023603) (lf 1035947767908483083)) (node (node (lf 55528894341157) (lf 8412679184486756958292) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731147) (lf 792723701350400036) (lf 7449731147) (lf 7449731147)) (lf 3195149) (lf 864776897476165660)))) (node (node (node (node (lf 1335443) (lf 8412679153700431380508) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 116556689129556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1008919579920498832) (lf 14899609648) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 3375389)) (node (node (lf 1187975) (lf 8412679162496524402732) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 16845553686) (lf 12819226791) (lf 12819226791)) (lf 14832853197) (lf 3408225)) (node (node (lf 1252047977422446610) (lf 1026919678201331764) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 105565935485086) (lf 5903588682303826657288) (lf 105565935485086) (lf 105565935485086)) (lf 1108016365720846502) (lf 981883680853491723)) (node (node (lf 2080595991) (lf 8412679177889687191624) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 93468420816916) (lf 1646665) (lf 1646665)) (lf 2040055) (lf 1117018059967332363))) (node (node (node (lf 11074117765) (lf 1026906485403975708) (lf 11074117765) (lf 11074117765)) (node (lf 96768164659336) (lf 1008926171754922074) (lf 96768164659336) (lf 96768164659336)) (lf 1744981) (lf 3244331)) (node (node (lf 3288473613) (lf 1116987273641803820) (lf 3288473613) (lf 3288473613)) (node (lf 1581233) (lf 1130507971080994852) (lf 1581233) (lf 1581233)) (lf 1008928926708908190) (lf 3252619)) (node (node (lf 1237129) (lf 900825487046672448) (lf 1237129) (lf 1237129)) (node (lf 13356277955) (lf 93467615510536) (lf 13356277955) (lf 13356277955)) (lf 876589) (lf 1117002668079775816)) (node (node (lf 53330676293661) (lf 109959619362888) (lf 53330676293661) (lf 53330676293661)) (node (lf 13490495625) (lf 7231844337501482516506) (lf 13490495625) (lf 13490495625)) (lf 2007261) (lf 7379472334386467536924))) (node (node (node (lf 1188959098322862084) (lf 7896071249239915102252) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 24741897609229) (lf 9150621013826612281444) (lf 24741897609229) (lf 24741897609229)) (lf 14430036119) (lf 3350935)) (node (node (lf 10134659219) (lf 8412616116499787612212) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675319574692) (lf 1130534359763107882) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 7181492323) (lf 3539327)) (node (node (lf 981871590655615114) (lf 8265105220901695832128) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 117111747289283) (lf 7305604284502109274124) (lf 117111747289283) (lf 117111747289283)) (lf 974931) (lf 1117009263874179083)) (node (node (lf 1335331) (lf 9150593979034708475980) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 91270202834976) (lf 42336231399437) (lf 42336231399437)) (lf 3318163) (lf 8486313007608072929308))) (node (node (node (lf 42334217805837) (lf 7896125292435443646508) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 1103490769484300296) (lf 3288719403) (lf 3288719403)) (lf 2040033) (lf 3391821)) (node (node (lf 12147925139) (lf 9150539922645040398388) (lf 12147925139) (lf 12147925139)) (node (lf 172627486720026) (lf 1130514569895690302) (lf 172627486720026) (lf 172627486720026)) (lf 134155788370084) (lf 918828891312324652)) (node (node (lf 103914654638229) (lf 1026926276613275712) (lf 103914654638229) (lf 103914654638229)) (node (lf 8412670172895966150788) (lf 111060070252556) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1859795) (lf 1117012563684425818)) (node (node (lf 10773348927599370608644) (lf 8265123246295321624660) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1827023) (lf 104464745218086) (lf 1827023) (lf 1827023)) (lf 3211535) (lf 7822320292945868685340))))))
set_option maxRecDepth 524288 in
private def p19651 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bd2065c28b15b900ae0b28aa915c62ac45678d0f0c060a646688197009a2b5c5828ab90516059c0b4809b152e2a2c2ff80cb19761b4455f82570bb618f40154b11809a0472554cd0f0c060a646688ae3032e013455886750136180435f861115f60bec0b143cd8a6e0f3254ccd0f0c060a645548197009a2a6257dc6030532343c5548197009a2b7454cc1b51a0e2a6233ac2890ce92b8e55883f915f12b4617d8b04957b344458081a9157900ae301829915ae343c66880b5014e01342d9802b03c6001c12683370a6e33e2567c5b51562156a302c60516220fd458b4acd960206d45504ac38bfa026a558c603016a02cc11685508c07345456780b30c062bec0d38d15014e01345588abd0182155c57183230502077c0f2825515b92ac657d81b31a2a2c02301cafb0366180c558828f05222b32558cad1051a2c12301cd151632345c57d81b31a2a343c5678b0115620aac6878ab100de065c05a80b3015a029c02685b304aa008c0ef81e707b62b0c589802b07ee180c04d85050a2217f458686cf0bd2332a68bcafb034e34540608abc95f7345457d8aa48c07180c1114d15836a06dc2be857105f10aae17d8adc844b02d405985510a0a0aac1124281850202d405985510a0a0aac1114d11835606dc55c4ccb872e018e1cf806295f704646654aad86260be2320c04d1a2118360dd81191a1e06e42d9839f0c1a2bec1d18afd08b23452306cd0f155a037403781bb023206e40608197016a02840268d17023a183436785f50c5234640e184c5083e0f741f686411515346605080a702ce05a454b8a8b007a0fb40484d178b66114468ac4cf0971344e0e18451098a12e2688c02b00bd32f60268cbc9a1f06c457a4d0d816a02cc1fa83f7161a2c6428dc51b0aa133be0268cee8ceb0a4456f465f8cbe19d214cc0790531342e02680bb01020184684c5d90bf1341e06e811a9a0b06bc66cc295063d32de65b80e10329194e18b832484df1b4c32940cb80ea032c1378cd89a071b14331429983da0a6412a4d01884a32b22f2c5e50d0d319663284c899ff16442d54cfd8db21a4e36986928d8b1b1c362468f8d1e1a9436e46838da61a0a67dc2c505ad33e61ed8afe99ef0a742ad4ce184560bc231bcc9d05a9058e2be85710c6e33945558163035e338267ac2bf063d33ce2cc85ca8c6f18dc5734cf1858a0b52673caff07ee2c1231bcce715550aae155863699df0e9c016806299cf058c1898ce699db058c6734ceb857e0cb2674c64f0cd21b342d64ce78afa15c41794163835a058a672c2a3052a3332670c31f19c20bd236ac6d70daa3282659ccb3054a333415185b70afa15c42da82f503660c7c19a813b0485338e20080b899670a946668cb319c308b46584cb3845a32ca585c0c7161533160708cc4997702840538cba99bf0b1466f4adb8b662b6c62f8ad88c83009c04145ed8c5a176635f85ec8557176432082aa99bf0b5463c82fe8ca31b5c3284a8f8b6601ec62f83d707d22a3a66ec0c5018629ca2fbc2d5193a16aa154c2a90bed190e31e82a98c860aa264fcc9f0b55336e36885f699b300fc0474cd798be2c4a585c075006e023a302c3f707f22c2a2f0c675013617843024cd58c02026a339c63b0d3619ca2efc5df0551058e03b81628c871b443214cd380f60fec05c46458d7e18422efc5df0c89334603780711551333e367860c997b017c04d8cbd0bd11876359861c999b16d42ad4ccb8afa15c417a4cc9833e046a14fc29f05e9331e36886188cdb1b3c336415f80ee057a662c1af196d330e30686cf0bd11826368860899830afc19a4cbf87fe02e2301c63b0136177c30141638b6603940b142a7854e026c3208cbd8d9e17f265dc03d011d32e62bc8571045a147a65bc5b3196b01dc0b14c498b223122659c2a30aa202d418f4cb18b6a0c6c15f855b195f10042a84c7998f21942656c4430d0e16b42f2c5e50d95179e2c88ca10bce1b52655c2ff0aca1222654c12f05e9329e2c9852d0b5132960a7816e99471a1c16285e50c9a0b5a650c5910b9531ce6398650993f0b5c64ec6c30c931b4c3244c938b1a324a64dc41b0171178e36285e30cc60c922f3c5e70d8216b264cc0d303b9325e2118442992b166c1c3845299270b241704c918b0e17342d84c8f8aca0b5a646c5910b59322e0df84c89913179435184c8990f10942444c85898e320e34186d30d3d32060df832698ff0734084818e98fb109c2444c7b8daa31e636b86468d771aec2b346858d8e1a1263bc0e70b0931d634086918dae1a42639c6d70d811a2e36b868a98e3188c325c6c70c9531be00f802109d5312e2bc856b189531b618485c498d70a641274c698b52319e2638c658d8a1b1c35044fd8b1213f2631c42308813186006802106f1314e1a38c5298bf01ec201834707b5317633886138d66184a0f5c0ab016200920f4c1e903d6161262dc05b08060e5262cc40b0171315e0d584ba98ab03fc103802498a701ec20183d298a3163410a8502989f01ec1a08c4e897b0ff402d83af067e0e5a25cc4bd016a12e2627c3e707f60f4a10ec3fd076e0e52105c21d04160092626c4ad061e1712625c309095a1712354c6d30d5131262d58c478b921b04622c6d70da9310e2ca85ac81d303a40ae4c41886210cc0124c3f8b5a158416a4487884e121a61ec3870751) (ReplayFast.packedGroup 6 0x199a317c6690cb518a6334864e8c4f19a431346258d4a1a8a30cc6a50d2d185e35286868c231a94312460d8d6e1ac2302c6b70d59180e35b86768b631b5c2d846018dae1aaa2ffc69b0d6917f634d86348bbb1acc317457d8da215f22edc6d10cd5175e36886308acf1af42b345b18d72159a003c5dd000d15f62ed80068ae3175c00345378536095228dc0dd009e3322281c4ab18fd140603c8c6a87a701ec1e9409580ea0252049c075012513fe2c484fe85c7163417142e58b1a0b921eac07b07a90f6603d83d884ab01e412a424f80f2093a128c07904a1094e03c8252892b16cc24a44978b66125a24cc5b30931124e2d98492872f016c1cb409180ea0242047c075011d113e2c48502873b1624280439b8b16113a170c58d05c10b9e2c682e685bf163416f43998b0e16c2074c07701d1057603b815c82b701dc0ad416180ee05821cac05b07310cce02d839a8657016c1ca4323868e316a155c00115010a9e0008a7685030004542418d8546338a0c5c18d0b86062a113c22702d2059c5aa422796d605ac5cd422580b60e72111c4bf098210d424c421d866616f419541b9800a0a542b8857d05ea06cc67a41a78d9e185a002cced0009058e06b811a829b000453d400595562b9c17d8a97000904b60d380b8823f049c075400582c6001457340cb853a1542002c5b5029a00142ad409b80a2088a002c14d0b6e026c03c829d04a2095400a81e704f600140648ce3055600160a6809b00f20a7412a81df004600542bc8571000a02d42a8812d036a032c08f852308b2087208fc00114ea29cc66e805106460a02065c50503be008c00a80cb034200042bc857114ee2b1c54d805101ba089c291863b043a1a6c2288615023d04b601180150af215c40dc84c30a4604b410e40058b6e01e414e825104aa079c13d801504ae001406581a100de146c112800114ea29cc66e805106460a9a28dc00114ee08960638ce28137026c11282ab8356051c2614225829a026c17d80cb15a62b14559805106460314112409b855616cc04d414d8ae215f417c814d036a2bd20a6c571029a15f417c414d829a01e41498255002a146c06a8cbe8a3704fc261414d8afa15c40a682f889870004541414d95aa058c0a685b305f62c0422e84c2829b2b541ff814c87e70c8c0e043db8cda17a21ebc2b1017100161f9800480bf013402f43cd8cde0f2e368867a851701e414980b8832f01ec1eb415180f60f6a031c3ff0985000657a80010b660ffc03140cb85060a345634005853a001204dc40b00c7133c25f402b804e0212002c07904aa00542db807904a2095405c81e7019a09ea000c1630c060a6433a800101822ada000c1630056343c301829919a2065c05a80b3009a054400081a9035618a4065809b0bfe1b4431e867b159e146c2d98acf18be2b7456882fb15fe14dc1e683cb000a1514126400182a200ac6878603053233440cb80b5016601342d98063036e06d43148ab100022a6462f828b0bfa186436885ff157e026a2fec15301ba1842145c0b3016a180c015828a80032ac403181b7005602d42d98601000217f462f8abe8bfb2aec5478604800305943008ab1016602d4301802b00c606dc31481b502a2343c14c8cd1032e01342d9809b0bfa17fc36786d10bd219ec5688acd18be184417d8ab915fe18341e6800100c1184617d8aa08c032ac405980b50c0600ac031828b836e18a414c8abd1551018e301829900c62ac457c828b15a9018e55886030056032c0a88d0f053233440cb804d01362a2c0d98af91a1e180c14c8cd1032e013404d85ff0da219ec0a885b3154a2b5c62f8063000603741e68aa280c72b5c55285b318be343c301829919a2065c026809b0c021afc30885ff0da219ec2fe86cf0bd2054454f8b1108a2018c1e68af080c702d4056804d066e0004031839495af00ac5774aa58c062a5e14c8ad4951717fc368867b0c3233440cb85b31516054c0018add05f62bf45828c5f079a2bfa545c0a1014e16cc0b28add15a20bec57e8ab918be059c0b48aff152e2a2c29b803d07960f7404841518c060a640a88675835206ac1558b0082a300ac30180b5016616cc55281b70c52054433a8a9918be146c55fc2fb19cd2a660db802b0c060a64567467585322b6428d8abc8c5318a4144828b15fa146c582462985322b5c56c851b0ce905466878603053233440cb804d01362a940a78a990c021afc30885fd0d9e18a40db81970b66054417d8abf15712a6630086bf0c222a62567cad9159b0bec57e4abd95b60fdc56f4aa99a1e180c14c8cd1032e013404d86010d7e184457d4aa58056343c301829919a2065c0268add01962aa455e8af90516026c30086bf0c22341c5524a8f82d22a3a55ec603005602d4059851b15dd2aa6301829915ba06cc0a6c2fb1601032e2d98b0d1a1a335a015c16300562aa45718ab11a1e180c14c8cd1032e013455e814d01362b3c065414d829a343c301829919a2065c2ff86d10c32054c06e8a9e957b00ac5548ae31562343c301829919a2065c0268151157a026c5668acf836e2b5c1458b04959b180c14c80cb81962be255ecaa9032e16cc2fe86010d9e1afc3148611157a06dc6888abf959a344c5884abd8c021afc3088197009a341c552814d955204640d98acc80572aa40a6802b03762af2015c02b036e)) (q (ReplayFast.packedGroup 6 0x18c436f475b861e1d6a33ec4a10b8917fe64284408a97016c02c828f89c2148a04dc28f01350e5e0f58396814b0294051855087930f242a585ff0cf907560ea85ae99db05ec1974ce98b2616a2673c5a50b0930fe2af8561187d1dde21a84930eee118214dc1a90535337627084fc99af0c3c046827686bb0d741b6802499a32cf460083a31805332e03582449993305c5c1825b1841330e388853f0f6d33061318b72997f01ec03b84a1092d32ee2e7839898ff076c19a45678ace185c2204c598a8a3162635c21509fd316e38686fe972733a416b470d8a7a1c325b1c21104e92d66361864919e12d3e03c8b59169e05a40b58b92969f2d6403a8079169e059c5b14c598a7e1d1262ac42508852e6e03d8077093a2e6a61fc44305ae18a43444bbb80ea01e413b4b9b885e12625c5c1bf19112c661858b1896ab0c1c5aa4b5980ea01e403b8b59177605b45c54b6b8a7e1bb25aac07500f22d523d5c77b0e0714fc38146f78dee14fc394470b8f5614fc3854b55856609da58cc20d04f12c5e21a8498962701d403b8139027a062a32dc65b0db51bae18386ea95b3010404942698c9209a416d4ad78d3e132256ac709061e024255fc4d1098103460688abb835202e255ccb83005e2e9255bc3270cc7198433186490d8a30fa36ac6d50d812ace67e84888c3b18742fd8082853701e414d80b8955312840c947b38afa17aa3d7c4e70f53168c2c2479987f2142c1c5478b88b2101c199477788061e62170c2c9061a0b82350c4c70d3e1a8434186c5088e110c1d0855f0b511dae32586628eb712b404681948e6b33cc393c4c90c4a1b72375c2b306691a9e2e785c48c4f10d424a432f81c2056a10cc2190c4a2aa4263878a84331ea43ad86dd04321ebc197847f0f150cbe3bb86eb04321ebc3d9806f00da189c550817302e21cd407a81bb0b9e1c9c1828471065e1dac1898cf28c4f189c35384c68f53086423c87ae8eef1ea43bb8aa90f1601cc037848b15571a4c5734aa9843211fc3d747a9955612842d982190f5e1d0e2c387428f330d1c1cb4381811a09ea1bbc37700220e023a1c5cd0b891c260668092843308643cc42e78d06110210cc2190f16174456c8ad50d861a4c10c878b15761ea43a182e70b121c242e242e780de01cc2d982e70eee0dbc559470995aa1b0c1378aa90e1118f6217839a87cb0c5c18042e780de01cc2bd85b307362ada10ccab90e1201cc56a86c30d2601bc56c863d07ca1d6c54b8777093e1b2c312868304de18840388aa904321bac0468ad7158d0866037806d02e603d4393821905cd0f96037807300da2afc2458777093a0e6c1a7836f07ca1d0a588c12f161b16942304b058b4a0bca580c5d3057e156a57fc2bf04392bf62bf84ff09fa011c1a1837895f70b241714af986de0e72578c6550c9633ea577c5a5025e0bca571c5d10b892b660768ae315b21d6a573c69f098d2b8e076806f00da2b8c37581730c461b1456a4ae381da1ecc2c881130e4e2b7e2d68add8d86192467d4adb89ca009255fc06f00e610842178abe95b301bc0388ad50d8609bc341844315af15941814ad5991a1eca569c5d319812b4614d831e959f04441cd4acd89ca138c0124ac7888603b40ca8ac583761332561c42f09252aa6037807106162aa255fc48d0eed07566818326838f07540e380b8957b03d40b94abb80de01cc24d84a3156d2ae63a187a98a7a1ea255bc77715672a5c3ad4ab18ca2187a3ccc7990a761ea2555c30f0e131c2429f87a895531c9c552c2c506052a8e0f3824e865b0acc1964aa180de01b454fc1bf02e12a6e32a8a998d8a16b254bc42509192a3e24f8498951701040484a83805e013c05e8a8302c62a1666785f4950705b40404a81805a030c1d3806094f7129c0ca4a77805a0e8c1c583db00c1123e0d680e502b503a624780e894eb039c0ad41e98b0a07a401284e3043d060e0c185c48a33009c0b480828a2f145c28c85848c2b12ac2e245fd86960d242c241fb83f617f430a4a738cee0de236bc3fd072d1b4e2b983988da30b2416f46cf80ae06cc05c46c79a12020a2aac5550b8904b602b812c8ab315642e246bf8176009c02f46bd816e107a35dc4a90b891ad618782788c6706dc35a41fd83c6093431981fc8d730ce41c446b7808e0de20c6c1b300ae0632176c1c30106336c31542e985da0ba42c246b585463162359c60901f11ac616282fc8d5b0ff419546ab87fa107a352c0cd03120fbc04846a3867e0de234dc02306f51a5e0f4821e8d1b0a8c18f4687999e146a33fc5f90c8a046a33dc5f90cf3176402f45f1819a0fb404945df8bbe17c2321ccc300bd09fe13f86428cef0d141a185848ceb09fc12c864383c6190c12646338c6618fa339c625098d0bde069841e855302fc154808085df0bbc2bb82f68cd719cc1c5466982163152333c06d1a15058e0cd81628443066c588402b80da00aa032c04d00c90186026806080a30144110408580da0212126c0710499054e03781528717014c1c5408180da02021e4c07307910e260298388871b014c1c6411d809e0472090c04f0241048e02781228237013c08d43c780e60f1a041c06d0105196e36386ba8c9f1b1c346463d8da619fa310c6d30c41001e35f80068c671afc319460b8d7e182a31dc6cf158515c636785708c6b1b3c33c46318cd2) (q (ReplayFast.packedGroup 6 0x2c9e07a8595195906960d280b89643164454d4b07862e337a56ec211089d2b5610884fe957f03d4557c67b088d20160df816e8f5b14ec4ac478f8a76268a3c4c1a503b91e16504853b14150fde647844287930fdc1e44085817a0212068c29501a11d960d58abe8ccf009c333470d805e1d92375c5d30dd51c1e0668ad482c7013c0b1402b817600aa359c5b31a1e057a352c5450e19041e08382e081d306c4074467f807a1a9233cc06f00e22a922f2c5e5188519de2c085228b37160c17a45018086045a26bc59b0b2a1664536428d91be265c07a880480a307841468050871b10bc24a42ed8b0a19dc155c4e9004907b60f6850084d7129c1878ae28137144404d409f8162027c20f41e589520e6a0bbc425088102fe21282e6810b00bc176405b8b5e109426b404b8d66183a000c2ab00aa000402d87848003000402a805700b62ccc06b805914f20534155839f071a2c84017867907ba0f9c1f58b47067a19fc59c804b0c1e1c1c0cf8b3702ee33b2025c06d00b2015459e80af0096005466d857d03ca078459f8b3b049e095c1358085017e2d02383c05b00aa000402b8b33073e053453c838d164219e41ee867f1672035c05880ad023a114455f8b488cff00bc06b819b0cfe1d9233cc39f0162027c20f84d90cf10e36058809f00120fb420f8ad50ba20e342e2405b85560e7c058809f00b60e9438380bb0182309c5c18beb07da136420f4707800200a402f82ab074a0004014839f016202bc04f805b00b2015c02580150bd6336c6138c09176e19e426c80d7083e0f741f383ed186a2e0c19e808503ca095c1278c168cf3015400080ed00ae0522155c05b0e0e309c383800100b60aac014839f016202b404f801309b2107c1ee83ed16fa02ec02f85eb19b6020c0b2816b02b62f4a320c3a7160d0aae02d82ab17cd129618b845a8557016c02b82ab03362ed2155c4a5073e02c404f82ab083e0f743838001018200a402d80570096017c2f485eb199e336c3b2816316ad1296058809f073e0aac20f870700b60fb461342ab8e0e00040608029094a0aaa2b6c4d515c5129633c862c855713143838001018202b402d8013038605945b4816702ca02b404f80130012024425283ed07d219043c4815d013e002404883e9094a016c02a82ab0f1e15b43cbc4cf09251e3e04f800901221294571478980b601541558aaf15c5190604f81650012023c0b380c1005202b402d805900ae012c009826d04e2056c5ec8bc7179e2f5c5e58baf0676190406b81e50bd51d960b6876483cb01c40f2857c8ecb02f40414177815a004c0bb815a871b005c00484a307190bb60b682ec8eb313f43aac57f07351b5602d80590b42148a350c5e50b5d19ee344862905b5135e2f2844089872b74653445b8daa33fa1c6c4a506f100061c680550002133c5a44001871a00041d1805b099e30ba000c38d08b6133c000814317d100061cf84d509ae11d461480c10002005c004837d06f216241ee83ed0b8a2f045ea867b17010e361c68cfd0f1e130c3508789070e14b42c987650b521b0c34187590746119c3aa4759871a1a843c48cfd0f1e14b402a8b4a8eab111c3aa46a188b60e34261875919fa0154350878596960e845a146a18f1e0e7c02a844d16961a84241475999fa0e7c02d80170012309c22684831a2a0df2261c7070986016c613470780b601545a246a18a5a1a82261ccfd08b60e7c02d80550e0e120c0a184c316891c1e226845b871a116c02d8ba7016202b45d484cf19fa1e3c296852f0f121e1468a84c088b7346422d467b82d219ea22dccfd08b6015402c8b27071a11ac3c78b310a1e1a8629787891a2a1e122a5c5a90b621b0222dc055165e133c02a8d11165d0e361cf80b1015a027c02a84c50e0e33f43ac8b2f083e0f7422d8483097612a4217839b07ce0dbc1c68b2c88b7015402c8b27165e016c5958cfd073e005c004846708b62cc41d0850f16520df42a586a0871b015402c8b2700b62cac598838d0a1e1e5c3d64759898a1c1c02d8055168a1c1c02a8b4b073e01543838059167a33f400b80090742143c5a1844d09060df468a86a18f5a1a843ac4ba389c213fa3cbc52d0a5e1e5a292cd070b8d0f3632482da871b0cf41fa80b1015a141426084bf08a212141e6838c8a4314942b985208e0f016c3838ba31a330e945d2470782861c1c1cf8cfd00b6120c2268c27984e0e9c1d18c30984f309c1d28c2a8e0f0e7c23384c3073e0e941d1805900aa005c0048c2b06fa34541208c09048608442ab8c390a221c1a261c451098602c404f805b00ae2ed45f3841f018234645e980dd0442184c2f7805f004e00b45be83ed184d34665e08b230162027c20f805b00b22bb402a849f19db15641214bc1815a33b233dc0270cf6020a5b4c15b16bf2d7c5e0816b16d12d7e0b6816716bd345e2f28c629a2b16842a54d138b22171a636c5d318d92cd663285ae879b0f341e347a7862e3282383c7a70a7e1c1a592c33d078d2c8e05680131969130e05880ad00aa16cc25f84c2963f192416a4b1d95ba16ba58dcb1d164a2c6c0b48b22963b2c7458f816b16692c760b681671639344605880ad09811ece3d980609a1b108c64a4cbb8b3e32ea53bc33914ed32462ce8c909a17172c683c6730db933f605780ad00b2015c177859f19760c7a67cc32519eb) (ReplayFast.packedGroup 6 0x15cc6cc40a381461af253dc1d115c629ec0c885b301fa36ec0024dcd89ca13fa6beccb5015a00923d7cb59191910de2d2843689af135c6be434385921eba0d6c317035a33c20bdc04502f60de41a184989b9712bc3134cb397f22e0c12f8c1690d321a429e885a854f32cc1534927924e14b44724dc986c610c41cd4d4f991a1b0462287a699830964358495f8a8a14fc4a544cb8996257a606c6c30c92353a5f8cc0d19822fc26dcc07b1b71360e57e8d831b8f0fec61a4dc58afe2c426e1cb171b36125a6a7ccf1109112ce2ba8d4e85270564259425185260942673c43519cd32de2e28cb70321370611184969acf02846b340a59b4202942ad4dbf814a36826dec04709f9079e0f382529b7706bc65a4cc58322065466280049b730d040124db781ae04726dac4150e111be637c84989b670a8c2a84db1862e0c9a6d7c1eb083d36b6250843d02b234d46d5cd61093134d62508d83092a0f540ac81ea955b2ab469a8a04832f0fec0cb4da19b42156a6d4c5ad0d8231142e382571aa9369e2d180af0b0936962178d829b47028c050831e966316945984d9f89fe160416f45f185960b3401240af859e367a02bc059015e015a020c0410be1367625c842f1b393686200841e9b3f0b440124c2587fe107a60acc1517aa0bec6124c478b22311a6cec4b9094212640ab8d9b87fe13020f7c1ef0d7a09526ccc2f105ea06cc18f4d9793c20f1451f4d9582aa02e20e2c15501fa07140c54d93817205540c54d918b4a10e416885849b1f109c64a4ae3894e2b8a6c6c12f05dd2c4658884829b170c5c17e4d8983520c7a6c3c1910286064a6c2c4ad07e1360e250849296af33c418b8b569b032d6467f495f926a25d44af8d7f870e30ba02bc057015a0c7c17744b3887a125209ac4b3026a11826bec593146511562cc8454955b109421389fa8557139c15544e989d2009222ac68b188a109c22a85cb02322ab26bdc35f073533ae34784549533174c67546db99e62a6436d4d798406084c0124ca98b4a32a26bbc53f12f535d645b853f14c535ce2a1853b117d35c634586c0956716642138ab30b9534a66948a649adf052c0c747278e4e172a6b6c355139535ae2af84889ad30d540bb476b8ed60b5a25dc4050975311e62385ac9acf02d420f4437886e1612642c9f106a232140bb4d6586ba13f26b1c5971341358620283d49abf0d446314d4f886a3532687cc670b5927964f285450a7a225a4f2c9c70a7e21f2458c9e51a1d03260c781930192024a05fc0bf11611ea62c484e10f5122c66a7853d0a7e2202441c883116134b610b844e98fb0d9c27e473b9a5a292237cc4050981000639d80010a7e1be2281c4ab0212140c56c819295572aac63e4d5d82120e6a5daccff1769356e03b807503252f2e5e583f09ab30a4c1274d5786820f526aacd550a7a14fc4464d55918215144f94d159556121a688cd111a29354e6838d129aa3168c11684e10a3d353e453854513ad33e667c85c8872f13942708396910714fc29e88829a9b148c28f84090655352e0a5848c9a93198419448b193ba15144584d478a8621a26a2c4e509f913a62d184e90b09350e29f88589a8304243ac4d3f89ca081427f4d3d8b22164c4f74d3b8ac22cea69cc467145d0bb62d182ec8bc7178c2d54d3798ce33fa68dc2a51a3534d62118a229a67229c2a18a409a630d542204ab783762ada697c5490b2e171a696c53f1151229629d853f114934ae29e88ea93ab14f44ea4d298a7e22e2557c0c9011d180630086c08a2707cc1a78aae89bf137c2a485129a4f14fc50f4d2592b2217629f885c95b7113c27f837315b5224e4498d250a86284a692c53f1127224c29d88968f7b1ef429f87e0918729bc29f88c29a47168c17a4d2190b214fc4954d1f909214fc4694c9d89c2168c64e4d1d9a3a14ec68f4d1d9a3a20ea68fc5430f9d347629f87ca8b3f17342cf4855995a214e42988550a86247a68dc1bb06510f5e16083d68b3f167c1cc48538a7614fc429480d901a14f440d47c3903614fc3e14095807e02523e0c53d0f81344629e853f1115279629f853d1099222668889e50a86150444449e5916a15144f24d198a8a204268ac8bf0a8a27c2688c53d0a7614fc4424d0f90aa15144784cfd807e0242674c53d0a76271266fc52919d132b607a8b40993b08b42914b41987e2d02647c01101212f3e15b8bce98f731ec527854113b931ee29e853b13b531e629e853b13cd31ce07a8c3f079930d65a183d4984f0fec1ea4be991de14f448f4bd9991e11125ebc54113e1100e1a3840307a92f4e29d853d101d2f3e1088272879b0f342d64bcb881a0542567c4a906e22b3a54cc59115311a9e18386a68e77000439d4bc7835e0c7a5e0c14b15492ed66748926975f10dc0124ba98a7629125d3c53b14852df615b827a96d303b40a58192958f12b436186cb0d061894563454b89be164c2a54b5798f21ac25a3c31719fe31cc3584b4599f6327467f4b43869a0d0427e41ef83de079c27f41ad98f617220aec36719b903960d680e502b92d062d683f78d86192434183f6967718dc2d74b33837e05d233dc67b08850f361e686c2966310e42c2445b8626116a593c423164d2cbe29d8914802b005405782548d4f161c3534b2d954a31e46784513870e144a595c4df0a9214e2594c35518c5)))) (q (q (ReplayFast.packedGroup 6 0xd6c1b586ff0dfa02bc2d1858b182a21fc2d9842f093a16142398b3098d70d3c43e8c1510fe167c44581851119312e0e7830915a530d660680af19513056237859f111621ac29788850a5a221c66e84670d451b4e2a6851e868b08541a282df0b7a1b4c27f43458b0213fa0e2c1c50b3e222a0e2c2c9038a0d1444341c5838a2222606c4e70722148a1a2c6fd0dfe164c294852d110a21ac10a82df05c613fc2278d3f0b8603b41ae836901c221f45718d0111010b8610a8d3f18a213fc1718345008a03fc012411382260b82598c45109ce15fc5718b31184e124a598c1b11b352c8e2c985490b8d2b8e2bf849509320d346b0465b8cb6172a1e9c40507a50d0e2c683428393072418e821c8f93150c3e44adb857e174c5d1855b08021544150823c86630c1c15c85d306612b660238db8830b345c6464183830a060a0e9c02901b2059c060815303a601821c4c3f5067a0e224afc3c1019e133c61247a9819a0fec1f4809100220f4a36ac6d50cc10e3624e838c8ed7319462141e198ce310a04dc3f903c2026a36ac26f05ff0b1417f45ed8846114a0e0c0c1038217b403046bd81ea111a02cc5810ae60bd202ac05900aa0afc121466b858a16c22ddc49d0b8914462e982b90ab5140e048827a89970c2c64943cf811a36121cbc30515a50dd624d8dca81371444335809a86c7066c6db426984ce09a46a4430d89ce0caa149c427029e1222128c4fd1a7e0d72111c0f519f507c6022837883df034c67141eb994a07a66388cfa83af1dac6d841c589c231aa000c001061a002610a8d9e800300240008195861e02341088b7c8003002420a800082ab01d403d83f0825301dc03d8498824b0b0411e40fd8b4608b409982f4810f02bc5984001801212b4000836f1a8100060008009018e12b469f808709fa15fc2bc858109c603f4092802503d601dc03d80a7044632fa07ec08709fa138c2c0857f1a7e002406384ad179601d401280fd032a13f40aa84e319ba103436b81d6810f00240638d3f06c2021c2bf8581038a04946dc802500ee2a3a092c4ad01fa0a4c0ac80eb093204a409283cf09810716043800906c2031c0e28019014e02ac1cb81d6838b002404384fb06c22b6c27083ed081a12f40e281d7897e37120e6c12705e9065607581290905021e0048d3f04a6021c256819500ee01ec0538dc30156029c25f80a9063e01dc60a41c787ce2a3a0cac4830012031c69f8361004a03f40438589087204a40578b05166203ac6728bc681930dbc27e40c786e634b2043c4ad0b120c242e98c4b0b8a13f41f681cf198900262c48009061e084415b8bcf09fe09ec2bc808715c607ba058c5a3045a3532049c0c701250296271836309f9028618481d715a5027e12486b08027113c27f84e306f1002669f80090026071c0528cdd06c6027c2e8855b0a9a153c20e8db5186a112422684cf09b234d40c586bd00ee2c8c6ca409f8012029466e836309c2071c69f84490162153461a809f173636b469a80250daa367204fc0a5016215342a7854719ba002422684490b12004c25580a1174607cc1b184e1038e34fc06485bd0b6e368404f870905ee027401281950315032627084ab0b1236ec0648bc7000a35f40cac0e70b0a163c6888da91aaa16b46a78c0c8163029466e8009089a112400984ab1a7e0d8c0e3855b0b6a16f404f8dbb0192009407387a8814b004c05285d10012162425580b10ab6151c6888d55188e0c5c43440a5802634fc0ca85bd014906562c480090956004c6dd8001014a16d40e38c41032a113c27e839b0b0215cc08181e8832b004c00483630dae162425580b1014a16d40e38709089a06540dd814708ce073412182451b5e016427d8dad0a06163c68884b91aaa16b436586251a9e132a0e3c3751a5902c618485d3160202840eb84111b660cc2009c251002613941028229059e07c2009c2bf056216ec004844d057e0ac42dd80b105822b64004837506c631dc00c80130822071c6c9486992be21a263bc1eb186a1af626c84cf0316369403b8d7c8b77113c27e82330d7902c612882c10012107c1ba836305620afc05580b1016a02bc18f85bb06c60dd40f5812705de08cc27f8a7b8b0215cc17945bb89ca081411481f08a0736ec2818025188231da0bdc147048100260048cdd09fa16042b9817b0b7617442ad84110aa236cc67045bb801233740bd80a50b7a16ec2c48afd1a8a34b422784fd09c615e453d85730b02015c6ad80fd004a01dc03a8d869ab7015c2de85bb0192356c0f4812702aa32d617a82f304560c7a53dc3090ba62b8c05241d3998e17aa0bdc009089e08cc15882bf0d7a13f2004c1d30ba205ec2ad84110d4615441158009002f0514121400983a601040e8841d001231841a7818b002e02cc65a84cf1b05005e0e88a7b1ba10026004801706f129ee0c580771ba6062a0bdc1d3057e0b0456c8a7b0562129c630834f00ae375c1bc801d09c62d0c27f82391baa05ec6e84dd583a237526ebc1d1001600ec0228dd58292062c0958dd3196929ee253858914f537466e88d549ba7055c20880b89ba3344464680bf8d8602fc4f246a3974613841168dcf042e1a8a65bc1b7063d074e6aa8d11191a1b2c339888281430c242e98da10142074c0668cb69b9f168c2914dbb895604246ad4d9989ca082427f46bd8b02) (ReplayFast.packedGroup 6 0xb2411682f105ea303409986cf1af20492106c30b041a1b4239ec73d16f62dbc12c8b76897706c425d45838aea160c179477981ea328c223477599ca0c7a3b2c313188d1d862558d5c82bb05740004757836e13023a9c0cd011d1d262c0857305e11d161088ba28e830a8c55d4729818a1ca239ec73d181e097c5fb473d84c6096c5f94725860a324a268c4d10e491ce61ff87648e530a1466a4725880a3052201c3e708051bf60db86fc8e430674141863a8dfb100426784c08c030f9c37e432f95e20bfa084c109065d0b0616080cf04890dae66f860106d51c6618b897c8e230c5c4aa436b89ba0daa381c95b0ff203d446a46fb8a82222a373c0af16091b8642d8b948ceb031433a46b586721e6228dc3d51ac20f6405a815b0929134e0228116897f06bc0754469897e17fc05c42498a8a21ea113c5991ac507766418c54838b17e4322851a815711fc23884b88047008c1be409d837e329200cc0190e9202ac2d3809d0002071429581dd0a5a1c2c5d181f3042a1bdc11386e118e61c02113cb6b0a7e31cc3ae41dd8df614fc39e409d8032104c04e8b63038902762098248803302ac00c852f013a14ec39e409d8032104c2a0853b0e89006600c807500f2077439282270e66027415b8bbb04ea0c3c0f986e9029e2c1c3d2422796aa02720eec711013b1c1429f879c8033006438881c501561ca43814019813a089c269846900ee002c00c8117094201d40c8830f03b911a60058019013a134c08b80ed01561c8435a81f305b6193430b86e7075e33743bc852d0e72084420981c4875f002c00d821f08d20eba373c75301da0d3c22346b58016006404e84d3022e11ec3d544d397361b9c35a4227828602720eec7290389027611387190e52134c0e280a7013a2d540ee830f0e81134e03d80770936134c24b474180ea01dc5544729893e10542ff471981561ad4381c7190eea1dec20987390a5a1de42708ad50e051c66055852f08261ce2373c0ab0a56104c3ba852f0e711b9623a81dc8d6b1d0429e877a844f089c3bd807500ee062c38c86e6844f01d403b818b0d6a089c37287190e51089e03a80770316089c5b586e10e930adc5b1422797362d3c11387490a6a1d723a4ccad01551ad603a807703161ad41138b4f0e9214d439447498e321d245cd80ab195a1d5a3a4c0ab0a5e1cf42a084130e891c665a78535044d1c4603a807916311a9639086e50e321ca41e2822780f601d403b82270d4a2f0c0b68b608d6b1ba429d86ec8d4b01ec03a8077044e2e42295c4a906de055223dc07500f21ad2234c00b003608921d7c30f1775092615b81c598b21a940e24225856e087a055c469049202ac00e852b08f611a412483af0e9202ac00e85410f420da466e846304490ebe2348249015600741d7852b88ce0caa1d7c4a9075e0552234c47b0f6e11a429585ff093e1c422ffc5b30156029c03d80771b8114ae3db87930156029c3bf84bf0e221d84212807b00ee14ac37885ff029e14d45ed45ff8de201e403b814f17a114ae2568155069e17fa23dc0ab003a09242408471065511a612480ab003a14ac234847b065514ae20a852a96bf0adc2ad47118a7a1d22295c7490a7a1eda124c2490b3e017438882b716c61e8459f87b10a561cfc20985410e912cfe11682428e23167c661409f8ca2027a0ebc2c503ad09262cf8c6918ee2d8c5af80790f6e1ec43888b3f0492304259fcc6918ee2d8c38887b704922cfc03a807918e1326e10e813b82760bba63bc59f056e330a608cbfb0a1e30425afcc9d18d122065af88808b3b16741cc4b6380ea01e45b146778aee19da638c23517e131ae0b481c2967f01e459f432d860e0cb2291c22d0a4616041784c698b3e1edc29d87a08eab08b415b823c851712a41b7875515f1005600a828a8bcb008421d8a8f0bca124a62bc35f07a20fc2104c4e504122be216bc2c701de0b5a58fc3170daa36c2015cd09005513e63548b1f0ac613e260ac49118ad2efe27c856305a926564ca80f510050f6e1ed806495170fb454542b1856208ac1214b8f8b460be230ac58b061e18525b3c45906451a6e007869a810f021c0124b5b80d608fa176c0af05d911ce25684a70942274a1bfc37f08e60dea2ddc58b0b6616ea43ec59518d1024e2cc8ceb19e500de01b80928e1300fc384485b96b6216c43e4b6587d200f43844b5d89560e6a5adc16d10f92d4e05d806096630a7412a433387fa0cca55bc22d0479223662286911ad6171a442c88502d6059c5b3488596ba05b45df488196a62e640b48b8e90fb2d940b38b5a90b705ac5de4081804e020208ec0dd0239213606e81528383066c0e046ff867a0fd41c546fd87f6355a2f2c1b102b5145650f847514b50f3618382b304e50dae294851486b70c1c54c41c58b3e222c60a81c510d614bc2968885110e337427080b1014a1a8a0e2c6fd0dfe07141b5885a838b07144268c1510fe167c445835b00d6310c36186490b2a1bf437f83cd110a14a4443822d048211560f98cf0879b01ac27e8d2d1a7e113c2c0857309c600940f98127079a0bcc0768313156e05221b5c06b057e2c0412181c90542103c64d435b8b3e222c1ad88870a5222141b4887d069e305443f85e518c50d6e635835b06d61bf437f85a3045a02bc5988881111a305443f859f111611543608c429663)) (q (ReplayFast.packedGroup 6 0x2cec36186cd03e618841378631153e0c0c194807d04e91b56233846b02b60c3c36a899113fe053c40c499188d6119c187899502b60b1407a8827084a26442d786c30d0605dc59d834f03e613dc418839d106a13842a58832932314bc29688310e8a20ca36ac46b061e2c8436a80f5106d1b5623584671642283a0fec53503f90c9e36a8326929b1a0c56b49338e8a255246bc211056e113c2ad87939b3224a45544777829e2c7a0b7c99d101623940b789a68dcf0c9c6818cfe8437086c27e4275848e09d208bc0210022045a075c13301d51af629d893a8c4f24cc297896c896f14ec0c2416f829e03d40b7421b959a086c227446d88da24ca25ac14f0f250a7e05480af053d12be63084d2853f169414f86e6891f202c297883e84eb0a9413a436b8b260daa21ac26f06050ab60df8db082b711bc0ad424d8a660932107c847195a287a0adc30f0b862dbc0ad848f096e12d425785a5086a170c094830700ae32d4156820e856b0d543bc415b856a1ddc247830f095e119c0ad830b060e167c4f389df102627244a688f313220d5435e8c8a856b1ddc2e1830f16de123c25b84b5095e16940ad843502520c2c1838abb00ae32d415682c314ea2c5c1078d3d0c4e16b4361864905aa07cc18382b51ac209d40088706841f0c1c02b830f0b86179405782b50116083c13a46278b4e23bc46b852f0c4d2aee18384350b8604a42d2830f091e2dbc22c822d00ae0bbc17a8da30c66160429348f58a7627ca3bbc48f0b860c3c5b784b70b4a0c1c02b8cb50b0229d416782d1162e1ddc56c84fe902b205465689ca8eef160427e4627918a23d425288f2891f10d42e1830f0c4e123c58683b50b4a0c3c2e18627091e2aec177822d0eed2c865908160960f24543ee81bf119d2aee2e18627060e16f46828bc70546156a0f4cabb191a1c0a0b7c1e902dd2b4629d8988856b2b4414c82ee855b0ab415a846882b7119c0ad451b83e62c1a0adcb6115ba2e141ee8435061e170c630815b0682146a5c8c1671b612e165b083dd0b7a3664108844f06da0adc3838aa90ab52df61a7877896c3119c2a0853d061e0c2c2388b6096f71fcc07a89548d7b320c35e4b6f88ba123c3134b6b942e32b441f4b61907606145318cad1425058618b82fe82b7056c24c40e781ce05825a9c42708a52c962ca84270b5235c42294741974e2922080c101021a0092176c12705d9067e0cc819e81a7034c3a041d38332074a2e3c5990b8d2b0e24e8c568bcb0f442f2491f803e247a259c57f09652a8e1fa8b2491a70ed446943958ad60e52048c5d301212a662548d7a9517009c5a945a18b42303226bc5a709ad24ae24e8ac292530334545491f801a36b2259c43b096524662d98ce689af164426b41358b4a04d2470c33f06920e6a469c3fd05ed12ee24884ba833f02f4635411d833e0472040c25b01010a7614e8aa2868f0ed4629834706560dd435546b587421ad22cdc5750b350e562b985810af20e523f0c11102060aaa0c2ca9911a6167c494892b030a07866d88d03191906162cf89291532234c49581e1094a061448f859f125214bc23788e0830b06140f0c59f03c224a20c2c18512322a6446981bf0fc2167c5b04b63824e052239ac3170e692a664958cbb12522c042a381851aa62462483ca990a210786483818503c224625b0c46f000114962a38524958b2b1419848fd8b320c5c3298cf50b9523c60768d6e8e8310043a0418588fe061449446a38d4633720c2c18508ea23f20c2c18516c210544784b6186a210644704185830a11ac4834185830a24aa5afc36f19b9008e0238023043d05be07a816e969f30645c2825b18452c6629d8d469577257407a87fa95532cc413a40cb84222e8c0658bce953310041838a9915a6034c3a042f789b20bda33ec5b30cf90b6616282d8948f2fec17d8bfe944b14ec43b42bd83b20af22f0c0530bc11d263a4851e93eb0c5c67943bf877e0dda15ec2bd066921f60cd81c290f7160416882cf1ac91eae2e68b5e8f430d9c227479d8a52164c2fb479399421b6413786931955056e0ad81610362124a3c1c07d04b62fc23c0c5fd06551dfe1148ca88c3b038c5d745bb84560c6c6c644e989fa138c5e5434385920d0c27444a38a8214f45324091860e16ea01ec03d0121112e22584a9094611e44fa44a38a7a128a1cac5fd0729128e225847914dd112e30e84a314b6112c23b8467137e28dc43e852f0a5a299466e8a6a8c3b127422584a909461dfc6cb853d08ee119c4c989d110fa14bc30e89e88eff12a43bf853d08ee264a3bfc49d089612a429e89d90a7627a466e861d1a7a16a43618693090e119c4e8461d8a5a13f427089ee8bc31ad41fc85e087b300c405e81690c3a054a1a6c34d07b11dee1078b7c885b10b421880b084a3094469f8acd06ba34b2172c30b0be20b922b0c2c902160b8a1c7c2c915dd027e04f85910b26291c2ca8a250ac20e3c367c22d0a4115862c886cf122615845228593148e269c2978d3b03e607dc3aa88aa8d9f16442c98a470b2a289411681248ac316442c98d51148d04961648ca8813f16542c985910ac2163c3c08a25148e1e0c092891314961b3c5d18cdd03e6011c1168745040a30344558025015e04cc16a82f30c8e0c4c04f46cf8b222ea2092c5910b26291c2a6854f0f06165451287810b1e) (q (ReplayFast.packedGroup 6 0x2aca053c0a7063d07ee038806d00e62dd20f4cc410735021e21b808683c716cc2c281d5887a10ec01241bd81c614020b9c0c30bbe2a020b7cb590b51039e2c586ba815b29d407380ad093e17942f8405f8052030402f415b87461ae401683da8243086c6cc835c81f715dc2c0851e81ef03dc4f38545116d03de2a186fa81e735cc6ba409f82960c9a04ec2d1023d001e238830f000e027c04e80ef8b7a03ca04fc46b000e056c23880fb01ee048404f8a3d029e03d411186470c9a194430880ee82430484003847102b616f4524853b01e6290a090c0fb037e253409080f701ea3152090c0fb037e001c0ad847108ce28140a7800708e203ec07b8b1f144103ee0ad8307061e03dc00380fb12e21fbc2328951024225b415a846c824303ec0ad8307061e001c4b8846512a21fbc07b8b7d15b903ce15b80f30ab503ee2388007060e03ec233895a81f7001c187830b060e03ec238814f0ff103ee2388425087e1c0c62a80fb0d0103de238815b06160c3c00387e31222053c07b8693190e119c47f40f7800e0c2c183830f08d623543f1891b0d3e322a079c30f042203c63c98adc81df05844028a5c813f119c506409d907a14ec4224007861e0c1c00380f1013a027c07780f30e8a1fcc2978b1c81e7130c3fa40ef82b6027c04e80f1000e03bc58e83070a5a14bc07b8121029e03ca090c74512d903de18783070b7a235c4bc40f3860e16f43a282b712fe156c2a384c7111a1a72077c09f013a03c4003846b060e03bc296852f12ea1d144b940ef968a25da04fc15b000e03c407780f719f6191c328869108d62b7c2af809f029e2a94246853501e503de67d8b8b0c9903be078800719f618a4366830f08ce32345a0881c813b119c078800701de33ec326861101ee056c187816f013a04820b7c00701e20c3c5a0820f0ffd04865a08cfb0c92198440b82ad140d03be0ad8307061e03c40038467168233ec32386510d220b144a887eb029e03ba07bc0f1000e11ac0ad830f060e03dc49a896b0fe2118c0a78953084a33ec32380fb8d22122207bc0f1058a001c0ad80fb01ee053c09040f781e2001c67d864d0c2e03dc235815b061e200c413846310321094222834f15b903ee078800719f6191c328846b061e05840b780fb106d05be0788007058a056c090c09f172503ee078800719f6191c32881610c9a184434880f708d605cc03e89ad08c603ec1f08a97141d03ee078800719f6191c328816102b60c3c23188150b860d9c27440f781e2001c235815b061e0c1c07b8973106228e40a78cfb0c8e19440b08a5281ef11ac183854101ee24d4209894481ef03c40038cfb0c8e194429d846b02b60c3c41a80f3029e28ea079c16114b503c6235815b0616001c078890b08ce23e4079868118a903ce2e1830b02b611ac00380f301e2119c07d890b11f2053c3488a97078603dc361862102e601f41f083f111d903ee48588f9084a0d3c22286170d9603de646891c81e303cc0ad830b060e03c446581bf02dd03c6079830b060e001c0a780f1037e119c4638c5518ea321a078cca50c461a1462a80f108ce231a078c46701e103ce079830b061e0c1c3e981e10fc903ce185830f01e611bc3ea40f3861e0c2c07984670fb103ce187830b08d60c1c0ad87db000e315430b86cb194e1f7c3a284b7160d001e097830b000e11bc0ad830f08a20c1c0de80f30376051c12581d503c6053c5d68b3701ee035c09080290c46183c30986850c1217bc07d8065074e05da0f1c8db0a5e14b44868745121d07562d786c30c4203dc0a7816f119503de5d68b3702e2035c09080290176190a079c30f02b606f40978007061611bc183845101e607a412b885b02ce09b41388bad179a2f1406b81210066078c0fd40f3825e03b40a4830f02b606f41858467000e0c1c228825717622ef406b81210c1e18242eb80f70626092c0a7885b119623dc46d827103aa03cc29781ff17b9092e003830b060e0c3c0f4c7d31a9e1f9207bcbb101ae2ef40768be305de0bec11a8be117ba09b401986e101ed06f6073815f035e2bba0b7c1e1122503c648083170969001e233800681df0c0c373848a800f0c1c0b7827512b205bc235815b060e0c3c13a895312a21fac0f486d50856157c12b8a9b029e03bc078872f0e620b1417f83030512092c003848b0c7e197430c8693049a1b7434f8d13099206f418c46d58abe0c1c18787eb029e0b144ac8a9b0a6a0c0a0f4c30702de0c3c13a815b12a21fac0a786d50d8607a2373c53512b107a62d3830f06160c1c0f446d58d26122213ac30702b60c3c0b780f50fde109413a82c50daa07cc2278ba309fe0d3c3fa84db0b26159a36ac307061e05bc07a87af0ff509d60b7815b061e0c1c36a843f01ea2dec3f7842504ea11bc3f346d588ce0c1c0b786a18f5a25522a5c3170dcd083e209880c82df11bc162815b061e119c0b780f51a9e202c417842504ea20fc107852d0e8a210a107c4250b5e2cec36181f30d0605dc1a7839d09c2083c2a5884284eb14bc3508d3083fb20a429d882a82df119c187816f1a9e20720b7c6d502b6119c0df81e1140e1b540df81e101e2056c18784670616095c0a7827502de06fc29781fd19e2322432641fd837e053c1938315058a26442d6855f15ae09bc349830303fa12324c8c1bf18c909d60df82c50b5e) (ReplayFast.packedGroup 6 0x3534057822f0316009421d81010d66047a144c019015e04bc577829f063a105c05c4069991a1b3431886c304de0c5c3d78cc10ca5010e0348475008501a6021847d00d20c9417584d7072614b44cb899f081208341444409884614b446f8c430d821a2c284866a87270bac0348325008626bc5088a2b18861b0c3418d5f082a278a192c0690a5214bc4cc82eb0c122682175c46b008508766378d908277150c29d88ba808704ec192821d0a5a26a423b813b064a28241758a270846294c0218973043a164c18b8393020e245462182c5188e1b0428385b0872704ec19282eb144e28244188b27122a0834456853f149d0c962fe821c85d70874296813b008611bc4da8d4f126d087609d8069008629846a78978827704ec237821d00d214a4175847714350bae29480690c1228ca10ec45304390a8664686cd0c621b046228591054220cc0f08b2102ce2b7a150c9f5055a208210ec21d027611bc29480690542041c48289f50db21a0c279847711f50a8629480690542245c1068543115d0a86294806904961f7c10685430f99092e2c881bf062e1c9a10ec043027611bc294806912c608742c88529008601a421b854311a20834433421d88ee255a09dc0690a5214bc4dd80690a5e14a40218d4f127103ee03e82768087010c09d831b063a03ea0f7c411017103ee00c8b01080203ea09dc043057e076a021cb010032010c17d813b06360c7429a82bf0032100406980b9019e0b0412182eb04520524086821e8087010c0dec72502860e5a021c01900860c3409dc13b1601010e2d38043090504ee15f81c9043a0c9415882a10275010e03482bf03922c042d2812f0b760c946588c4b057e006429a840103de02e412580cf0582052402181bd0d2d0c9600c81ef04390c7e2a683930a390c3618e831b023106e60dc82a68317162c21d84888233103c20d80b8822b128c4f44105822a041207dc41d0171024e290851f080e0c32034c069007308b42d18019025e32a42618d8d007203ec033854f04823624021814880d300e408c8069012610441924093812601a401c843d063e18cc2044093807201a40c5861d0c32046411680930c4e126c25984570a420c9419184070925115e2a7854d081208b400c849b0966115c25884f50889115e5e38494864b08b42d18cb901f6147c290856b0f01062e0348039023208b42d1840906260c9423a8147027e051403382f501f6151c2a78c47178e105422b8b4101ea123c253818a80d300e423e811880730afc59f8ab7007208b42d18019039a10240e4806905560c6c36980b882330464291822d087a0c7c31b85f111ba14bc48a463791b214bc481431f91ca14bc49141198a46046418f81850a76240a319c5470ec9046608c85230c660c7c25b4633863e248a30ec9610a5e24c22e3c9610a76259208cc22d191a1b043458c450b221b6c2e383130a8e03ec08c852088af26742978a1682330e0c5c7811908ad185e16281f30c6d148e29186170c32187429786bc8c3b1024189897312c2341c6794619927e14bc4bf461780d62cfc15b856196321582291c52308120c4c2d385a3045a00641928483028a04fc03382f501f619dc057854711c2311c225452388120c4c0358324881308b42d1801905e2148c17780fb081204ac2a780b909eb0f5c0348b3e887b08b42d181cd003210f2192c22d167e090415281f30649114e27a87ae887b1634164821305e20bd4155812b0879024e21385a301261604229460998861b0c34184f389e6318a229c5910b46373c28f83830a8e114c3478d12886f0b142118436820b041401243438b4608b40e6858d04260d0a049c42705e20bd418981190125073616881cc8bfb164c68745098846164c28484528be3168c36d8d530a8e0c4c3a443258cc60c922b0cd7710c90c7e11685a305920bc417a81b3063e33641518b3f07721b3a21ec7751b9e17f405842138426158216fc30b0592132c21e82de8bbf0c4c2ebc1bb0661076e0ed821c8b87023425681908b0b175463f4381895a0e02196c31306590c9e19389b28aef03b4216c75b1a360c1213cc30f04f107a62bf842c80ab01540f441e380aa078a0eac05503a9021e02a808682030154080412180aa048214fc055053d0bb602a82ec8acf01543f040d380aa034a29ac055120d0f5e02a83d689df015443d42e580aa0b92274c0550c390aae02a82aa8987015461a434380aa0d0a25ac05519a5122602a8da688db0154566446980aa11a20f7c05503dd0b8602a82e084a30154128446580aa36e2057c055015d118e02a8d7886bb01541ae429b80aa0a6a068c05501a1111602a8632887b0154334420b80aa082a05cc0550171009602a802488770154620443789de13cc2b3442b864a091c1528cd687e321e41e7c53f13790e06187808d079e064c1e18d4a86cf0a242a18a2484f3023413c42bb8576263429d898e864f14ec4de42bb8a8214f44d842af805a03043d941a580aa023418282af057612b43ad8193081a069202bc33906b1015602a8056831f127431e418b831e1c1c0c54319861e09ca182c30f0701025e04b806085f70c1415ac10f19250a264d8853f10e509d61b784a90eb109c61688aee84db0a6413941a580ee0692126cb8302da2faa125c5b90b820cd210dcbb917da2e245418baa841f09645b641ff829e))))) (q (q (q (ReplayFast.packedGroup 6 0x8262c484ff0af21712103c0091161080e07a8c3f07ee16a20f1c7c10f9d00ae01586be831b06c405c4125837e24b208fc9c900fe226207fc46d03c503de07f810b0049031e1038024815303b4053c39704110116528883d037e25f2004c0a90b3e011408f80f7042a002427f80c705c616dc27180a6808b083402280f3024a03dc1a184150905049607b820b041a0114079411393f628641c3899a81ef167c10680f7041a01141a28d10821f1c64533410594d214f44f640f781ee0116106811318a2044c10a810f020a0d0c00485b715f601141b080a7082a0752053c0ff025e049414f8229014d043e0898c510226085457d810f031a0114009418d895e0a82089c0a90226047e09282290456087457d86d101fe16dc0534113851211d40de82891112004426b85a90d823114089856104661c2c1538d2f0f49044e0878afb0406324c2de80ef0426044c16481bd0876118c093811f082e1e240a48235047206341774289911210542d3828909050a9e53289f5145908ce29d8543118227d4450421d840606f42c6838f024a04bc1158233046a36241538149043a029e2d282c9037a1634109838f025e029c65b808709d200941a58460896712cc63c8bd6896731e453144b1903e0e1c41c42e3842a13fc2c082e289272ce42498be4893314ec5244495892a126450a44af98b2316a24cc35106aa279a24ac35306aa2722249c3a317cd123e37c8494866b073c19a418d8ab6105c20682a3031a12fc05c445791022c6c1d1888516a2115c0b48b8c88af2e5c1d18b98888f13941ce40d381a61baa21ec43d0a1a143c619443d9806142c60540d396aa034a145c029004e2d42104c28b0a560dbc2548dc9179600fc02a82090ea50d2621783490682126221bc5930b2a258a0b0c161172233ea219c7cf01ea225a208c7cf01ea1042105c52b021e082a208c475112d0d7662a817701da0d72207c11104890f5e2d381108243048400043a988fa0002172cce9195a2f4a103c20705c90e5e1b7818e84170dbc08280ef041607921c8c387069e0ea21c0c47d04610d262178dab07190446209800082070444081846c8497092c48e434787462d2a1a1c2150f410c961b7844e820b2be429581050515069618781a485eb16645a9408181760202178c49f0bc90086010891e8557138c19240ef88622a62065c0ef019507361fe834683670a943c14141818a1c8209bc08b0ef502a605483970e4a0afc0a08b3e81530b242d1822d05e20bd40d980a915f6336409b823a8153168c11682c905e20734053c0a9014d073616485a3045a0bc417a81b30eea0734109834308c60aac1a4868d0a4d0d761a78380863f017412042a1842a0a8417180ff04a10b9e18382e185661612166c369089d022618780890ef509b6136823e801f003c100850284ef0c1c13b83cc8597284c656883a8587347442a88928543160416582cd06ba13f2147c58918d90a2620988888493151429e88ba848b03bc15b8add042224a413d42318b4e0002105c433041508be117886b0a7a21da117c53f0a8a263a102c53f030907c60778bce83ab169c24141cb89c20a3c19f8d4c826b07542494131842e0814012410589c61394082403982662c12008c01108fa004423a8038808726dc29f88748073169c02180010022174446b80430022169c0008135082a07c42e880390ab610446d9855104560bbc09f824280731044021821700720064119823907ae04c427e84af025704ac0e541318b0215cc236813105e907c60218011082a00e411785a70002113c1a781f11aa908be2358010826b168c66e84e1045a1a8c1b081351a99072e0e5814883e307c411888b113ca108c07a87c50a7e208a09ac4e1045e169418f8019082a107457e843701720e4409a423184621b0c6468d5480230044021806b04920adc108824484970c5c4664249802211bc00884130496135c124424b8022010c66e85a3045a0ec414742499a1e220a118c683088e2792117c5a30a9e08c428f41f1991a1b0c17389e4807334fc00c82c9042a314427f82e309c604140f84011808608bc01c85a700021024008846709ae08f412582890b5a1b2c31282a10492264a150c52d1086322c52b424b808600e411784090b4e000411e82a1049610f211ec2b701de084413982990479092e161824b1316151443842c38f7e15143fe42a18072010c008822f0812169c000846709ae0b0c296840f0542245c18b8d0a8023010c00882c380320b2417040118b4e010c01c822f0002004449382c30a5a114e4ce8cad10150b0e50d8cad108500462d38483025e010c22985910b5a1b0c32485a709060044271801315aa07cc2f3831315de0b0c16a88b088a710dc53d83130bcd10f6496853d127510de27e86b709fd103e4a4853d130110262e982bf1b7e2c021c9cd67193109de67e8276864b0d8427e422f8b4e010c11783250905034e28880d306b50c9600c8275814a0dbc13a84fd09ca0402117c467008600e411785a700320c941b08373015e34fc654802504562bbc21c84bd196e2c42192c12f0b4a00e402185a7003213f42bf858109c632a4179822b0dae2c440db82eb882e103405c4289930a14b449f422f845e0dcc1b0840d051108be09784fd14f60c6c6578b008073169c021800119ba2e8c01c804709c2168c00c8483014a) (ReplayFast.packedGroup 6 0x300c2f585db00ad079e12d826317f6079c5f742d18336035609f8bb2819f033c06a8242833b06740cd8c0717fe2ecc22e86fc854f11745d941938326091c5e04119858a16bc58e8b3b02321b3213dc211026909960ca824484bb12b41878743022108fe31186110c96199411f82da820b0414536411983e618c42bb409f813e03b467d86470c921944330842b0d61027e256808d061e1d6c0c981bb013d0416153810519e2192412e41058232260c18b81050d6209bc12ec66104ba0b42082c1f3048e098445e810505a609e413d425d8232260c32982ad108209745ab826505d1097608c89830ca60974174c8bd061e0ba4082427b8232260c18b89251082058436f827b03ae06fc168c2d114a90bae18b808d05d21984324826f19f62da417f42e99b62194c0dd82a50b860c140a5851a85a3105408240eb81d6000208ccc4b023227b4168854511790b460048925058a0464056835b14da091c18982fd0caa18bc32586df19f609ee679827b08ce28c208cca690a76297c3d88039882a00e408c42a780122492145c00903090a0624883d2846f0bac007409b87060a0411b8239087a2fe4604809b18710a065a6850b1695094624284b882eb05d442b423f84ca0ca2113ccc10bc5072e3418649054d06b611f81ad1262034c0e5886e835b06b44d241cb8a7e268a0d6c1cb044e0b1418b8251035a17240f986d90dbe09bc31881611b16194c4008247054a096418c886e84a3072c4d08549134508fe00488d88397072c3c7899e82c318c4314862f02c1085e2d58cff0b2626ea100c28b00c107a64dc89c10a9226f20c5c4fd09c6309a058c01100b3168c02c822d042e147c12882810ec2085c276857b086207a4058818a83d307a42bd822d042e373c255858b05a2155410083b9047d0806276820111110a06128805908920a02168c4ed061e2222140c4ed0b16085c1168dcf01620cfc1bd848907660a02128c059001213b41284217801213b410b8251875e11ec44442178afe12ac2b3839b09ce13b410b837b06fe0ec436785470a7615044ee8d5313e5085e27680b18112222202cc4ab016215fc02c81550ace2d7202cc0b10afe2b3c2738579045a162c02c8b1305d902c610b836506be119c05842178ec2104c0f441a99ab233da096c0b9025a06a42c140bf8f4202fa0eec325017d040e5b1802481d70da408184fc810f02bc01280870d6603aa0edc5b3093e1a9a099c1dd099103f62c281db0b6e0ba2075c2d101d500e607e813309de094418680388233085c15f806b03920ac408c421783960d0a07ecba3042e03f21a1c2bf160210042a88db30456326c15840fd845a168405780fd026104ce56d8b01080204cc15584088267085c2d28131015e04cc6d982f28397168c66e822d03950cd6192813485df0d841b980ae85cb1b7c67942d9908a03d450e427b943203d44204175913203d43e840fb81f60b640f9827b04e601f4123817515621ac207dc6470c9a194430886b102ea091c07d42e386aa239a10ac2151ad90b3e24e842f091d07661168d22821b0b3c3bf40eb887203aa024c067009102b637581d90159022e005801d06fa0552024c08b021a0dc402442cd828a051c3ad42cb969600ac5c142c985660af6184833484ff33ec47882fe801f04d413f821d13d20044007813504fe08744a3880f057a276c0df854a857b002409a827f043a23bc10e813504fe004440784750406271210ec009026a003c13f821d002214f44bd84a319fe1b0462282c9055e0c5c15e42c993ea207a15ec6db12050abe36186cd0c9209bc3188160843b0024233827f026a08745f4427f8012150429d89f30a8614ec15785410022003c67f827f0d9a18c415e801119fe1b0c32486cd0c6209bc0b08c6712890af615e88c4855f11d40048541055e12dc29d8cad138d0af615688ec855f14ec40842a781ea0b6c27b8bd884ff33fc36686310d8619243f487d70ca636c45a38cf1018a09fa150c467113d003e09a82bf0ba622241e6830706b60af4007429f801212da144c2bf156d003e007853684ef12741a440b58eea02d41168db3199a08dc0a6404d809a0aba119c3a10bc102b615c827680ef01dc056423183320f6210ec2e5059508561ab83531339084e03b807b092d078e184867c826b2e8c05f40ff88ca04d205fc1e3042a02fc227830f056e0ef413640bf842a0b342278213042a0db41a781e3002213fc6e685810ae602fc2c48021094217fc07f40bf817e16ba10ac23103c5084e1c081e2841b16542c9876c83c7078c1668adb0022085426b85a90d961894106823304260a241a7839d088e138c14f89ef13260e1c592874f043a276214fc53d1312211c6458a5a8513135c2d486cb0c4a084c3648603051214f45358c3d137d08ce106821503c60b34008844f09ae16a43648603069e08cc4e8828993de30f44c94249848a0c42119c4c5087e14f428a420d848a002456d8011042a135c0f182cd10d2083427f421d8202063a106c5a90d821a2c36486050d8609bc10e849d15c6052c106421d845e0924119821c8493092429e85451142363c45342338a7e21fc26f8886843b27ac4eb8d8f139d085623381e2842728a44b48c8b1049083618b8b2107ca312429981848417109c33541e3848a002400889e51162080c0f1853f1a31040e2bf810316b9)) (q (ReplayFast.packedGroup 6 0x2ecc06b811a80a700c4016800d180a007c601833d07ea19bc267804d8796003460280cf07fe107c1ee8251078d00c600f8c03001a30140018031173900b600f8c03001a30140018b9d073e0eec016803188a211741c48065176500b61cf800d180a007c60183f500a601cc0018b9d019e30041ff83c1167a30240608a7719de006421e85e9033a18ec13e80b9036206d45e48bb302ce00b200fc003019e005622c8407099e0ed420f832b0f1612e424f88e11922120a006c00d076a2d9c603400d80c62dc400f8bdf00062e740b6804d180200d400a83dd00622cf4668800c80c70fa4031406598ba0d8a031c01f17be033c00a83b5064611ac355401f80062e740268c01006a033c5648acb003e2dc41fd83e911a60bdc601839f078230240328c0b00c61ad2032c3e907f6154c0c18c8f07a9018e1ed8b3c803f051c00f807d167a02ec0918b3d08a201346008003173a300c66882010bd219b466786b90132301c6db82a6803f01340a3801f073e0c8c668401f800601345ce8063179205ac0a38b3d180200d403d800d07ba007a031c4d1180d017e23a8376805f000c5ce802f038a020a027c14717bd01361dd840307f60f9c00a82f717bd007e0018b9d179205ac59e80d9019e07346688a8b0bd217ac0d38cdb003e054c2428196803f000c5ce816b019e06846038bff080a0a6c068801e807b000c5ce816d005e2ecc06b819b007a1144026860b01f210fc03b83dd0e1a02142fa84c50c6a0f042418aab1546300c6488332809b000c5ce816d017a033c2fc862d0e1a21f41ee83df098a30041de82e8807b000c5ce83630c1e336c1f0870c80630f741e183e707d201946008b710bf217ec32285dd007a00c45e4403d80062e7406c819f0462345408e80d48063000c5ce8c0703621244031845108ba0d8c5d94015802a01dc59e4015802a300c0018b9d009a17a42f7866d0bba00c40b2816d16e21ea42488c068063033c02f8c0118121ad46058557033a013c5fe84b5007a00c202fc3410502301a026c00300be2e7200ac003173a2f2406c8167033201dc59e802901820054316862b0bb2331c0308153009a334200ac077167a03040018b9d00522f240cc816707f60f0c06781c3098a107c1cf806103a617a42ec8d15199e005408e8bb3036a301a03bc95f180d01960018b9d07ba0fa402bc70d16e1005606784b507f6015c5fe8015052a291a02bc003173a03640cc861b02a6121406784b5009e302c02b8c5f1805015e0cc806f00a60fe4394404f852e0a8c5fe803d17fd01362428c4e807b03141f94031835e2ffa00fcbfb01022ff2001c003099e301a006ca8b01761b1a001c00315922b2c0068bdf030205fc0a28cec801b30240068b710006059402b8c01009a0e7c00f8c030672051459e8a8b0cce17a412b866d0f32302c2ab81e717f9007e5b880bd006205941cf83b7167a2a2c2f58cdb07c6020a006c003009e015c600804d15922b2c33f8b6502fa061c0bc825717be17142ac8bc9033230242a98bfd00de302c062828502e608cc1104003809e033c00183e90079000e026800300d62cf2001cb7100ba013c02b8003003e00340708bc9063e0024121806503160892032c04d073e2a2c2f58cdb0176015c600803107ba020c0b481c68007000c18f80090a01013e09c8bb3180a015c600804d028a0ed459e8c0307ea056c027845100ca301a016c02d1806013c060819b038233bc53b85e9087a18ec37e831517fd019602683b518060fd402b8c01028a2cf40168c0900e60e7c03285e90cda1bfc21e86fd17fe050c5ef81410aae2ff2032c0651679015e1dd804d838e051459e80df1802062403b8057009901de06f8c01019e0f7401e80a316e101360c48117037a04e45d980e308e206b4026898b024a1ff2026c0df18021144026833905d9013608b84510216051459e80df180200b406080610bd6176c2f4818901da0d6421184430d021a2c0268687179201dc601845115922b2c60385ed0f1603a42c78517012501360a28b3d01be300401680c100c217a431a811701c6301c0558485093e2a8c2ff8c0509760f445e480f700de03740ef804c822f06240678145167a030406f8c01005a038c001811708e204e45d9819b0d5a300c66880610bd2069c31a8c07184a0f746cd80ab036212145e4884d154605a460283e916e106260718acb028a2cf406082fd030e06243a142fd81be30040a28b3d005a05945b880a3010617e42ec8cef1811028e06783dd07be359c05184b51809038e06f8c010006120c0a18451028a04e45ef8b3d1766030401682fd01c6018217ec003028a120c06f8cd10247116460340df81be000c241812307ce301c2e683990aea02ac6cd81b1151d048e06782e881bf037c001814502460ddc238800105f9048e22881391766048c0e3c14317bd048e59e83ed16e21afc071c19b0bd2333c09140df81be2ecc0708bc901c6114408e860f19b6000c63083dd028605145ef8b3d01820fb428c8b7081c7000c63080e101c6301c0e384b885fb002426942ed98060cec1918c048007033c001847705d33094603422198060edc59e400387ba11346008145167a10fc0a18bdf0006015e1d38c0880070304174802d00c217a42f58ccf0bb6015c1ac8c03066e000c1fe832b08a2117c1108bb285d300b41cf83b500c2) (q (ReplayFast.packedGroup 6 0x25c64680090e5a01fc2e9806f00e20afc33c8b2d0caa07cc15e864b15b61bcc11180990ec607dc0488712813300fc04b8c8d0f45025e03f80970d8609bc004809904de14ec04240998cf21c8a04bc0090b121b0c13786790ba61a4c310806f00e601b4038848b0e3e078c3718171060206ec18983310dea14fc042c679030901fe041807f0d85020e02b803e80ff09bc00486790e2900fe2cf80830dde00fc39b807f0f222a8430f86510109020e01f859f0e6e002439580830e1e01bc0388679012e2cb413780ed03e6198421687470a7a1ed2041c59f0105024e2508191071a06ac167408f836e11a2040c62f05c900fe01f847f007e01fe03f80030f3d00fe039806f007e023c049877d01021d7c54b86990c5e021633c80848103023c01f80930efa01cc040848708ce1dba040c03f011e024c17d80810e55024e0048092812f2bc433c4093812e024c38f409788f2120423885cf012e1a643178679012e1a54327871d0e2e1c6c686859d0431025e0378073152e121c3a8408f807e1e443b884710ece109c03780730012123400c80818d3218bc33c403f8102023c004807300e200fc00c87950f1a19e432b860d1656324410c403f807e01bc036809703b6214c68e86790cb2184455e84791125025e0698888807f16cc04b81db057214446cc8dc701e22cc401f81fa812f025c29f80930309025e37a80938cf209bc573408f8612173c2c3867c810316cc04086ef09421ed429d828f0f3d0206040808580121caa040c0810e1e020e29f87b481030204048875e810301bc0368abd0c3e194433c407f8a761ed203ec385079101ee2e9861480ef0b5400c406595262a542e2403f819a00fc67e808f07de1a9a031cbd901da06940f98bbe80c300442d54057802216ba029cba3017d013e2958274809b084c07f4047800600ba01bc037005d010e1088265026900de2cf8001048a00dc66e844f03e60fc40088b59042d00de2cf8001048a08bc01b84fb03e60d3c2cf8001048a032402180470f5e167c1e74037869e34fc2cf8001048a094c1698ba315b60c44117836f008600dc15283ed07d608242a980470e7a2d3c00881e8808f1efc3bc886c8087114c4e04037806e201c3f388090b2e0c5c00885e2806f00dc0218597062e0abc67c8c8d03d100de49e8cad125d00be017859f05a626d44d98011168a00dc14684751a6e26a201bc9b51366164400885ab0d8609bc6c081f3006e24dc1b3803b8ba60f34123832d0d6100de4da89b30b2200442d586cd0c621b0c1378d8103e60c5c5a38653044e091c152831910e500be00488de803b144420080ca803300740698018805b1a0c349802e803b0614597801d122e1d1400c401d803a00442cf891a803b14142cf891b176a1b04622891d0496328200cc20510a1005e101800c80272c3c1d18b08800b0f7410e40038832000c24d841500261e5c5a18004802710bc57e4005882a309a001c0050ae613f420a847508fa005c1bc801d18c213fc23f800300020024158841d0a0204ac0f74005882a11f423a8afd08fe000c26c8589002613fc27e8c61000a06f41d4850102920afc07e40058006006400280b5037100662c4847f075200dc2b6401388fe11f4000800309b2004c00c80e50291004e2bc84150b12160423a847d007629cc270846b072a0d342678013002230da009c0ed08ea105423e801303e611ac23f8aad005a19ec5028a1d1392044c1e28c2c805b11d420a847f020a11f4009804708ea11ac23f847d082a162426a802d05ba061448888f311fe24241e28351070e30ea00cc475082a11f401d801303e615e42c4858114e611ac27284e315fa11fc00184d90032027401240478012238a00cc4e1072a011c10680090d4a00640b7404780ea1cfc22b86f0807734b423f847d0002011c56d847d08ea11ac2bc858909aa00b401bc0090491005e6de84fe800711f420a8589000613fc22785790b0215cc01d847514e5000e20a81f3047208d4108847f006e005c23a85d1099e136469f803d001210540cb847d000600040268053009e00441268ba480a72f845b9816d173d013e5c0811f009e01fc12d88f301ea2e82027c8791116215c1a88abe809b01340088845105a204c3e883c516fe304c12d8c1c809b305c6108b8319922ae414382a8807b06a41274035832a09ea018c57f09f60e6a017c42506b900a6256830f011a064c13c401f8a66005618b8c46801b00344488a0b0f0a14f413289c2801b14fc5054003801a000c0678015180d003600f8bdf027a00bc5d98c03001a30140018b9d167a00a401e803500620e2201acb3d006a300a01ec451180e007c39c8bde806319c432f86130be6025c6db402f803e013a016c56d0b8a1734241401f8062301c00f8c03005a30041d08c08805b301c1ff802d099e033c20f83dd00620034602801f1806000c5ce83ed16e202f40b6803d027e00bc5d9403d967a00d61d28c088063301c0168003173a033c0188035167a00a406080610bd6336c1ff84cf083e0f741f68056806b033c018813f176600b40068c0500062e741ff84cf083e0f741f68b71017a05b4017c02f007900c60068c05003e300c19e83f500a60e2c01880c1018a2ff42ab809a80630034602801f18060fd419e802d00623004267804d0c1e17ac0018b9d006a018459e82d1027e) (ReplayFast.packedGroup 6 0x1fc19a81f301520b6a042c009119201fc3f6808512cd01fe043807f0002258203fc07f01161b0c1378649001223242a1803f10bd01fe4a089670a82151403f89608117015c4b34087810e259c04589610022002446489690a8633fc42f86c30c9209bc2a08941007f33c467d81f3007d022e4b3807310be14fc4b240878fda0024464896708ee021665680b48107169c075407f806a217a009c013010d01de009826a80cb004c62640638026246201ec0130b8900ae10a802e8053167c03180770a7e01fc015803d00ca015c3618649010633c467d81f301da069409a8028810701fc004803d00ee00ac48681951a5501fe29d8076807b00f44308d4f00c901de03280570d82311401e87a712dd01ae67882c5010100a6032802b0022290467f8b451b021b0c07681f304de00a44ea403d989600ae01e806b005601dc01e849880d711fc015403d80fe01ac02b8063055e00f40fe407f8056002403f80090056150420a88ea81031b3431886c304de36c432986751b1501fe001890c80ef000c521403d800600ae2cf802b007a25c4035c02b0012232c3f78cad016a25bc008853d0a76250c4b6846716be077421b81f302dd00f6004803d0032209c51e8057055e018a01ec03d00cb1d04524853f017e22a201ec0111a6e018a015c02b00ca00f4451854513a6150c51c87730071019601e806500062292032c03d000634ca01ec2e700561dcc00480190b3e00f4031801106b60c7418d8d8103e608da015c59f007a015c365862500c600ac2f38313158900ae03b8009005601ac032407780fe167c01e8063001201dc040889d0bce1dac18981bb15fd02062cf803d00ae1b2c31286c304de018c008854310520b145a28d810992059c130830280ef01dc427407f801201fc0c2853b0a7e243400e884e80ff119c032406b8b3e00f40318591002205bc0f98325001d01962cf803d010614ec29f8065003a0212032c59f00fe00f2023cc2916920e8c617403d8e760c1c170873b0012244441680630572174c183835b0dd60c4c0dd803d140a119c51184b901022bd412380e7015900f607a80fa805708144274027894623d44f440238012248a009c01300d62bdc0138587005e004c2df85890b8216e42c5802315da0e8457481450906051c09f83bf00ca114455a8a9d07ba033c1b18a850e19009e2c485870b16106420a802f15ee0ddc57480110929004e015801315e6011c2df85b90832106c1ff80270ab500ae2b7803d0ad200ac579845d05f100f62b7803d00261064579802b0ad2366c0da82f8807b2bcc0098419008e16e404d855a8057004c20c841b15e60ffc02385bf0ad215bc2dc822b0ab6009c23481b505e5009e151808e802729e4009802395e6161c2c58459099e120a009c023005e16242c583770025008e017801307ba011c2c4858b0b1a009c57083ed151a00ac12b826300462b02013c4150b0e162c2c485bf011600bc1d28af30906117402385b9082e0f9c1f680bb0ab62b940648aa7162a111401383f516060a0c0d1803c8177011c06180bb150d033e57483ed1511004e02e8013019e190453f40cf87420e9453e40c995222a341d28a70808f011c0088af6808f0adc2c3858901e500be2cf802e806f109432d402f805e011c2768415057500be01780c90012033c29f80371095033e01b8184805f032405f802e8193032402b86cb0c4a14ec26389aa8197152c0dd80ca819b1b6c18985d70ed5032e18b827e81930fc405f8326818b006400b883080e32fc4038820f16f103063248222817f07c415b8211048a0a645ad8000802b152400a40bd864a120a05cc5b304ba008409040b5817a256c05a895712ba165c05c8d0f001902f605a895712ba165c05c800d1a4a14943d540b980061a8205ac95910ba14ec499403d807a32f2055c03d0af9028e01e85708137102c3ab409998560d1c618409786a60b8a040c0810d6102164478cad0f8d01fe03f8a00810720ac6568a0280ff32b441440778a862432039c21100a5018e041807700c601fc455406380c629140398a07010a0654656882e810b018c13d8a4480c7169c0318a0700e701cc23b89a680e701cc041c59f149901ce03f8073115501fe29f8a4a80e700244898083105e32b4503807f00e5020e2d3839f000201ca03fc211066901ce522853b1495018e52680630a822762031c43f0b4e018c004807280c7004420a8a3f0a8622ac2d7830f011a1b0c56386a90c921a0c2af8565020e244c03184f70bed01de004891280e7281c417891301ea2d04526407197e206cc12f8bf480df0064162807680db0ffc0c64061800612ca01fc0ed005100b60168ae6807b00f429d803f0d86020a01fc00904de021201ec03f007a018403780710f76323403f86c280c300fc00880610d5e1b142d74061807e01bc038806d0aba158c03084350d8501b601f806d043201cc03885390a8e35443d180970d86323204bc03d00de01c403fc26f07c901b601f803d00e601c42c98b2b00c21e8c361853f0a7a000c31087130e9a1e540ca8aa10de500f601e803f012e14ec64687ba807b00fc04b8c8d0f4600fc008807f007e010c04d8b0100da01c401e8709053a2dda01ec07f1602100469f803f0ba6010c04c807300e20aac0a8803d1835026e01f807300da004409a844f07ce01045c34099807e)))) (q (q (ReplayFast.packedGroup 6 0x11bc4fa89f6801b004402b86c30c92006422a8013089e004c029813500f6169c05e8013026a00341a7805b0052127c02b86c30d061104210812905de0dcc00a806308da116c138401580f6015c3658625002a14fc26388b2802b01ec02b86cb0c4a131c52d400d801a349c44d400d80ae004c00c89e5001a14fc3ae803900d602d2006c9e500ae004c2d38701112e00e405a800d02ba005444a400d816a01ec00686cd0c620ab43e1407b8006004e009807a80d71b0c324806a8027015c361826f0c92001c00c8d29189633c416285610026020203dc009058500660048007006a01ec008801917d1014603d8051188e151c28840518ba60cb200cc415001234dc00c4035806a091401a800900ae1b3431888b10dee000c01c8051003101ee00481851a8600d40038245004500d66258009000e01ec01180351a4101ee00480071a9e233c01a8d1e80b322c402b86c30c92115409a4051830a14fc3de8849055a216201dcdbb01d500ce3608c450d861a4c03e84870a62344a015ccff0d823114003802b0f4e1fca015ccff0d8609bc00380090fba36040f9803a804f015c3608c450d8609bc3248009000e00fc49188cf13ea240a00fc011000e2fa46c080268027007c6c540078a8200cc0098007014200ac05880510022253c4a48cff0d823114591894a80a3026c03d402b800e004c050803300a20244004802900ae1b0c349801308ce001c01588e905261f5a028c00f03e600444a78d81118a0c2c15a40339a9e0044003801308ce10fc14f82c5005605943a589d100b2165402b89ef193e1b0426e879d006616c40fa842901b6028c30380f88057001c007861700ad004e004801300ae1b0c0f9853b0c9233c40c240138026015c3618683000e0144017802b005235a405a85411a9e272a015c00700a213b41bb80111856004c03f80b50142001c007830f00a200bc250800900ae1b0c13786490022025c065802a80ff13b40088051000e0ddc01783551855014606180a08027034c0504007853e015c361826f0c92028401f807f0a760144056829f00ae1b0c32480a109da0bc4376882319e233ec00381f301da043409b875509d6004a03fc53b015a127c2d9829f00ae1b0c36680a100fe119c0e58085143d01fe14f853b00a202b400880a1040627e4048807f094a28da028c53b053e015c361864919f6015c361829f0c9233c407680ab00a202840f981a5108d02ae02880570d861a0c209802f165202b414f826f0c920044050853b007e206c25280910fed014602b86c30d06104c0178b29015a127c2d9829f0c921b340508051010a02ac0768cfa810b058404280b481570a7c0288057015a14ec36680a102c2024400880570d860a7c056818f069e13e40f98413005e1b2430180a10eaa30f44c040518a76015c3618649053e33c41628413005e1a0c5948595015a1b0427885b1085202ec56880570d86192414f8cf103ea07e40f982d7082600bc36686310142287c3dc875508ea02ac5358a5b0c720e1c640805106d502ee24f85b3010a0282056c29f00ae1b0c32486c1005233c405684f1017502b614f80570d86192413780a1007e033c3418413005e00a46b480d501a20284233829f00ae1b0c3248cf103e61b3406b81610a7602b44b240d788ce14ec51b40d580ae1b0c324829f19f603b413780a1007e033c3418413005e00a46b484ed01a203544fe812f002e052206ac0570d8609bc14f8029029e0bfc18980a10d06104c0178d690d9a05841ad80b481a314ec40d84671045033e02b86c3082600bc14f805d0d92180c3248011075a13dc67840c986261ac202ac4a902aa0152062c34f0759030e15b8cca815b0acc183826c814302b402b86c30a76150c0508009057e19240c28cfb19e2312c0e4843303e611dc144802f0276119c19988a11b3635fa050c00900ae1b0c32480a1030a104467d40bb8b2a082a056c4ed015a192402b854300122c6429d885300d62302056c6c300ad01f6360868b188a1b0c3498d1300fa0a44650407d884e0bd464a807d090d005e235800900ae1b2c31286c30c9206ec00b81f3099201ba00bc017028e0adc003826c802f002400b40a996d6248a00bc1bb0152119c0088b350032005c3e480c4815302ec08381d10032119c00680ad00ae1b0c341826f0c9200440e781bb0152150c2a080c9018605dc01f8473128a032c4f040c98c9213dc03740a983a202ec0dd81cf015102ee0dd80ba815b073c0e881bb000e02b42a180bb018722cc0f088628177319402b40ad80ae1b2c31284cd015325cc0f08a52813716d4164408b8baa0b22022c04512fa034c0794085860e02a2022c0850642299c08782c5008a28bc2cc88fd0b960a9436c86df0c9209bc0b08cf11b1620f40f9824704b20c6445b4045813600a41908a6708d6022c41e80450eed022e533808b1ae9026e1908a67021e026c5178599015a20f4004892102c21b7c2e5409b94ce0c840878085064202b404d832f03ae052c1ba8044815b03cc056897d0116299a056c5b309420c24054c5d30079026e41e80f5142a026c23a8a50813720f407a8a151a7206fc39a8a66811f09a411f8b32811712cc18b809f020e2482043c0f5065d0216004892080ff167c4b38009119201fc02b86c30c92021422a800e810b171c042896700ae1b0c32480091192) (ReplayFast.packedGroup 6 0x240c281610dbe00040078021002227d4016c4670031007e000842f0b6600440078021062e001c00d830f011a119c04f8077159e024c561818502ae04240ac80c6802b15040024007803e008c0078021002a000401e801d037e002c0048185011e03b40538006803f000400d80eb000d000600080070016044400080070006007400f800f0042004401182ad0cc21924111828a800300bc122800f004200b400e802f00460004014801f0022006c002802b05e20ab433081cb05be0612017c0010052003c01080110036128418780b900560bac145402d800200a42d98077051600440078021062e008c0008029003e00bc0b080870d12052c1ba8c970031000601a801d003e0004003802b005a00d400e801f0046003c01081bf0002001c09980ed005e132c0c24001817e004400f800f004200540058009030a0104000815d18fa00c418b82c509b6165c01b4041801e008401a801d004600bc0df808e806b00d401ec003000d00d601e80230022003c0108317006a00fe04f828a807b007c008800f00420c5c0a78087051500160028044807300144614035800a0182019c00502e900c60028104805f001416c402b800a12ca013c00513e1009600287d0804700144224021800a261a00fc005143900760028a58803700143db4019800a28d200bc0051131005600288be8027001442b4011800a29ba007c005001e174c00e8011108a026c03284b28023001400a801108322962008c28b000a004401484c5029e059400782b90026072416c815f08ce12e45ea4015800a0044014800f037a061400a8845002e004a00ac0050022005452c85d3005e00a4007809b0c2a01946428a1c802f00140088029001e06f40c28a6f02ca0b64233835b146a0c4c0ff401585ce003a009c14f03d6177c1974011800a16cc00783070ba6007401e849f0965003e00280f3000a344400287b700710036027800b800a3442003c0f3000b00340098015001e0c9400a800b048200340098015001e005c1b8835f0016001423b80570d92180c008802f0952001c116822908ce00840808102802f0034005801108ee00bc2338017045a0ccc04c4017802a0904005c00d002600540078067028a04fc00581e5002e0152005c13f001a004c00a800f00ce05140778475001602bc0ec846700362c2c02e800508ee015c3648603002200bc003834f075612c412680268017001400c80130016001c3748733037e1e1a002c147001a004c00a800f0036007c1b88aaf002200140bd82cb03da32ca00fc013002a003c00684a902aa002c20b86e5081a050c059812d03c900660088bea802b005400f801b00ae1b0c3248018803f07cc0068011003e009401584fd0062112c6c080228057007c00d84af001a0da40f980570d86192401a82d50022004c00d801f012a2e0c0128ab9058e0b6c052800b087e04c40938bb700560e4c5f5402b82da012c0b1402780222e92012c01f00ae1b0c32481f301da0b6c011c01b040d007e027800c8037006c009800f042207cc004801e8037003423a801b042207cc00480570d86192403786cb0c4a33c400580070026002458384cc80370034254804300ae1b24301801108ee119c01780070eaa0084024801a804305543b483910f35006e006847708ce1d5419980430036003423a80570d86192423b802f0026002c004800701da11340a18145092633ec583401b801a006c23a800d045210ec0778025013a049c02a822b0022004c12b800b05821e2403689290435006e00684a900ae1b24301801108ee00bc15b823b00ba051409f859b018a0e6a00bc2290b35004e00d853f002e004c02b86c304de19240058009000e0084467803f10c9008600b800700ae1b0462287a71172002c00b8013001a119c013401b8016005c0038013002200244bd81850036046445a401b802e001c0048185001625ec0348a64802f0f5c009c01b002e0084006842f0b66004c25580090046119c15b808900ee1d8434d8277009a055c26080b704aa0c640f9801e8047222400dc017001a2e6c04140178026169c0008029001a004c02b800b0012001c5f48467022a005c29e806b12f5005e02b802f000e00cc4e6401388ee0032005cc4b002e00a400980570d8619240058009057e0054006885319f6072423380ed1b36063c300892a803300240f98cf110a5005e00a8013002e2c2c15f8b3f090a003423b802f08ce12e41998041008d005e00c8013000e002c00b87ca8033015c361869300260034003801700160a4c150400b8016004c004803900b1005e15f8485002a003423384b9183e099c5c0400b802600340048007003601e40058075095e14ac10f8705057e01c200ac4750019004e18382b300ae1b0c137801303e60144139826d048e0a640648c9a80270b9c02180570d86192400684670012001c0378cf112060334011400d801a010c0068019002a015c361864904de00fc00980570d9619cc63d4013802a004c006814d00ed004e00a801300ae1b0c324847d005e003418784a7011609bc0088019000e0b3402f801706a227a40658946802f2bac03b401580260054004800701510056008800d003232b40154013801a010c0038a1700261c442f340138026003418382e703aa005c5694013801a034c0068073000e2554003800d00e6285c02b86c1188a)) (q (ReplayFast.packedGroup 2 0x14fc29d8013017e0012003c0070001000e0008003000f14ec0024003848a0c3c01d4001800e000c000800f0042004400e8015004606fc2338735003100560038001003603aa003c015004e001c007802100220c5c00f803f0045007e00f80290022003c0108317000207fc016401f8022003c010801f0046) (q (ReplayFast.packedGroup 1 0x40018007001a0006000800b000208f40154001800e103c00282d3022200e4000853f002e00cc01280c10db234bc0188ba30a263372002c0090002) (ReplayFast.packedGroup 0 0xb3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19651 : (runProg 6 (evenMask 217) (s19651,get4 s19651 0) p19651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h47 h54 h64 h76 h84 h91 h93 h104 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u91 (R u84 (R u76 Z1428 76) 84) 91)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s19651 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4993,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z891 84),Z5762,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z7589 u28 28) u92 92),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3385⟩,⟨⟨Z268,Z5260,Z268,Z268⟩,⟨(R u7 Z1135 7),Z6004,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u108 (R u76 Z2288 76) 108),Z3707⟩,⟨⟨(R u76 Z470 76),(R Z5381 u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z6592 u47 47),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,(R Z2611 u118 118),Z4216⟩,⟨⟨Z691,(R Z5643 u117 117),Z691,Z691⟩,⟨Z1764,(R (R (R Z6998 u28 28) u47 47) u92 92),Z1764,Z1764⟩,(R u121 Z2962 121),(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5024,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5788 u127 127),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z2083,(R (R (R Z7695 u28 28) u92 92) u116 116),Z2083,Z2083⟩,Z3452⟩,⟨⟨(R u71 Z320 71),(R Z5281 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z6200,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 Z2384 126),Z3760⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z5406,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1606,(R (R Z6721 u28 28) u92 92),Z1606,Z1606⟩,(R Z2662 u116 116),Z4284⟩,⟨⟨(R u7 Z719 7),Z5675,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1821,(R (R Z7118 u28 28) u92 92),Z1821,Z1821⟩,(R u121 Z3058 121),Z4688⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5049,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5824 u117 117),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3545⟩,⟨⟨(R u7 Z339 7),(R (R Z5309 u117 117) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z6374,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,(R Z2452 u127 127),Z3858⟩,⟨⟨(R u76 Z583 76),Z5599,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1692 65),(R (R Z6829 u28 28) u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 (R u54 Z2789 54) 62),Z4524⟩,⟨⟨(R Z779 u12 12),(R Z5707 u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z7300,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,(R u126 Z3206 126),Z4926⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5239,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u54 Z1083 54),(R Z5856 u127 127),(R u54 Z1083 54),(R u54 Z1083 54)⟩,Z2241,Z3615⟩,⟨⟨(R u65 Z418 65),(R Z5359 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1337 u92 92),Z6506,(R Z1337 u92 92),(R Z1337 u92 92)⟩,(R u121 Z2535 121),Z4056⟩,⟨⟨(R Z650 u93 93),Z5619,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1744,Z6926,Z1744,Z1744⟩,(R u57 Z2941 57),Z4584⟩,⟨⟨(R u1 Z814 1),(R Z5737 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u54 Z1934 54),(R (R Z7424 u28 28) u92 92),(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z3328,(R Z4948 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5000,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z897,Z5768,Z897,Z897⟩,⟨(R u71 Z2022 71),(R (R (R Z7595 u28 28) u92 92) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3413⟩,⟨⟨Z290,(R Z5264 u117 117),Z290,Z290⟩,⟨(R u7 Z1143 7),(R (R Z6062 u28 28) u92 92),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3715⟩,⟨⟨(R u76 Z479 76),Z5388,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u126 Z1542 126),(R Z6622 u116 116),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2616,Z4235⟩,⟨⟨Z696,(R (R Z5649 u117 117) u127 127),Z696,Z696⟩,⟨Z1787,(R (R Z7034 u47 47) u116 116),Z1787,Z1787⟩,(R u126 (R u121 Z2996 121) 126),Z4654⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5030,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5801 u127 127),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R u57 Z2097 57),(R (R (R Z7745 u28 28) u47 47) u92 92),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3469⟩,⟨⟨(R u71 Z325 71),Z5290,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6248,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R u126 Z2391 126),Z3776⟩,⟨⟨(R u76 Z523 76),(R Z5413 u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6740,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2668,(R Z4300 u117 117)⟩,⟨⟨(R u71 Z739 71),Z5687,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z7156 u116 116),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z4695 u117 117)⟩⟩,⟨⟨⟨Z87,Z5195,Z87,Z87⟩,⟨(R u29 Z1032 29),(R Z5833 u117 117),(R u29 Z1032 29),(R u29 Z1032 29)⟩,(R u108 Z2164 108),Z3564⟩,⟨⟨(R u71 Z362 71),Z5343,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z6410 u28 28) u92 92),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),Z3862⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5603,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u65 Z1700 65),(R (R (R Z6845 u28 28) u47 47) u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2836,Z4548⟩,⟨⟨(R u76 Z790 76),Z5715,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1894,(R (R Z7322 u28 28) u92 92),Z1894,Z1894⟩,(R (R Z3233 u61 61) u64 64),Z4930⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z5243 u117 117),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u54 Z1095 54),(R Z5864 u117 117),(R u54 Z1095 54),(R u54 Z1095 54)⟩,(R u108 Z2274 108),Z3620⟩,⟨⟨(R u65 Z431 65),Z5364,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1379 91),(R (R Z6538 u28 28) u92 92),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u121 Z2548 121),Z4100⟩,⟨⟨Z654,(R Z5624 u127 127),Z654,Z654⟩,⟨Z1752,Z6939,Z1752,Z1752⟩,(R u121 Z2949 121),Z4600⟩,⟨⟨(R u65 Z845 65),(R Z5742 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1954 104),(R (R (R Z7450 u28 28) u47 47) u92 92),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3351,Z4980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5008 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z903 84),Z5774,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R (R Z7645 u28 28) u92 92),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,Z3425⟩,⟨⟨Z295,Z5270,Z295,Z295⟩,⟨(R u7 Z1149 7),(R Z6094 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2336,Z3733⟩,⟨⟨Z484,Z5395,Z484,Z484⟩,⟨(R Z1547 u93 93),Z6652,(R Z1547 u93 93),(R Z1547 u93 93)⟩,Z2632,Z4248⟩,⟨⟨Z702,Z5661,Z702,Z702⟩,⟨Z1805,Z7062,Z1805,Z1805⟩,(R u57 Z3019 57),Z4667⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5036,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z961 91),Z5809,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u121 Z2117 121),(R (R (R Z7752 u28 28) u92 92) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3489⟩,⟨⟨(R u71 Z329 71),(R Z5294 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z6284 u47 47),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,Z2431,Z3806⟩,⟨⟨(R u91 Z531 91),Z5589,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1656,(R Z6746 u116 116),Z1656,Z1656⟩,(R u54 Z2722 54),Z4431⟩,⟨⟨(R u71 Z746 71),(R Z5694 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u108 Z1846 108),(R (R Z7192 u28 28) u92 92),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R (R Z3119 u92 92) u116 116),Z4704⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5201,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5841,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,Z2189,Z3589⟩,⟨⟨(R u71 Z368 71),Z5347,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6448,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u108 Z2487 108),Z3868⟩,⟨⟨(R u29 Z618 29),Z5609,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1723,(R (R Z6891 u28 28) u92 92),Z1723,Z1723⟩,(R (R Z2877 u117 117) u127 127),Z4555⟩,⟨⟨(R u76 Z797 76),(R Z5724 u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1902,(R Z7340 u47 47),Z1902,Z1902⟩,(R u126 (R u120 Z3304 120) 126),Z4935⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5251,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1119,Z5954,Z1119,Z1119⟩,(R u108 (R u76 Z2278 76) 108),Z3647⟩,⟨⟨Z457,(R Z5369 u117 117),Z457,Z457⟩,⟨(R (R u91 Z1389 91) u92 92),(R (R Z6548 u28 28) u92 92),(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,(R u54 Z2567 54),Z4116⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5630,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1756,(R (R Z6961 u28 28) u92 92),Z1756,Z1756⟩,(R u121 Z2954 121),Z4623⟩,⟨⟨Z859,(R Z5748 u117 117),Z859,Z859⟩,⟨(R Z1975 u118 118),(R (R Z7502 u28 28) u92 92),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3357,Z4984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5014,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,Z5781,Z908,Z908⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R Z7651 u28 28) u92 92),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,Z3443⟩,⟨⟨(R u7 Z315 7),Z5275,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),Z6188,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2346,Z3741⟩,⟨⟨Z493,(R Z5399 u117 117),Z493,Z493⟩,⟨(R Z1578 u27 27),(R Z6708 u47 47),(R Z1578 u27 27),(R Z1578 u27 27)⟩,Z2656,Z4272⟩,⟨⟨(R u7 Z707 7),Z5667,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1815,Z7075,Z1815,Z1815⟩,(R u57 Z3030 57),Z4675⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5042,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1008 84),Z5817,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2125 121),(R (R (R Z7768 u28 28) u92 92) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3500⟩,⟨⟨(R u71 Z333 71),(R Z5302 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1223 120),Z6316,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R Z2448 u127 127),Z3833⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z5593,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u1 Z1663 1),(R (R Z6783 u28 28) u92 92),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2745 u61 61),Z4484⟩,⟨⟨Z754,Z5700,Z754,Z754⟩,⟨(R u108 Z1853 108),(R (R Z7290 u47 47) u116 116),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u126 Z3200 126),(R (R Z4717 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5207 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R Z5848 u117 117),Z1077,Z1077⟩,(R u108 Z2220 108),Z3595⟩,⟨⟨(R u1 Z392 1),Z5354,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6468,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u108 (R u104 Z2498 104) 108),Z3882⟩,⟨⟨Z632,(R Z5613 u117 117),Z632,Z632⟩,⟨Z1734,Z6920,Z1734,Z1734⟩,(R u120 (R u104 Z2924 104) 120),Z4570⟩,⟨⟨(R u76 Z801 76),(R Z5731 u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1922 u117 117),Z7377,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3318,Z4942⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5256,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u118 118),(R (R Z5990 u28 28) u92 92),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u108 (R u76 Z2284 76) 108),Z3661⟩,⟨⟨(R Z462 u12 12),Z5375,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u91 Z1393 91),(R (R Z6568 u28 28) u92 92),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2584 u58 58),Z4206⟩,⟨⟨Z683,Z5638,Z683,Z683⟩,⟨Z1760,(R (R Z6982 u28 28) u92 92),Z1760,Z1760⟩,(R u121 Z2958 121),Z4632⟩,⟨⟨Z884,(R Z5757 u117 117),Z884,Z884⟩,⟨(R u7 Z1996 7),(R (R (R Z7529 u28 28) u92 92) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3375,Z4989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4995,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z892 84),(R Z5764 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u71 Z2016 71),(R (R Z7590 u28 28) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3388⟩,⟨⟨Z269,Z5261,Z269,Z269⟩,⟨(R u7 Z1137 7),(R Z6020 u47 47),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u108 Z2289 108),Z3708⟩,⟨⟨Z473,Z5384,Z473,Z473⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z6594 u116 116),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,(R (R Z2612 u116 116) u118 118),Z4224⟩,⟨⟨Z692,Z5645,Z692,Z692⟩,⟨Z1765,(R (R (R Z6999 u28 28) u92 92) u116 116),Z1765,Z1765⟩,(R u121 Z2963 121),(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5025 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z940 u20 20),Z5794,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u57 Z2086 57),(R (R Z7696 u28 28) u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3454⟩,⟨⟨(R u71 Z321 71),Z5285,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),Z6212,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u126 Z2386 126),Z3762⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z5407 u127 127),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1614,Z6732,Z1614,Z1614⟩,(R Z2663 u116 116),Z4291⟩,⟨⟨(R u7 Z722 7),(R Z5676 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,(R (R Z7130 u28 28) u92 92),Z1822,Z1822⟩,(R u121 (R u91 Z3059 91) 121),(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5050 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5826,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3546⟩,⟨⟨(R u7 Z340 7),(R Z5312 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R Z6392 u47 47),Z1235,Z1235⟩,(R Z2453 u127 127),Z3859⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z5600,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u65 Z1694 65),(R (R Z6840 u28 28) u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u62 (R u54 Z2790 54) 62),Z4535⟩,⟨⟨(R Z780 u12 12),Z5710,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1871,Z7301,Z1871,Z1871⟩,(R u126 Z3209 126),Z4927⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5240,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1088,(R Z5858 u117 117),Z1088,Z1088⟩,(R u108 Z2270 108),Z3616⟩,⟨⟨(R u65 Z422 65),Z5361,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1338 u92 92),(R Z6524 u47 47),(R Z1338 u92 92),(R Z1338 u92 92)⟩,(R u121 Z2541 121),Z4059⟩,⟨⟨(R Z651 u93 93),Z5620,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1746,Z6934,Z1746,Z1746⟩,(R u57 Z2946 57),(R Z4587 u127 127)⟩,⟨⟨(R u1 Z817 1),Z5738,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u54 Z1943 54),(R (R Z7444 u28 28) u92 92),(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z3333,Z4950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5001 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z899,(R Z5770 u117 117),Z899,Z899⟩,⟨(R u71 Z2023 71),(R (R Z7596 u28 28) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3415⟩,⟨⟨Z292,Z5266,Z292,Z292⟩,⟨(R u7 Z1145 7),Z6068,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R Z2319 u46 46) u47 47) u61 61),Z3716⟩,⟨⟨(R u76 Z480 76),Z5390,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u126 Z1544 126),Z6632,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2619,Z4236⟩,⟨⟨Z699,Z5656,Z699,Z699⟩,⟨Z1788,Z7056,Z1788,Z1788⟩,(R u126 (R u121 Z2997 121) 126),Z4655⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5032 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5802,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R u57 Z2100 57),(R (R (R Z7746 u28 28) u92 92) u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3470⟩,⟨⟨(R u71 Z326 71),(R Z5291 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z6256 u28 28) u92 92),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,(R u126 Z2393 126),Z3784⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R (R Z5414 u117 117) u127 127),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R Z1653 u92 92),Z6741,(R Z1653 u92 92),(R Z1653 u92 92)⟩,Z2669,Z4307⟩,⟨⟨(R u71 Z740 71),(R Z5689 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1842 u44 44),(R (R Z7170 u47 47) u116 116),(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4696 u117 117)⟩⟩,⟨⟨⟨Z88,Z5196,Z88,Z88⟩,⟨(R u29 Z1041 29),(R (R Z5834 u117 117) u127 127),(R u29 Z1041 29),(R u29 Z1041 29)⟩,(R u108 Z2173 108),Z3566⟩,⟨⟨(R u71 Z363 71),Z5344,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1270 121),(R (R Z6412 u28 28) u92 92),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R (R Z2479 u40 40) u44 44) u47 47) u64 64),Z3863⟩,⟨⟨Z599,(R Z5604 u117 117),Z599,Z599⟩,⟨(R u65 Z1701 65),(R (R (R Z6846 u28 28) u92 92) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2848 u56 56),(R Z4549 u127 127)⟩,⟨⟨(R u76 Z791 76),(R Z5716 u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1895,Z7325,Z1895,Z1895⟩,(R (R (R Z3234 u47 47) u61 61) u64 64),Z4931⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z5247,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1103,(R (R Z5865 u117 117) u127 127),Z1103,Z1103⟩,(R u108 (R u76 Z2275 76) 108),Z3633⟩,⟨⟨Z436,Z5365,Z436,Z436⟩,⟨(R u91 Z1384 91),(R (R Z6540 u28 28) u92 92),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2556 u117 117),Z4103⟩,⟨⟨Z657,Z5625,Z657,Z657⟩,⟨Z1753,Z6940,Z1753,Z1753⟩,(R u121 Z2951 121),Z4603⟩,⟨⟨(R u65 Z847 65),(R Z5743 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1961 104),(R (R (R Z7451 u28 28) u92 92) u116 116),(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3352,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5010,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z904 84),(R Z5775 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R (R Z7646 u28 28) u92 92),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,Z3427⟩,⟨⟨Z296,Z5271,Z296,Z296⟩,⟨(R u71 Z1158 71),(R (R Z6130 u28 28) u92 92),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2342,Z3735⟩,⟨⟨Z485,(R Z5396 u127 127),Z485,Z485⟩,⟨Z1553,(R Z6664 u47 47),Z1553,Z1553⟩,Z2634,(R Z4251 u127 127)⟩,⟨⟨Z703,(R Z5662 u127 127),Z703,Z703⟩,⟨Z1808,Z7070,Z1808,Z1808⟩,(R u57 Z3020 57),Z4668⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5037,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z997 84),(R Z5810 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u121 Z2119 121),(R (R Z7753 u28 28) u92 92),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3491⟩,⟨⟨(R u71 Z330 71),(R Z5297 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1219 84),Z6304,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2434,Z3823⟩,⟨⟨(R u91 Z535 91),Z5590,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1657 u92 92),(R (R Z6754 u28 28) u92 92),(R Z1657 u92 92),(R Z1657 u92 92)⟩,(R u54 Z2723 54),Z4448⟩,⟨⟨(R u71 Z748 71),Z5696,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1848,(R (R Z7217 u28 28) u92 92),Z1848,Z1848⟩,(R u126 (R u121 Z3156 121) 126),(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5202,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5842 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R (R Z2210 u44 44) u47 47),Z3591⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5348 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1288,Z6452,Z1288,Z1288⟩,(R u104 Z2489 104),Z3875⟩,⟨⟨Z621,Z5610,Z621,Z621⟩,⟨Z1724,Z6894,Z1724,Z1724⟩,(R u120 (R u104 Z2912 104) 120),Z4560⟩,⟨⟨Z798,Z5725,Z798,Z798⟩,⟨Z1919,(R (R Z7355 u28 28) u92 92),Z1919,Z1919⟩,(R u126 (R u120 Z3305 120) 126),Z4939⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5252,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u118 118),Z5972,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u108 Z2279 108),Z3649⟩,⟨⟨Z458,Z5371,Z458,Z458⟩,⟨(R (R u91 Z1390 91) u92 92),(R (R (R Z6558 u28 28) u47 47) u92 92),(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,(R u54 Z2572 54),(R Z4119 u127 127)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5632,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1757,(R (R Z6972 u28 28) u92 92),Z1757,Z1757⟩,(R u121 Z2955 121),Z4624⟩,⟨⟨Z864,(R (R Z5749 u117 117) u127 127),Z864,Z864⟩,⟨Z1977,(R Z7510 u116 116),Z1977,Z1977⟩,Z3359,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5017 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z909,(R Z5782 u127 127),Z909,Z909⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z7676 u116 116),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,Z3445⟩,⟨⟨(R u7 Z317 7),(R Z5276 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z6192,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u126 Z2377 126),Z3756⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z5401,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z1584 91),Z6713,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2658,Z4275⟩,⟨⟨(R u7 Z710 7),Z5670,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1816,Z7076,Z1816,Z1816⟩,(R u57 Z3032 57),Z4676⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5043 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5819 u117 117),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u121 Z2126 121),Z7797,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3505⟩,⟨⟨(R u7 Z335 7),(R Z5303 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1224 120),Z6324,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2449,Z3837⟩,⟨⟨(R u76 Z577 76),(R Z5594 u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u1 Z1666 1),(R (R Z6796 u28 28) u92 92),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u62 (R u54 Z2777 54) 62),(R Z4498 u117 117)⟩,⟨⟨Z758,(R Z5701 u127 127),Z758,Z758⟩,⟨(R u108 (R u104 Z1855 104) 108),Z7295,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,(R u126 Z3202 126),(R (R Z4719 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5236,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R (R Z5849 u117 117) u127 127),Z1079,Z1079⟩,(R u108 Z2221 108),Z3596⟩,⟨⟨(R u1 Z396 1),Z5355,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6472,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2507,Z3883⟩,⟨⟨(R Z646 u93 93),Z5615,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1740,(R (R Z6922 u28 28) u92 92),Z1740,Z1740⟩,(R u120 (R (R Z2926 u116 116) u118 118) 120),Z4571⟩,⟨⟨(R u76 Z803 76),Z5732,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1923 u117 117),(R Z7385 u47 47),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3319,Z4944⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5257 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u118 118),(R (R Z5992 u28 28) u92 92),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u108 Z2285 108),Z3663⟩,⟨⟨(R Z464 u12 12),Z5377,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u29 Z1461 29),Z6572,(R u29 Z1461 29),(R u29 Z1461 29)⟩,Z2596,Z4208⟩,⟨⟨Z684,(R Z5639 u117 117),Z684,Z684⟩,⟨Z1761,(R Z6990 u116 116),Z1761,Z1761⟩,(R u121 Z2959 121),(R Z4636 u117 117)⟩,⟨⟨(R Z885 u20 20),Z5759,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z7568 u28 28) u92 92),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3376,(R Z4990 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4996,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z894 84),Z5766,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2018 71),(R (R Z7591 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3390⟩,⟨⟨Z270,Z5262,Z270,Z270⟩,⟨(R u7 Z1139 7),(R Z6024 u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2295,Z3710⟩,⟨⟨Z476,Z5385,Z476,Z476⟩,⟨(R u126 Z1539 126),Z6600,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2613,Z4232⟩,⟨⟨Z693,(R Z5646 u127 127),Z693,Z693⟩,⟨Z1767,(R (R Z7000 u28 28) u92 92),Z1767,Z1767⟩,(R u121 Z2964 121),Z4650⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5028 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5795 u127 127),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u57 Z2089 57),(R (R (R Z7738 u28 28) u47 47) u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3456⟩,⟨⟨(R u71 Z322 71),Z5286,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R Z6224 u47 47),Z1182,Z1182⟩,(R u126 Z2388 126),Z3763⟩,⟨⟨(R u76 Z520 76),Z5410,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6733,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2664 u116 116),Z4292⟩,⟨⟨(R u71 Z733 71),(R Z5679 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1828,(R (R (R Z7135 u28 28) u92 92) u116 116),Z1828,Z1828⟩,(R u121 (R u91 Z3060 91) 121),(R Z4692 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5052 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5827 u127 127),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,(R (R Z2161 u46 46) u58 58),Z3550⟩,⟨⟨(R u7 Z342 7),Z5341,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z6404,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,Z2454,Z3860⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z5601,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u65 Z1695 65),(R (R Z6841 u28 28) u92 92),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u62 (R u54 Z2792 54) 62),(R Z4540 u117 117)⟩,⟨⟨(R u76 Z785 76),Z5711,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1879,(R (R Z7310 u28 28) u92 92),Z1879,Z1879⟩,(R u126 (R Z3210 u118 118) 126),Z4928⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5241,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u54 Z1089 54),(R (R Z5859 u117 117) u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,(R u108 Z2271 108),Z3618⟩,⟨⟨(R u65 Z424 65),(R Z5362 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1339,(R Z6526 u116 116),Z1339,Z1339⟩,(R u121 Z2542 121),Z4060⟩,⟨⟨Z652,(R Z5621 u117 117),Z652,Z652⟩,⟨Z1749,(R (R Z6936 u28 28) u92 92),Z1749,Z1749⟩,(R u57 Z2947 57),Z4594⟩,⟨⟨(R u1 Z823 1),(R Z5739 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R Z7445 u28 28) u92 92),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,Z3337,(R Z4951 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5002,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z901 84),Z5772,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R (R Z7633 u28 28) u92 92),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,Z3422⟩,⟨⟨Z293,(R Z5267 u127 127),Z293,Z293⟩,⟨(R u7 Z1146 7),Z6074,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2320 u46 46) u61 61),Z3719⟩,⟨⟨(R u76 Z481 76),Z5391,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 Z1545 126),(R Z6644 u47 47),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2620,(R Z4240 u117 117)⟩,⟨⟨Z700,Z5657,Z700,Z700⟩,⟨Z1791,Z7060,Z1791,Z1791⟩,(R u126 (R u121 Z2998 121) 126),(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5034,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z5803 u117 117),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u121 Z2112 121),(R (R Z7748 u28 28) u92 92),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3471⟩,⟨⟨(R u71 Z327 71),Z5292,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1209 84),Z6260,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u126 Z2394 126),Z3789⟩,⟨⟨(R u76 Z526 76),Z5587,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1654 u92 92),Z6742,(R Z1654 u92 92),(R Z1654 u92 92)⟩,Z2674,(R Z4311 u127 127)⟩,⟨⟨(R u71 Z742 71),(R Z5692 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z7178 u28 28) u92 92),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4702⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5197,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R Z5837 u127 127),Z1046,Z1046⟩,(R u108 Z2177 108),Z3569⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5345,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1271 121),Z6416,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z3864⟩,⟨⟨(R u29 Z605 29),Z5606,(R u29 Z605 29),(R u29 Z605 29)⟩,⟨(R u65 Z1704 65),(R (R Z6847 u28 28) u92 92),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u120 Z2857 120),(R Z4551 u127 127)⟩,⟨⟨(R u76 Z795 76),Z5719,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1897,(R (R Z7333 u28 28) u92 92),Z1897,Z1897⟩,(R u126 (R u120 Z3301 120) 126),Z4932⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5248,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1110,(R Z5868 u127 127),Z1110,Z1110⟩,(R u108 Z2276 108),Z3642⟩,⟨⟨Z440,Z5366,Z440,Z440⟩,⟨(R u91 Z1386 91),(R (R Z6542 u28 28) u92 92),(R u91 Z1386 91),(R u91 Z1386 91)⟩,Z2560,(R Z4108 u117 117)⟩,⟨⟨Z663,Z5626,Z663,Z663⟩,⟨Z1754,(R (R Z6949 u28 28) u92 92),Z1754,Z1754⟩,(R u121 Z2952 121),Z4604⟩,⟨⟨(R u65 Z849 65),Z5745,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1963 104),(R (R Z7486 u47 47) u116 116),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3353,Z4982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5011 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z905 84),Z5777,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R (R (R Z7649 u28 28) u47 47) u92 92),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,Z3428⟩,⟨⟨Z298,Z5272,Z298,Z298⟩,⟨(R u71 Z1163 71),(R (R Z6132 u28 28) u92 92),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2344,Z3737⟩,⟨⟨Z486,Z5397,Z486,Z486⟩,⟨(R u29 Z1555 29),(R Z6666 u116 116),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2637,Z4263⟩,⟨⟨Z704,Z5665,Z704,Z704⟩,⟨Z1813,(R (R Z7072 u28 28) u92 92),Z1813,Z1813⟩,(R u57 Z3021 57),(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5038 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z999 84),(R Z5812 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z2121 121),(R (R (R Z7757 u28 28) u92 92) u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3495⟩,⟨⟨(R u71 Z331 71),(R Z5299 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1220 84),(R (R Z6310 u28 28) u92 92),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2438,Z3824⟩,⟨⟨(R u91 Z538 91),Z5591,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R Z1658 u92 92),Z6764,(R Z1658 u92 92),(R Z1658 u92 92)⟩,(R u54 Z2729 54),Z4451⟩,⟨⟨(R u71 Z749 71),(R Z5697 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z7250 u28 28) u92 92),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,(R u126 Z3195 126),(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5204 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5845,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R (R Z2212 u44 44) u47 47),Z3593⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5350,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z6456 u28 28) u92 92),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u108 (R u104 Z2491 104) 108),Z3880⟩,⟨⟨Z626,Z5611,Z626,Z626⟩,⟨Z1726,Z6895,Z1726,Z1726⟩,(R u120 Z2913 120),Z4562⟩,⟨⟨Z799,Z5726,Z799,Z799⟩,⟨(R Z1920 u117 117),(R (R (R Z7359 u28 28) u47 47) u92 92),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 Z3306 126),Z4940⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5253,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1125 u118 118),Z5980,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u108 (R u76 Z2281 76) 108),Z3651⟩,⟨⟨Z459,(R Z5372 u127 127),Z459,Z459⟩,⟨(R (R u91 Z1391 91) u92 92),(R (R (R Z6560 u28 28) u47 47) u92 92),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,(R u54 Z2573 54),Z4191⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5633,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1758,Z6976,Z1758,Z1758⟩,(R u121 Z2956 121),Z4628⟩,⟨⟨Z873,(R Z5752 u127 127),Z873,Z873⟩,⟨(R u7 Z1990 7),(R (R Z7512 u28 28) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3372,Z4986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5020 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z910,(R Z5784 u117 117),Z910,Z910⟩,⟨(R u120 (R u104 Z2076 104) 120),(R (R Z7691 u28 28) u92 92),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,Z3446⟩,⟨⟨(R u71 Z318 71),Z5277,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R (R Z6194 u28 28) u92 92),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u126 Z2380 126),Z3758⟩,⟨⟨(R Z515 u12 12),(R Z5402 u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u91 Z1585 91),Z6715,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2660 u116 116),Z4279⟩,⟨⟨(R u7 Z713 7),(R Z5671 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1817,(R (R Z7097 u28 28) u92 92),Z1817,Z1817⟩,(R u121 Z3046 121),(R Z4680 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5045,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5821,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,(R u121 Z2128 121),Z3519⟩,⟨⟨(R u7 Z336 7),Z5305,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1225 84),(R Z6340 u47 47),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R Z2450 u127 127),Z3840⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z5596,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u1 Z1672 1),(R (R Z6808 u28 28) u92 92),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 (R u54 Z2780 54) 62),(R Z4500 u117 117)⟩,⟨⟨Z762,(R Z5703 u117 117),Z762,Z762⟩,⟨(R u104 Z1857 104),(R (R Z7297 u28 28) u92 92),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u126 Z3203 126),Z4921⟩⟩,⟨⟨⟨Z141,Z5237,Z141,Z141⟩,⟨(R u54 Z1080 54),(R Z5852 u127 127),(R u54 Z1080 54),(R u54 Z1080 54)⟩,(R u108 Z2222 108),Z3609⟩,⟨⟨(R u1 Z398 1),Z5356,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1331,(R Z6484 u47 47),Z1331,Z1331⟩,(R u57 Z2509 57),Z3885⟩,⟨⟨Z647,(R Z5616 u127 127),Z647,Z647⟩,⟨Z1741,Z6924,Z1741,Z1741⟩,(R u57 Z2939 57),(R Z4576 u117 117)⟩,⟨⟨Z808,(R Z5734 u117 117),Z808,Z808⟩,⟨Z1924,(R (R Z7401 u28 28) u92 92),Z1924,Z1924⟩,Z3321,Z4946⟩⟩,⟨⟨⟨Z247,Z5258,Z247,Z247⟩,⟨Z1129,Z5998,Z1129,Z1129⟩,(R u108 (R u76 Z2286 76) 108),Z3668⟩,⟨⟨(R u76 Z467 76),(R Z5378 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z6576,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,(R (R Z2607 u116 116) u118 118),Z4210⟩,⟨⟨Z689,Z5641,Z689,Z689⟩,⟨Z1762,(R (R Z6994 u28 28) u92 92),Z1762,Z1762⟩,(R u121 Z2960 121),Z4643⟩,⟨⟨(R Z887 u20 20),(R Z5760 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z7578 u28 28) u92 92),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3382,Z4991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4997,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z895,(R Z5767 u127 127),Z895,Z895⟩,⟨(R u71 Z2021 71),(R (R (R Z7594 u28 28) u47 47) u92 92),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3412⟩,⟨⟨Z287,Z5263,Z287,Z287⟩,⟨(R u7 Z1141 7),Z6058,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3713⟩,⟨⟨(R u76 Z478 76),(R Z5386 u117 117),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u126 Z1541 126),Z6602,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2614,Z4234⟩,⟨⟨Z695,(R Z5648 u117 117),Z695,Z695⟩,⟨Z1773,(R Z7025 u116 116),Z1773,Z1773⟩,(R u126 (R u121 Z2992 121) 126),Z4652⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5029,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z943 u27 27),Z5796,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u57 Z2095 57),(R (R Z7741 u28 28) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3458⟩,⟨⟨(R u71 Z324 71),(R Z5288 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1203 u20 20),(R Z6226 u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u126 Z2390 126),Z3764⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z5411 u127 127),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6735,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2665,Z4295⟩,⟨⟨(R u71 Z736 71),(R Z5686 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1834,(R Z7155 u47 47),Z1834,Z1834⟩,Z3071,(R Z4694 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5053 u117 117) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R Z5831 u127 127),Z1023,Z1023⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3563⟩,⟨⟨(R u71 Z361 71),Z5342,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1245 57),Z6408,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) u64 64),Z3861⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z5602,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u65 Z1698 65),(R (R Z6842 u28 28) u92 92),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2825,Z4547⟩,⟨⟨Z788,(R Z5713 u117 117),Z788,Z788⟩,⟨Z1893,Z7313,Z1893,Z1893⟩,(R (R (R Z3232 u47 47) u61 61) u64 64),Z4929⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z5242,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u54 Z1092 54),(R Z5862 u127 127),(R u54 Z1092 54),(R u54 Z1092 54)⟩,(R u108 (R u76 Z2272 76) 108),Z3619⟩,⟨⟨(R u65 Z430 65),Z5363,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1340 u92 92),(R (R Z6536 u28 28) u92 92),(R Z1340 u92 92),(R Z1340 u92 92)⟩,(R u121 Z2547 121),Z4092⟩,⟨⟨Z653,Z5623,Z653,Z653⟩,⟨Z1750,Z6938,Z1750,Z1750⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4595⟩,⟨⟨(R u65 Z843 65),Z5741,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1951 104),(R (R Z7446 u28 28) u92 92),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3341,Z4979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5006,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z902 84),(R Z5773 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z7641 u116 116),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,Z3424⟩,⟨⟨Z294,Z5269,Z294,Z294⟩,⟨(R u7 Z1148 7),Z6076,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2334,Z3722⟩,⟨⟨(R u76 Z482 76),Z5392,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u126 Z1546 126),(R Z6646 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2623,Z4247⟩,⟨⟨Z701,(R Z5659 u117 117),Z701,Z701⟩,⟨Z1799,Z7061,Z1799,Z1799⟩,Z3018,Z4666⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5035 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z958 91),Z5805,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u121 Z2115 121),(R (R (R Z7751 u28 28) u47 47) u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3472⟩,⟨⟨(R u71 Z328 71),Z5293,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1212 120),Z6266,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2428,Z3805⟩,⟨⟨(R u91 (R u76 Z529 76) 91),Z5588,(R u91 (R u76 Z529 76) 91),(R u91 (R u76 Z529 76) 91)⟩,⟨(R Z1655 u92 92),(R Z6745 u47 47),(R Z1655 u92 92),(R Z1655 u92 92)⟩,Z2680,Z4429⟩,⟨⟨(R u71 Z745 71),Z5693,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 Z1845 104),Z7181,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4703⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5200,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5839 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2187,Z3570⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5346,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6440 u47 47),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u108 (R u104 Z2485 104) 108),Z3866⟩,⟨⟨(R u29 Z609 29),(R Z5607 u127 127),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1712,Z6889,Z1712,Z1712⟩,(R u120 Z2858 120),(R Z4552 u127 127)⟩,⟨⟨(R u76 Z796 76),(R Z5721 u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1899,Z7336,Z1899,Z1899⟩,(R u126 Z3303 126),(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5249,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R (R Z5871 u117 117) u127 127),Z1114,Z1114⟩,(R u108 (R u76 Z2277 76) 108),Z3644⟩,⟨⟨Z446,Z5367,Z446,Z446⟩,⟨(R (R u91 Z1388 91) u92 92),(R (R Z6544 u28 28) u92 92),(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,(R u54 Z2561 54),Z4115⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5628 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1755,(R Z6957 u116 116),Z1755,Z1755⟩,(R u121 Z2953 121),Z4615⟩,⟨⟨(R u65 Z856 65),(R Z5746 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1965 104),(R (R Z7491 u28 28) u92 92),(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z3355,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5013,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z906 84),(R Z5778 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R (R (R Z7650 u28 28) u92 92) u116 116),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,Z3441⟩,⟨⟨(R u7 Z304 7),(R Z5273 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),Z6136,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2345,Z3739⟩,⟨⟨Z491,Z5398,Z491,Z491⟩,⟨(R u29 Z1557 29),Z6672,(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2651,Z4267⟩,⟨⟨Z705,Z5666,Z705,Z705⟩,⟨Z1814,Z7074,Z1814,Z1814⟩,(R u57 Z3029 57),Z4674⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5041 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1002 84),(R (R Z5813 u117 117) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2123 121),(R (R (R (R Z7766 u28 28) u47 47) u92 92) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3498⟩,⟨⟨(R u71 Z332 71),Z5301,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z6312 u28 28) u92 92),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,Z2440,Z3830⟩,⟨⟨(R u76 Z574 76),Z5592,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1659,(R (R Z6769 u28 28) u92 92),Z1659,Z1659⟩,Z2735,Z4463⟩,⟨⟨(R u71 Z751 71),(R Z5698 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 Z1851 104),(R (R (R Z7255 u28 28) u92 92) u116 116),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u126 Z3199 126),(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5206,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R Z5846 u127 127),Z1076,Z1076⟩,(R (R Z2214 u44 44) u47 47),Z3594⟩,⟨⟨(R u1 Z389 1),Z5352,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6460,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u108 (R u104 Z2497 104) 108),Z3881⟩,⟨⟨Z629,Z5612,Z629,Z629⟩,⟨Z1729,Z6910,Z1729,Z1729⟩,(R u120 (R u104 Z2914 104) 120),Z4568⟩,⟨⟨Z800,(R Z5728 u117 117),Z800,Z800⟩,⟨(R Z1921 u117 117),Z7370,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3317,Z4941⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5254 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u118 118),Z5988,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u108 (R u76 Z2283 76) 108),Z3656⟩,⟨⟨(R Z461 u12 12),Z5374,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R u91 Z1392 91) u92 92),(R (R (R Z6562 u28 28) u92 92) u116 116),(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,(R u54 Z2579 54),Z4192⟩,⟨⟨Z681,(R Z5637 u127 127),Z681,Z681⟩,⟨Z1759,(R Z6980 u116 116),Z1759,Z1759⟩,(R u121 Z2957 121),Z4631⟩,⟨⟨Z882,Z5755,Z882,Z882⟩,⟨(R u7 Z1993 7),(R Z7520 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3373,(R Z4987 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5023,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z915,(R (R Z5785 u117 117) u127 127),Z915,Z915⟩,⟨(R u104 Z2078 104),(R (R (R Z7694 u28 28) u47 47) u92 92),(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z3451⟩,⟨⟨(R u71 Z319 71),Z5279,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R (R Z6196 u28 28) u92 92),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 Z2382 126),Z3759⟩,⟨⟨(R (R Z516 u12 12) u27 27),(R Z5404 u117 117),(R (R Z516 u12 12) u27 27),(R (R Z516 u12 12) u27 27)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6716,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R Z2661 u116 116),Z4283⟩,⟨⟨(R u7 Z716 7),Z5674,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,(R (R Z7108 u28 28) u92 92),Z1818,Z1818⟩,(R u121 (R u91 Z3048 91) 121),Z4687⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5046 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5822 u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z2136,Z3521⟩,⟨⟨(R u7 Z337 7),(R Z5308 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z6368,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,(R Z2451 u127 127),Z3854⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5597 u127 127),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u65 Z1689 65),(R (R Z6819 u28 28) u92 92),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 (R u54 Z2781 54) 62),Z4508⟩,⟨⟨Z774,(R (R Z5704 u117 117) u127 127),Z774,Z774⟩,⟨(R u108 Z1859 108),Z7299,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u126 Z3205 126),Z4925⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5238,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1082,Z5855,Z1082,Z1082⟩,(R u108 Z2224 108),Z3613⟩,⟨⟨(R u65 Z415 65),Z5357,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1336 u92 92),Z6492,(R Z1336 u92 92),(R Z1336 u92 92)⟩,(R u57 Z2518 57),Z3886⟩,⟨⟨(R Z649 u93 93),Z5618,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1743,Z6925,Z1743,Z1743⟩,(R u57 Z2940 57),Z4583⟩,⟨⟨Z811,Z5736,Z811,Z811⟩,⟨Z1931,(R (R Z7413 u28 28) u92 92),Z1931,Z1931⟩,Z3326,Z4947⟩⟩,⟨⟨⟨Z267,Z5259,Z267,Z267⟩,⟨(R u7 Z1132 7),Z6002,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u108 (R u76 Z2287 76) 108),Z3672⟩,⟨⟨(R u76 Z469 76),Z5380,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z6580,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,(R (R Z2608 u116 116) u118 118),Z4212⟩,⟨⟨Z690,(R Z5642 u127 127),Z690,Z690⟩,⟨Z1763,(R (R Z6995 u28 28) u92 92),Z1763,Z1763⟩,(R u121 Z2961 121),Z4644⟩,⟨⟨(R Z890 u20 20),Z5761,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z7588 u28 28) u92 92),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3384,Z4992⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19651 ok19651)
