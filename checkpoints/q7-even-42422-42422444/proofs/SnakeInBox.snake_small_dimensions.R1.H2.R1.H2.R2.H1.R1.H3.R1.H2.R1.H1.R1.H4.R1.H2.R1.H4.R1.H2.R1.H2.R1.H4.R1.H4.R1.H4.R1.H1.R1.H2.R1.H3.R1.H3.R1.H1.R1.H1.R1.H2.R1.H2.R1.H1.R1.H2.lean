import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s44553 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342703) (lf 90117) (lf 90117)) (node (lf 1008894837687255184) (lf 9150422822457658785832) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14161633475) (lf 8855401037858544992332) (lf 14161633475) (lf 14161633475)) (node (lf 1004422578034032798) (lf 6272559594774731063308) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 112710479126669) (lf 9150341748868272947224) (lf 112710479126669) (lf 112710479126669)) (node (lf 2751782949) (lf 7896125292435443646508) (lf 2751782949) (lf 2751782949)) (node (lf 113813212455107) (lf 8855473100950141190230) (lf 113813212455107) (lf 113813212455107)) (node (lf 1108016365720617126) (lf 882796793409601574) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 99516339626131) (lf 8412697165899917639704) (lf 99516339626131) (lf 99516339626131)) (node (lf 1062944631225090188) (lf 9150503893848021368884) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107619411) (lf 1130525561656688652) (lf 6107619411) (lf 6107619411)) (lf 2056437)) (node (node (lf 102814874558611) (lf 7896161312436369653788) (lf 102814874558611) (lf 102814874558611)) (node (lf 16577388711) (lf 8412679167994082541622) (lf 16577388711) (lf 16577388711)) (node (lf 136903762043033) (lf 1130534359763107882) (lf 136903762043033) (lf 136903762043033)) (lf 17248952545))) (node (node (node (lf 106663500726404) (lf 98963160465419) (lf 106663500726404) (lf 106663500726404)) (node (lf 55528894275619) (lf 8855401018067335692328) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182403) (lf 8855473095452583051340) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181475939) (lf 7305766414088694906892) (lf 7181475939) (lf 7181475939))) (node (node (lf 385055) (lf 7822230218754297856024) (lf 385055) (lf 385055)) (node (lf 7046832169) (lf 963864885371519020) (lf 7046832169) (lf 7046832169)) (node (lf 13758980293) (lf 1080983764853407834) (lf 13758980293) (lf 13758980293)) (node (lf 61030076604459) (lf 855780693203468336) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7822230218758660702340) (lf 9150620972045170425880) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040468655) (lf 8265123228703135580212) (lf 16040468655) (lf 16040468655)) (node (lf 396363501956268052) (lf 1130507970409906202) (lf 396363501956268052) (lf 396363501956268052)) (lf 8121147495)) (node (node (lf 17594132414484) (lf 1008892085552283676) (lf 17594132414484) (lf 17594132414484)) (node (lf 8120508441) (lf 8486529194683838267446) (lf 8120508441) (lf 8120508441)) (node (lf 50033349713947) (lf 1103512763341062206) (lf 50033349713947) (lf 50033349713947)) (lf 3178765))) (node (node (node (lf 11074117765) (lf 1117012562409111559) (lf 11074117765) (lf 11074117765)) (node (lf 125906229469349) (lf 1035920280386322472) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736550504854511622) (lf 9150566961834990714964) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 57181383196708) (lf 6494019613846566944800) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 3288473609) (lf 8486322012608304431128) (lf 3288473609) (lf 3288473609)) (node (lf 58827831861283) (lf 9150611975841031946284) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449862223) (lf 1080989262411546724) (lf 7449862223) (lf 7449862223)) (node (lf 7584211047) (lf 8781650082664010203198) (lf 7584211047) (lf 7584211047))) (node (node (lf 117659959279768) (lf 8486276978811053899804) (lf 117659959279768) (lf 117659959279768)) (node (lf 91882494582086001678942224) (lf 8855473082258443518004) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232641470535) (lf 1103503965234642976) (lf 52232641470535) (lf 52232641470535)) (lf 2039929)) (node (node (lf 4228128799) (lf 8264916056523206393896) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 8412670162993851039802) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 138002266128458) (lf 15101305051) (lf 15101305051)) (lf 3211559))) (node (node (node (lf 11342520453) (lf 8486204919017992585240) (lf 11342520453) (lf 11342520453)) (node (lf 88859811120685952419553286) (lf 8855247897879028072492) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564253833) (lf 8265123247394833252438) (lf 14564253833) (lf 14564253833)) (node (lf 65428391780391) (lf 1071944679627227168) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 5570256915) (lf 7896161310237346398232) (lf 5570256915) (lf 5570256915)) (node (lf 24741897609229) (lf 8855256909476329340980) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843405) (lf 1130514566271811592) (lf 1843405) (lf 1843405)) (lf 7584202800)) (node (node (lf 14563942553) (lf 7896026204447548293148) (lf 14563942553) (lf 14563942553)) (node (lf 3959873587) (lf 8265060179407863906358) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 1130507971215212582) (lf 66526963769431) (lf 66526963769431)) (lf 2105581)) (node (node (lf 2214830105) (lf 9150395800859894513704) (lf 2214830105) (lf 2214830105)) (node (lf 401441) (lf 9150611983537613340730) (lf 401441) (lf 401441)) (node (lf 6510338079) (lf 6125057697579801018376) (lf 6510338079) (lf 6510338079)) (lf 3211591)))) (node (node (node (node (lf 286731) (lf 1035911484024225803) (lf 286731) (lf 286731)) (node (lf 3422855203) (lf 7896161319033439420456) (lf 3422855203) (lf 3422855203)) (node (lf 46734412128323) (lf 8855419052257054507084) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332622901280) (lf 7305577262904345001996) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 774704907479523460) (lf 7822194189957278826520) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26940786663433) (lf 918828889097732140) (lf 26940786663433) (lf 26940786663433)) (node (lf 981897982156300482) (lf 9150666042126304673878) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 57731273498665) (lf 909818391173873702) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 99516339658901) (lf 9150566928849641881624) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719399) (lf 8412670159695316156468) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 1130491477332590612) (lf 14295916691) (lf 14295916691)) (lf 2023651)) (node (node (lf 120409073901723) (lf 954848890023739420) (lf 120409073901723) (lf 120409073901723)) (node (lf 450601) (lf 9150548930943806783542) (lf 450601) (lf 450601)) (node (lf 16711885013) (lf 1130514568956166192) (lf 16711885013) (lf 16711885013)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 1035930175722176523) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 8486484150990983086120) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369674949) (lf 9150666036628746534988) (lf 15369674949) (lf 15369674949)) (node (lf 15369789635) (lf 7969714097152671875092) (lf 15369789635) (lf 15369789635))) (node (node (lf 1302673) (lf 8412526029114077249560) (lf 1302673) (lf 1302673)) (node (lf 92919941079177) (lf 8412697176895033917484) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832738501) (lf 1026943867457142880) (lf 14832738501) (lf 14832738501)) (node (lf 60480320782378) (lf 8781650074967428808752) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 12282175635) (lf 6641584557038233780252) (lf 12282175635) (lf 12282175635)) (node (lf 12819226791) (lf 8855419039062914973748) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 1130522264061280282) (lf 119311307530437) (lf 119311307530437)) (lf 974935)) (node (node (lf 88521223397517) (lf 8855464061865049227292) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576050203) (lf 1035927976967716918) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033282596890) (lf 1130522266879852612) (lf 50033282596890) (lf 50033282596890)) (lf 3244303))) (node (node (node (lf 13221798021) (lf 1080989262411497483) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565637) (lf 1116985074618548264) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503777987) (lf 8855446078252865290324) (lf 15503777987) (lf 15503777987)) (node (lf 1099004218327990436) (lf 7969786161343779700768) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 11879456909) (lf 8043618169236979400728) (lf 11879456909) (lf 11879456909)) (node (lf 90068884532267569981440010) (lf 1080958476085968940) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1958095) (lf 1117019159479009382) (lf 1958095) (lf 1958095)) (node (lf 110620845065368920025317422) (lf 909835983359918150) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214797333) (lf 7527082315773431414812) (lf 2214797333) (lf 2214797333)) (node (lf 97318390276241) (lf 9150666023434607001652) (lf 97318390276241) (lf 97318390276241)) (node (lf 14564384979) (lf 1130494776941264932) (lf 14564384979) (lf 14564384979)) (lf 66528373178456)) (node (node (lf 6375858207) (lf 8855211866882985787432) (lf 6375858207) (lf 6375858207)) (node (lf 516127) (lf 8043744288718243676218) (lf 516127) (lf 516127)) (node (lf 15101305045) (lf 138003205652568) (lf 15101305045) (lf 15101305045)) (lf 3162411))) (node (node (node (lf 756688309946753156) (lf 6346436649659320827928) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 100617059377319) (lf 7896026213243641315372) (lf 100617059377319) (lf 100617059377319)) (node (lf 1777801) (lf 8855419057754612645974) (lf 1777801) (lf 1777801)) (node (lf 4353927054535982596134) (lf 8781442902787499622436) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 1269907) (lf 8486457120597125791768) (lf 1269907) (lf 1269907)) (node (lf 24741830492172) (lf 8486340042399976734772) (lf 24741830492172) (lf 24741830492172)) (node (lf 15101173905) (lf 1130534357481406472) (lf 15101173905) (lf 15101173905)) (lf 17248952559)) (node (node (lf 972865490711117960) (lf 8486322014807327686684) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3557187605) (lf 8855355989767643299894) (lf 3557187605) (lf 3557187605)) (node (lf 53332287332377) (lf 1130522264866586662) (lf 53332287332377) (lf 53332287332377)) (lf 1941725)) (node (node (lf 6509830169) (lf 7896026211044618059816) (lf 6509830169) (lf 6509830169)) (node (lf 5033730115) (lf 1080966172667363386) (lf 5033730115) (lf 5033730115)) (node (lf 6376054815) (lf 6272640657369000624136) (lf 6376054815) (lf 6376054815)) (lf 3195211)))) (node (node (node (node (lf 548899) (lf 918828887084204043) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 954855487093506088) (lf 11208532131) (lf 11208532131)) (node (lf 11953868503918561476612) (lf 1008918473831350348) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101321377) (lf 666609717644263436) (lf 15101321377) (lf 15101321377))) (node (node (lf 918828892453707908) (lf 8412490000317058220056) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 57727112241161) (lf 8412670155297269645356) (lf 57727112241161) (lf 57727112241161)) (node (lf 119860593516738) (lf 8855446081551400173658) (lf 119860593516738) (lf 119860593516738)) (node (lf 66528037642341) (lf 8781650069469870669862) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 117110136316053) (lf 8855446045267516456984) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 9150539922645040398388) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 1130514567077117972) (lf 14698569923) (lf 14698569923)) (lf 1859795)) (node (node (lf 981886983952629915) (lf 8412679153700431380508) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 434217) (lf 981884781439172662) (lf 434217) (lf 434217)) (node (lf 15101272217) (lf 1130534360165761072) (lf 15101272217) (lf 15101272217)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 1035940071326973963) (lf 4630618117) (lf 4630618117)) (node (lf 125905424130211) (lf 8412724196293774934056) (lf 125905424130211) (lf 125905424130211)) (node (lf 117111747289221) (lf 8486466160781729382484) (lf 117111747289221) (lf 117111747289221)) (node (lf 1035953273856082082) (lf 7305631313796454940698) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1695903) (lf 9150395792063801491480) (lf 1695903) (lf 1695903)) (node (lf 96768366002340) (lf 9150566939844758159404) (lf 96768366002340) (lf 96768366002340)) (node (lf 121509793800333) (lf 8855473106447699329120) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177901) (lf 8781532989073698357310) (lf 16175177901) (lf 16175177901))) (node (node (lf 14429905049) (lf 756690506419077148) (lf 14429905049) (lf 14429905049)) (node (lf 1450033) (lf 1008905279691817012) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 1130493677161185312) (lf 121510330671253) (lf 121510330671253)) (lf 7986667575)) (node (node (lf 121506572181645) (lf 9150620974244193681436) (lf 121506572181645) (lf 121506572181645)) (node (lf 34088820228122) (lf 1116992771199942710) (lf 34088820228122) (lf 34088820228122)) (node (lf 121510733373595) (lf 1103512763743715396) (lf 121510733373595) (lf 121510733373595)) (lf 3195163))) (node (node (node (lf 581639) (lf 131948912394247) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 7527082324569524437036) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023044291) (lf 8855464092651374805076) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273482279) (lf 7305766425083811184672) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1187977) (lf 7822338305145354944536) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 7527091336166825705524) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14966972615) (lf 1130488177992351752) (lf 14966972615) (lf 14966972615)) (node (lf 131957436235950) (lf 8781623067663315697738) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 2214797321) (lf 8412526031313100505116) (lf 2214797321) (lf 2214797321)) (node (lf 797232803100295312) (lf 8264979114614571089974) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804653068487) (lf 1130511269615927332) (lf 135804653068487) (lf 135804653068487)) (lf 136905708437720)) (node (node (lf 14966595743) (lf 7822230227550390878248) (lf 14966595743) (lf 14966595743)) (node (lf 105015844192430) (lf 8265123232001670463546) (lf 105015844192430) (lf 105015844192430)) (node (lf 14832803997) (lf 1103512765488545886) (lf 14832803997) (lf 14832803997)) (lf 3309867))) (node (node (node (lf 614411) (lf 7822176175558769311768) (lf 614411) (lf 614411)) (node (lf 127005875364007) (lf 8486322023603420708908) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829174317131) (lf 1008923971389489238) (lf 58829174317131) (lf 58829174317131)) (node (lf 135805726941383) (lf 765703203097755686) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 46732801122323) (lf 8043744270026546003992) (lf 46732801122323) (lf 46732801122323)) (node (lf 95119232770189) (lf 7822338320538517733428) (lf 95119232770189) (lf 95119232770189)) (node (lf 1974417) (lf 1130491476795719692) (lf 1974417) (lf 1974417)) (lf 974947)) (node (node (lf 50031738724379) (lf 7527109337371195686940) (lf 50031738724379) (lf 50031738724379)) (node (lf 16376045716) (lf 8265096208204882935862) (lf 16376045716) (lf 16376045716)) (node (lf 14564384981) (lf 1130500274902138922) (lf 14564384981) (lf 14564384981)) (lf 7986733119)) (node (node (lf 123705863954585) (lf 8486322021404397453352) (lf 123705863954585) (lf 123705863954585)) (node (lf 6644392003) (lf 8412670172889455689804) (lf 6644392003) (lf 6644392003)) (node (lf 123710025162959) (lf 792708308187611144) (lf 123710025162959) (lf 123710025162959)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 94565113888779) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 8265105207707556298792) (lf 15235080355) (lf 15235080355)) (node (lf 14295802051) (lf 1026932872340865100) (lf 14295802051) (lf 14295802051)) (node (lf 17248821409) (lf 7969714092754625363980) (lf 17248821409) (lf 17248821409))) (node (node (lf 385041) (lf 9150359763266782461976) (lf 385041) (lf 385041)) (node (lf 2751766537) (lf 9150539918246993887276) (lf 2751766537) (lf 2751766537)) (node (lf 42336164282380) (lf 9150612001129799385178) (lf 42336164282380) (lf 42336164282380)) (node (lf 13282160193960349040680) (lf 8781559999676346351658) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 117110136283269) (lf 8855464059666025971736) (lf 117110136283269) (lf 117110136283269)) (node (lf 7449600047) (lf 8486466143189543338036) (lf 7449600047) (lf 7449600047)) (node (lf 48933972369429) (lf 1130493676758532122) (lf 48933972369429) (lf 48933972369429)) (lf 2007253)) (node (node (lf 18143888236565) (lf 8486484144393913319452) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120606745) (lf 8486511180285328752694) (lf 8120606745) (lf 8120606745)) (node (lf 1794139) (lf 1130522266477199422) (lf 1794139) (lf 1794139)) (lf 3227913))) (node (node (node (lf 10000343173) (lf 1117009263874179079) (lf 10000343173) (lf 10000343173)) (node (lf 99517413531813) (lf 9150593959243499175976) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 8265123246295321624660) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 765696606027989018) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1140957193) (lf 7896026202248525037592) (lf 1140957193) (lf 1140957193)) (node (lf 96768365985928) (lf 9150593961442522431532) (lf 96768365985928) (lf 96768365985928)) (node (lf 6375989323) (lf 9150666047623862812768) (lf 6375989323) (lf 6375989323)) (node (lf 1080994217999302828) (lf 8781541996272953114686) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14429905055) (lf 6715389547731715719196) (lf 14429905055) (lf 14429905055)) (node (lf 3288702993) (lf 1026919678201331764) (lf 3288702993) (lf 3288702993)) (node (lf 9003002017000365523092) (lf 1130507970812559392) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577781975)) (node (node (lf 990878240020267148) (lf 6715389554328785485864) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 137451705688234) (lf 918836585679126586) (lf 137451705688234) (lf 137451705688234)) (node (lf 9224371956933029675162) (lf 1130525565549002822) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211553))) (node (node (node (lf 9739988966106397196292) (lf 7822122132363240767512) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540153895) (lf 8264952087519248678956) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564253893) (lf 9150621005030519259220) (lf 14564253893) (lf 14564253893)) (node (lf 65427989127207) (lf 7969885240535582031904) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1204243) (lf 8486421091800106762264) (lf 1204243) (lf 1204243)) (node (lf 102266259726498) (lf 8264961099116549947444) (lf 102266259726498) (lf 102266259726498)) (node (lf 15101190349) (lf 1130500272620437512) (lf 15101190349) (lf 15101190349)) (node (lf 1974385) (lf 1071978764487688286) (lf 1974385) (lf 1974385))) (node (node (lf 10805780629) (lf 9150395794262824747036) (lf 10805780629) (lf 10805780629)) (node (lf 1080961229026295952) (lf 9150422830154240180278) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1777753) (lf 1130525563267301412) (lf 1777753) (lf 1777753)) (lf 2105595)) (node (node (lf 1564831) (lf 8412526037910170271784) (lf 1564831) (lf 1564831)) (node (lf 860289795624386718) (lf 9150566947541339553850) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690034775) (lf 5460866824533992112136) (lf 53332690034775) (lf 53332690034775)) (lf 3350935))) (node (node (node (lf 80999653353768227677749252) (lf 8412471985918548705304) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1035927981531660455) (lf 8043618180232095678508) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 58829979607107) (lf 1026938369899003990) (lf 58829979607107) (lf 58829979607107)) (node (lf 1108016365720846534) (lf 7231979452087373643814) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 46732801187861) (lf 963853890255241240) (lf 46732801187861) (lf 46732801187861)) (node (lf 130304007577765) (lf 8412634130898297126964) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 1130500272888872972) (lf 5839167571) (lf 5839167571)) (lf 811059)) (node (node (lf 85232590957989897477251082) (lf 8412634117704157593628) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228309031) (lf 8855392018564662329398) (lf 4228309031) (lf 4228309031)) (node (lf 136904298930391) (lf 1130514568553513002) (lf 136904298930391) (lf 136904298930391)) (lf 7919616062)) (node (node (lf 725166411895472272) (lf 8043618178033072422952) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 15235326147) (lf 9150539935839179931724) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926708973774) (lf 5682263784414951669772) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3309929))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 7822338313941447966760) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 9150548943038434689100) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 6493920523659648335884) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049477) (lf 6641602569237720039448) (lf 95118293049477) (lf 95118293049477)) (node (lf 22542605918217) (lf 8265060173910305767468) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 9150621006130030886998) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870067985174806694) (lf 7453376409769309945894) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117108525670547) (lf 8486484142194890063896) (lf 117108525670547) (lf 117108525670547)) (node (lf 1062946280693858444) (lf 7896161325630509187124) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 137998105378828) (lf 14430150867) (lf 14430150867)) (lf 2007267)) (node (node (lf 120407060603027) (lf 8265096193911231774748) (lf 120407060603027) (lf 120407060603027)) (node (lf 135252682399910) (lf 8486466144289054965814) (lf 135252682399910) (lf 135252682399910)) (node (lf 15101272277) (lf 1130507971886301232) (lf 15101272277) (lf 15101272277)) (lf 141303889133792))) (node (node (node (lf 1089541) (lf 1080962874132037639) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 9150548923247225389096) (lf 29140078370853) (lf 29140078370853)) (node (lf 14295867589) (lf 9150621000632472748108) (lf 14295867589) (lf 14295867589)) (node (lf 7181492323) (lf 8781623033578455236620) (lf 7181492323) (lf 7181492323))) (node (node (lf 647199) (lf 7896017195049270280216) (lf 647199) (lf 647199)) (node (lf 57727649128457) (lf 8855401020266358947884) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980237) (lf 1117012562409242714) (lf 13758980237) (lf 13758980237)) (node (lf 58830516477995) (lf 8781560002974881234992) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7822230220957683957892) (lf 1080947480969691160) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11745452199) (lf 8412697181293080428596) (lf 11745452199) (lf 11745452199)) (node (lf 46734747664404) (lf 1130511268944838682) (lf 46734747664404) (lf 46734747664404)) (lf 8121147479)) (node (node (lf 17594132414476) (lf 9150593952646429409308) (lf 17594132414476) (lf 17594132414476)) (node (lf 1531963) (lf 1026920777712959542) (lf 1531963) (lf 1531963)) (node (lf 51683154083914) (lf 1130534361105285182) (lf 51683154083914) (lf 51683154083914)) (lf 3195149))) (node (node (node (lf 13221601413) (lf 1117012562409111563) (lf 13221601413) (lf 13221601413)) (node (lf 125905424130181) (lf 8855473075661373751336) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821735768159698950) (lf 8412724220483030745172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307497435301) (lf 7010528447911373914144) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 3288604689) (lf 819738702179123224) (lf 3288604689) (lf 3288604689)) (node (lf 90067113590792198824411146) (lf 1035922479409578028) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695947) (lf 1117018059967381604) (lf 1695947) (lf 1695947)) (node (lf 7449960551) (lf 1071961172301643838) (lf 7449960551) (lf 7449960551))) (node (node (lf 117659959279762) (lf 774704904928591900) (lf 117659959279762) (lf 117659959279762)) (node (lf 97318524526761) (lf 9150620987438333214772) (lf 97318524526761) (lf 97318524526761)) (node (lf 4353854988144777773126) (lf 1130525562998865952) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 8121147497)) (node (node (lf 6375612447) (lf 8412490009113151242280) (lf 6375612447) (lf 6375612447)) (node (lf 4228341815) (lf 8486457139288823463994) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 1130534361910591562) (lf 14832853205) (lf 14832853205)) (lf 3227943))) (node (node (node (lf 10268844169) (lf 702645111867277336) (lf 10268844169) (lf 10268844169)) (node (lf 88859811120685952352403462) (lf 9150395803058917769260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1777861) (lf 8412697199984778100822) (lf 1777861) (lf 1777861)) (node (lf 61029808136231) (lf 6494001601647080685604) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1220755) (lf 8043735262827291246616) (lf 1220755) (lf 1220755)) (node (lf 26941055082509) (lf 9150404814656219037748) (lf 26941055082509) (lf 26941055082509)) (node (lf 1974477) (lf 1130522262853320712) (lf 1974477) (lf 1974477)) (lf 7584153648)) (node (node (lf 14563877001) (lf 8043600157037493141532) (lf 14563877001) (lf 14563877001)) (node (lf 92484965266054652776169490) (lf 8412634131997808754742) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53332287348761) (lf 1130511269750145062) (lf 53332287348761) (lf 53332287348761)) (lf 2105565)) (node (node (lf 53328528777241) (lf 6863008542915004121128) (lf 53328528777241) (lf 53328528777241)) (node (lf 4161142816) (lf 1035930175990972474) (lf 4161142816) (lf 4161142816)) (node (lf 6376087639) (lf 6493992579054663139336) (lf 6376087639) (lf 6376087639)) (lf 3227975)))) (node (node (node (node (lf 548875) (lf 1035913683047514123) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 8265096200508301541416) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 9150566957436944203852) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510329888) (lf 7453151215494289850380) (lf 6510329888) (lf 6510329888))) (node (node (lf 918820095555379332) (lf 7895981166252251250712) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 57727649128487) (lf 9150503889449974857772) (lf 57727649128487) (lf 57727649128487)) (node (lf 113263389532354) (lf 8412724223781565628506) (lf 113263389532354) (lf 113263389532354)) (node (lf 66528037642343) (lf 8781559997477323096102) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117108525703317) (lf 8412724187497681911832) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228259887) (lf 8486457135990288580660) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 1130493676355878932) (lf 14698602707) (lf 14698602707)) (lf 2023635)) (node (node (lf 120409073868947) (lf 8855392004271011168284) (lf 120409073868947) (lf 120409073868947)) (node (lf 450585) (lf 8265123229802647207990) (lf 450585) (lf 450585)) (node (lf 14564368537) (lf 1103500667773452336) (lf 14564368537) (lf 14564368537)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 102261695397895) (lf 4630585349) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 981877084857778216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14295801989) (lf 8043744303011894837332) (lf 14295801989) (lf 14295801989)) (node (lf 15369789603) (lf 8781370836397368541204) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433745) (lf 8486313005409049673752) (lf 1433745) (lf 1433745)) (node (lf 97318121824393) (lf 8486484153190006341676) (lf 97318121824393) (lf 97318121824393)) (node (lf 13758931085) (lf 8855464099248444571744) (lf 13758931085) (lf 13758931085)) (node (lf 58830449360938) (lf 1071953475720249392) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 14429659283) (lf 6715371533333206204444) (lf 14429659283) (lf 14429659283)) (node (lf 16040452263) (lf 9150566944242804670516) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530389) (lf 1130525562596212762) (lf 119311307530389) (lf 119311307530389)) (lf 974903)) (node (node (lf 86322065875085) (lf 9150611967044938924060) (lf 86322065875085) (lf 86322065875085)) (node (lf 32439015923739) (lf 8855473083357955145782) (lf 32439015923739) (lf 32439015923739)) (node (lf 423388398255423514) (lf 1130525565414785092) (lf 423388398255423514) (lf 423388398255423514)) (lf 3260687))) (node (node (node (lf 7231862348606289805445) (lf 126450951569419) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 9150666016837537234984) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430101703) (lf 9150593983432754987092) (lf 14430101703) (lf 14430101703)) (node (lf 9003074083391570215076) (lf 8191147090228696973344) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187981) (lf 8412553050711841521688) (lf 1187981) (lf 1187981)) (node (lf 102816082665643) (lf 1116987273641803820) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198023) (lf 9150666050922397696102) (lf 13893198023) (lf 13893198023)) (node (lf 132507192058063) (lf 8781560015069509140550) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1677893641) (lf 7822230220953321111580) (lf 1677893641) (lf 1677893641)) (node (lf 132503030833321) (lf 7822257256844736544822) (lf 132503030833321) (lf 132503030833321)) (node (lf 14967054551) (lf 1130496975964553252) (lf 14967054551) (lf 14967054551)) (lf 1153058410315284696)) (node (node (lf 10805829787) (lf 9150359772062875484200) (lf 10805829787) (lf 10805829787)) (node (lf 4228341815) (lf 8265105217603160948794) (lf 4228341815) (lf 4228341815)) (node (lf 15101305037) (lf 1103512765085892696) (lf 15101305037) (lf 15101305037)) (lf 3195179))) (node (node (node (lf 106507) (lf 6641584554839210524696) (lf 106507) (lf 106507)) (node (lf 127005338443943) (lf 8043600165833586163756) (lf 127005338443943) (lf 127005338443943)) (node (lf 118760544960648) (lf 9150566962934502342742) (lf 118760544960648) (lf 118760544960648)) (node (lf 131407143526599) (lf 8191264186018032074788) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1728659) (lf 954846691000483864) (lf 1728659) (lf 1728659)) (node (lf 26391299260428) (lf 837768493851426868) (lf 26391299260428) (lf 26391299260428)) (node (lf 16174915729) (lf 1103463281961631756) (lf 16174915729) (lf 16174915729)) (lf 141303419363505)) (node (node (lf 1269787) (lf 819740901202378780) (lf 1269787) (lf 1269787)) (node (lf 3557072917) (lf 9150503894947532996662) (lf 3557072917) (lf 3557072917)) (node (lf 66526426865689) (lf 1130525563401519142) (lf 66526426865689) (lf 66526426865689)) (lf 1153058959936815324)) (node (node (lf 87046200935750735069642768) (lf 8043600163634562908200) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033746499) (lf 1116994970223198266) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195735) (lf 6494001586253917896712) (lf 123710025195735) (lf 123710025195735)) (lf 3244363)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981879282806915079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 8855392010868080934952) (lf 11476967587) (lf 11476967587)) (node (lf 11953940561512599404548) (lf 8855446073854818779212) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 141302345490593) (lf 8781316788803793485836) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 139275) (lf 8486276976612030644248) (lf 139275) (lf 139275)) (node (lf 3288670245) (lf 8486457131592242069548) (lf 3288670245) (lf 3288670245)) (node (lf 1679437) (lf 9150593986731289870426) (lf 1679437) (lf 1679437)) (node (lf 62129454227497) (lf 792726999885283370) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 99516339626117) (lf 9150593950447406153752) (lf 99516339626117) (lf 99516339626117)) (node (lf 7449468971) (lf 8043744285419708792884) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 1130525562193559572) (lf 14698569875) (lf 14698569875)) (lf 1126035163149254866)) (node (node (lf 981886983818403986) (lf 963856089278496796) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 434201) (lf 8855419040162426601526) (lf 434201) (lf 434201)) (node (lf 136904298930329) (lf 1130511271360757822) (lf 136904298930329) (lf 136904298930329)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 112157300195339) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499043) (lf 8486511172588747358248) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840311429) (lf 963886875604074580) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 7969714100451206758426) (lf 1876069) (lf 1876069))) (node (node (lf 1695919) (lf 6863008534118911098904) (lf 1695919) (lf 1695919)) (node (lf 792726454291169416) (lf 8412724198492798189612) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8707854107422429315212) (lf 9150621011627589025888) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 7453376422963449479230) (lf 15906676941) (lf 15906676941))) (node (node (lf 12282224787) (lf 8855193845887406506012) (lf 12282224787) (lf 12282224787)) (node (lf 62125695688749) (lf 8855446060660679245876) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002018649834406084) (lf 1130494776672829472) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16712130791)) (node (node (lf 720662262378037388) (lf 1080949679992946716) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 32438948806682) (lf 9150666024534118629430) (lf 32438948806682) (lf 32438948806682)) (node (lf 122610245001371) (lf 1130534361507938372) (lf 122610245001371) (lf 122610245001371)) (lf 3277083))) (node (node (node (lf 1122313) (lf 6198808653873847435288) (lf 1122313) (lf 1122313)) (node (lf 8412526037914533249156) (lf 7822230229749414133804) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023109831) (lf 9150611997831264501844) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029942616135) (lf 7969849211738563002400) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 11879587985) (lf 7896125281440327368728) (lf 11879587985) (lf 11879587985)) (node (lf 95669055742114) (lf 7822239241346715402292) (lf 95669055742114) (lf 95669055742114)) (node (lf 16040714439) (lf 1130491476527284232) (lf 16040714439) (lf 16040714439)) (node (lf 131957436039342) (lf 1071967769371410506) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 48930482233353) (lf 8486313007608072929308) (lf 48930482233353) (lf 48930482233353)) (node (lf 1080961229026328744) (lf 8412553067204515938358) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14967038151) (lf 1130512369127571492) (lf 14967038151) (lf 14967038151)) (lf 140754200461528)) (node (node (lf 1302683) (lf 7896017203845363302440) (lf 1302683) (lf 1302683)) (node (lf 105015844192414) (lf 8412697184591615311930) (lf 105015844192414) (lf 105015844192414)) (node (lf 14832738461) (lf 1130534363252768862) (lf 14832738461) (lf 14832738461)) (lf 3178801))) (node (node (node (lf 1155085) (lf 7895963151853741735960) (lf 1155085) (lf 1155085)) (node (lf 819750800968704162) (lf 819749697295401004) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 50032947060803) (lf 8855446079352376918102) (lf 50032947060803) (lf 50032947060803)) (node (lf 135805726941351) (lf 7010555472807673069606) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 29139004497941) (lf 8265105198911463276568) (lf 29139004497941) (lf 29139004497941)) (node (lf 130303739125925) (lf 7896125296833490157620) (lf 130303739125925) (lf 130303739125925)) (node (lf 16175079569) (lf 1130493675819008012) (lf 16175079569) (lf 16175079569)) (lf 974931)) (node (node (lf 50031738740763) (lf 8043618171436002656284) (lf 50031738740763) (lf 50031738740763)) (node (lf 134152566636692) (lf 8412670160794827784246) (lf 134152566636692) (lf 134152566636692)) (node (lf 136903762043093) (lf 1130507971483648042) (lf 136903762043093) (lf 136903762043093)) (lf 7449862207)) (node (node (lf 88521223381137) (lf 819747498272145448) (lf 88521223381137) (lf 88521223381137)) (node (lf 13356277955) (lf 8486457149184428113996) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162911) (lf 8781442887394336833544) (lf 123710025162911) (lf 123710025162911)) (lf 3178857)))) (node (node (node (node (lf 1335443) (lf 1008905279020367879) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 8412679160297501147176) (lf 15235113123) (lf 15235113123)) (node (lf 15369543875) (lf 8855464088253328293964) (lf 15369543875) (lf 15369543875)) (node (lf 9445746397716005191840) (lf 8191075021639542636556) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 647185) (lf 6715425574329711493144) (lf 647185) (lf 647185)) (node (lf 7046766629) (lf 8043744281021662281772) (lf 7046766629) (lf 7046766629)) (node (lf 5167988748) (lf 1035947768177016922) (lf 5167988748) (lf 5167988748)) (node (lf 13282196222757368004648) (lf 7305766433879904206896) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 6641530511650192507012) (lf 9150611964845915668504) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702699) (lf 963869283418030132) (lf 11879702699) (lf 11879702699)) (node (lf 46734814781461) (lf 1130494776270176282) (lf 46734814781461) (lf 46734814781461)) (lf 2007221)) (node (node (lf 18143888236557) (lf 981870487788011548) (lf 18143888236557) (lf 18143888236557)) (node (lf 335897) (lf 1008906379203444790) (lf 335897) (lf 335897)) (node (lf 52232909905995) (lf 1103503967247908926) (lf 52232909905995) (lf 52232909905995)) (lf 3260681))) (node (node (node (lf 11074084997) (lf 1035945568885194763) (lf 11074084997) (lf 11074084997)) (node (lf 95119098552453) (lf 8486529186987256873000) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027664488512300269574) (lf 8486484175180238897236) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 57181383442500) (lf 6494001599448057430048) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 2214731789) (lf 8043600154838469885976) (lf 2214731789) (lf 2214731789)) (node (lf 1400875) (lf 8486529189186280128556) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 1035953265735155812) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 8781560010671462629438) (lf 1957999) (lf 1957999))) (node (node (lf 100066162573458) (lf 7527046286976412385308) (lf 100066162573458) (lf 100066162573458)) (node (lf 7583703085) (lf 8855464075059188760628) (lf 7583703085) (lf 7583703085)) (node (lf 9003002018649834291348) (lf 1130511269347491872) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16577781943)) (node (node (lf 990879889489035404) (lf 7822194198753371848744) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 137451705688218) (lf 9150503897146556252218) (lf 137451705688218) (lf 137451705688218)) (node (lf 9224371956933029609626) (lf 138001997692998) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178789))) (node (node (node (lf 9740061023700435124228) (lf 7895909108658213191704) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88858040197222780681601030) (lf 8412526040109193527340) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13356277897) (lf 1080980466318524500) (lf 13356277897) (lf 13356277897)) (node (lf 57731273252903) (lf 8191327234213792120864) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812111379) (lf 918817893981454360) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 8412535051706494795828) (lf 1417261) (lf 1417261)) (node (lf 1843407) (lf 1130507969201946632) (lf 1843407) (lf 1843407)) (lf 62129856913457)) (node (node (lf 10268876937) (lf 6863008536317934354460) (lf 10268876937) (lf 10268876937)) (node (lf 1080961228892078224) (lf 7822338321638029361206) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 53332287348821) (lf 1130534359360454692) (lf 53332287348821) (lf 53332287348821)) (lf 2056429)) (node (node (lf 1826975) (lf 8486313014205142695976) (lf 1826975) (lf 1826975)) (node (lf 516145) (lf 9150593969139103825978) (lf 516145) (lf 516145)) (node (lf 6510338139) (lf 6124949611188743929864) (lf 6510338139) (lf 6510338139)) (lf 3178821))) (node (node (node (lf 81000833945388945089052676) (lf 8486258962213521129496) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1035927981531652258) (lf 8412553061706957799468) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99739700883462732043010058) (lf 8855464093750886432854) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108016365720846502) (lf 7305766428382346068006) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 86321931657363) (lf 8855401009271242670104) (lf 86321931657363) (lf 86321931657363)) (node (lf 792728653582860428) (lf 8486421107193269551156) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 1130507969470382092) (lf 6107603027) (lf 6107603027)) (lf 679987)) (node (node (lf 85232590957989897410068490) (lf 8486421093999130017820) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638307680295) (lf 9150539923744552026166) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709622509721) (lf 1130522265135022122) (lf 123709622509721) (lf 123709622509721)) (lf 7382745150)) (node (node (lf 1008894837821505688) (lf 8412553059507934543912) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 13624729795) (lf 8265105227498765598796) (lf 13624729795) (lf 13624729795)) (node (lf 1008928926708973726) (lf 5903624713299868942348) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3342697))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 8265060171711282511912) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 8265123241897275113548) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 7010429357724455305228) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 112710479093893) (lf 6715389545532692463640) (lf 112710479093893) (lf 112710479093893)) (node (lf 57727112241189) (lf 8412634126500250615852) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410282221763) (lf 1080981565830152278) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454243941) (lf 8191246172719034187814) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 117110136283283) (lf 981868288764755992) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 8043735278220454035508) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 1130534357749841932) (lf 14698586323) (lf 14698586323)) (lf 2007251)) (node (node (lf 120409073885339) (lf 8412670146501176623132) (lf 120409073885339) (lf 120409073885339)) (node (lf 450613) (lf 963870382929657910) (lf 450613) (lf 450613)) (node (lf 136904298930389) (lf 1103489672657010736) (lf 136904298930389) (lf 136904298930389)) (lf 3187075))) (node (node (node (lf 872488965) (lf 1080962874132037643) (lf 872488965) (lf 872488965)) (node (lf 55528357437477) (lf 8265123222106065813544) (lf 55528357437477) (lf 55528357437477)) (node (lf 15369609413) (lf 1080976068272013388) (lf 15369609413) (lf 15369609413)) (node (lf 7181459491) (lf 7969687075554907602964) (lf 7181459491) (lf 7181459491))) (node (node (lf 647215) (lf 8043591147639215128600) (lf 647215) (lf 647215)) (node (lf 7046766601) (lf 9150548925446248644652) (lf 7046766601) (lf 7046766601)) (node (lf 112713566560397) (lf 9150666044325327929434) (lf 112713566560397) (lf 112713566560397)) (node (lf 60480320979018) (lf 972874283515314224) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 7822230220957885309060) (lf 1116976278525526040) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226795) (lf 8486484157588052852788) (lf 12819226795) (lf 12819226795)) (node (lf 48384216432660) (lf 1130512368456482842) (lf 48384216432660) (lf 48384216432660)) (lf 8121147447)) (node (node (lf 15944663597068) (lf 8486529180390187106332) (lf 15944663597068) (lf 15944663597068)) (node (lf 34638576115755) (lf 8855464076158700388406) (lf 34638576115755) (lf 34638576115755)) (node (lf 51683154083866) (lf 1130514570298343492) (lf 51683154083866) (lf 51683154083866)) (lf 3162383))) (node (node (node (lf 11074183301) (lf 1035951066443415563) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499013) (lf 9150620980841263448104) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893165251) (lf 8486511196778003169364) (lf 13893165251) (lf 13893165251)) (node (lf 1099008066820260036) (lf 7010555469509138186272) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 9731940489) (lf 8855256894083166552088) (lf 9731940489) (lf 9731940489)) (node (lf 90068884478223274941366282) (lf 8855473077860397006892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695943) (lf 9150666049822886068324) (lf 1695943) (lf 1695943)) (node (lf 7449960527) (lf 8781623064364780814404) (lf 7449960527) (lf 7449960527))) (node (node (lf 1253401) (lf 9150359765465805717532) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 1080962874132480052) (lf 132503030849709) (lf 132503030849709)) (node (lf 531476438982516818) (lf 137999447556128) (lf 531476438982516818) (lf 531476438982516818)) (lf 8121147481)) (node (node (lf 4228112411) (lf 8486276985408123666472) (lf 4228112411) (lf 4228112411)) (node (lf 516155) (lf 8855392020763685584954) (lf 516155) (lf 516155)) (node (lf 14832853197) (lf 1130525566756962392) (lf 14832853197) (lf 14832853197)) (lf 3309863))) (node (node (node (lf 11342585993) (lf 8855139800492854706200) (lf 11342585993) (lf 11342585993)) (node (lf 100616656707747) (lf 7527091331768779194412) (lf 100616656707747) (lf 100616656707747)) (node (lf 1613961) (lf 8486484176279750525014) (lf 1613961) (lf 1613961)) (node (lf 65427854647335) (lf 747687705076613156) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 10403094675) (lf 8265096191712208519192) (lf 10403094675) (lf 10403094675)) (node (lf 26391299309604) (lf 8043618184630142189620) (lf 26391299309604) (lf 26391299309604)) (node (lf 1679505) (lf 1130525561388253192) (lf 1679505) (lf 1679505)) (lf 16175194349)) (node (node (lf 88520954912905) (lf 8264961085922410414108) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482805) (lf 8486421108292781178934) (lf 1482805) (lf 1482805)) (node (lf 66526426882073) (lf 1130512369261789222) (lf 66526426882073) (lf 66526426882073)) (lf 2007277)) (node (node (lf 53328528777233) (lf 7527091329569755938856) (lf 53328528777233) (lf 53328528777233)) (node (lf 1597507) (lf 8855473085556978401338) (lf 1597507) (lf 1597507)) (node (lf 6376087631) (lf 738665112659066888) (lf 6376087631) (lf 6376087631)) (lf 3293511)))) (node (node (node (node (lf 286739) (lf 1035920280117379083) (lf 286739) (lf 286739)) (node (lf 3422904355) (lf 8412670153098246389800) (lf 3422904355) (lf 3422904355)) (node (lf 46734412128261) (lf 8412724216084984234060) (lf 46734412128261) (lf 46734412128261)) (node (lf 6510280736) (lf 7969660049559096819724) (lf 6510280736) (lf 6510280736))) (node (node (lf 918828891648401540) (lf 8043555118842196099096) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 2751782921) (lf 7896161321232462676012) (lf 2751782921) (lf 2751782921)) (node (lf 119860593524939) (lf 8486511200076538052698) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129454243881) (lf 972868785957175334) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 99516071190661) (lf 8486511163792654336024) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449485359) (lf 954862084163272756) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 1130507970007253012) (lf 14430134467) (lf 14430134467)) (lf 2056419)) (node (node (lf 837756402579759250) (lf 9150539909450900865052) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 991287) (lf 8412697182392592056374) (lf 991287) (lf 991287)) (node (lf 136903762026649) (lf 1130525564072607792) (lf 136903762026649) (lf 136903762026649)) (lf 3260675))) (node (node (node (lf 1409392645) (lf 102261695397899) (lf 1409392645) (lf 1409392645)) (node (lf 95119098552483) (lf 8855419032465845207080) (lf 95119098552483) (lf 95119098552483)) (node (lf 15369543813) (lf 8265105231896812109908) (lf 15369543813) (lf 15369543813)) (node (lf 15504007363) (lf 7010483408616565243930) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695889) (lf 810731502924365848) (lf 1695889) (lf 1695889)) (node (lf 97318121808009) (lf 981879283881033772) (lf 97318121808009) (lf 97318121808009)) (node (lf 14832738445) (lf 9150612004428334268512) (lf 14832738445) (lf 14832738445)) (node (lf 16175177957) (lf 7969876249829001691198) (lf 16175177957) (lf 16175177957))) (node (node (lf 12282224793) (lf 8264898035527627112476) (lf 12282224793) (lf 12282224793)) (node (lf 16040583343) (lf 8412724202890844700724) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 137999044902938) (lf 117112149942421) (lf 117112149942421)) (lf 7986798679)) (node (node (lf 121506572230805) (lf 1035913683316555804) (lf 121506572230805) (lf 121506572230805)) (node (lf 34088820293674) (lf 9150620988537844842550) (lf 34088820293674) (lf 34088820293674)) (node (lf 121510733439179) (lf 134703328591940) (lf 121510733439179) (lf 121510733439179)) (lf 3293455))) (node (node (node (lf 73735) (lf 1080990361923141643) (lf 73735) (lf 73735)) (node (lf 6641602578041397330052) (lf 6715425585324827770924) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503843527) (lf 8486529211176512684116) (lf 15503843527) (lf 15503843527)) (node (lf 1099008066820014244) (lf 792721502327144480) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 10805715081) (lf 8486340027006813945880) (lf 10805715081) (lf 10805715081)) (node (lf 102815948431523) (lf 9150666019036560490540) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 1117024657037197418) (lf 14966972619) (lf 14966972619)) (node (lf 132507192058031) (lf 999907975907491910) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 48929945329673) (lf 7896017197248293535772) (lf 48929945329673) (lf 48929945329673)) (node (lf 132503030833297) (lf 7896044233139708969014) (lf 132503030833297) (lf 132503030833297)) (node (lf 16577667287) (lf 1130500274499485732) (lf 16577667287) (lf 16577667287)) (lf 140754200477940)) (node (node (lf 1319071) (lf 6715425583125804515368) (lf 1319071) (lf 1319071)) (node (lf 105015911309487) (lf 8412679170193105797178) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101304989) (lf 1130534362850115672) (lf 15101304989) (lf 15101304989)) (lf 3244331))) (node (node (node (lf 221195) (lf 6715371531134182948888) (lf 221195) (lf 221195)) (node (lf 127005875314855) (lf 8264961094718503436332) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 8412724221582542372950) (lf 1663051) (lf 1663051)) (node (lf 131407143526567) (lf 1071946878650482724) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14161240211) (lf 8855392002071987912728) (lf 14161240211) (lf 14161240211)) (node (lf 97318390292645) (lf 8855274923874838855732) (lf 97318390292645) (lf 97318390292645)) (node (lf 1974497) (lf 1130484879725854732) (lf 1974497) (lf 1974497)) (lf 16175194289)) (node (node (lf 50029859676187) (lf 8855256896282189807644) (lf 50029859676187) (lf 50029859676187)) (node (lf 29140413874196) (lf 7896161326730020814902) (lf 29140413874196) (lf 29140413874196)) (node (lf 66526963769369) (lf 137999850209318) (lf 66526963769369) (lf 66526963769369)) (lf 7986864223)) (node (node (lf 88521357631641) (lf 8264961092519480180776) (lf 88521357631641) (lf 88521357631641)) (node (lf 5570617411) (lf 9150666026733141884986) (lf 5570617411) (lf 5570617411)) (node (lf 123710025195727) (lf 747672311913824264) (lf 123710025195727) (lf 123710025195727)) (lf 3260747)))) (node (node (node (node (lf 1204357) (lf 1026915279751708683) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 9150539916047970631720) (lf 15235063971) (lf 15235063971)) (node (lf 11953940565910645915652) (lf 9150593979034708475980) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15101304993) (lf 7969687071156861091852) (lf 15101304993) (lf 15101304993))) (node (node (lf 139271) (lf 774702705905336344) (lf 139271) (lf 139271)) (node (lf 26940786647049) (lf 954857686116761644) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 8486529214475047567450) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500738601) (lf 7305766430581369323562) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 117108525670533) (lf 8486529178191163850776) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228243495) (lf 8265105214304626065460) (lf 4228243495) (lf 4228243495)) (node (lf 8043744303020015894674) (lf 1130534358286712852) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2040053)) (node (node (lf 981886983952621714) (lf 9150548916650155622428) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 991285) (lf 9150566945342316298294) (lf 991285) (lf 991285)) (node (lf 16711884953) (lf 1130512370872401982) (lf 16711884953) (lf 16711884953)) (lf 3178761))) (node (node (node (lf 4630814725) (lf 1080976068271767563) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565667) (lf 1008898682622050344) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182341) (lf 8855401042256591503444) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731139264581) (lf 7010510430214329516058) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 113261375897744) (lf 7527091320773662916632) (lf 113261375897744) (lf 113261375897744)) (node (lf 92919873962120) (lf 1008900881645305900) (lf 92919873962120) (lf 92919873962120)) (node (lf 1695823) (lf 1080987063388291168) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 7969885257028256448574) (lf 15906676909) (lf 15906676909))) (node (node (lf 14429708435) (lf 9150341751067296202780) (lf 14429708435) (lf 14429708435)) (node (lf 3288703017) (lf 9150593965840568942644) (lf 3288703017) (lf 3288703017)) (node (lf 9003002018649834406036) (lf 1130496975696117792) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16712130775)) (node (node (lf 990879889489084564) (lf 1116978477548781596) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 279255615845777434) (lf 8043699252721969889338) (lf 279255615845777434) (lf 279255615845777434)) (node (lf 120410684874907) (lf 1130514570432561222) (lf 120410684874907) (lf 120410684874907)) (lf 3293467))) (node (node (node (lf 22541666230281) (lf 6346382606463792283672) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412526040113556504708) (lf 7896017206044386557996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575865442498) (lf 1035944469642133588) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 61029942616103) (lf 8191210140623480274976) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1319057) (lf 8265060162915189489688) (lf 1319057) (lf 1319057)) (node (lf 102266259734699) (lf 7896026217641687826484) (lf 102266259734699) (lf 102266259734699)) (node (lf 16040845519) (lf 1130494775062216712) (lf 16040845519) (lf 16040845519)) (node (lf 1080995317645164718) (lf 999917871512141912) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5972959257) (lf 810733701947621404) (lf 5972959257) (lf 5972959257)) (node (lf 8855234388183685070992) (lf 8486340043499488362550) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16577650887) (lf 1130514568150859812) (lf 16577650887) (lf 16577650887)) (lf 2056411)) (node (node (lf 12819095707) (lf 8043591156435308150824) (lf 12819095707) (lf 12819095707)) (node (lf 105015844126878) (lf 8486484160886587736122) (lf 105015844126878) (lf 105015844126878)) (node (lf 8265136760400524181660) (lf 134706147213416) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3244337))) (node (node (node (lf 42333143932933) (lf 8043537104443686584344) (lf 42333143932933) (lf 42333143932933)) (node (lf 1035923583082487970) (lf 9150404810258172526636) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 58829979623499) (lf 9150593984532266614870) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143297191) (lf 792724800862027814) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 46731190542357) (lf 8412679151501408124952) (lf 46731190542357) (lf 46731190542357)) (node (lf 130303739125901) (lf 8043699249423435006004) (lf 130303739125901) (lf 130303739125901)) (node (lf 1080987069697327248) (lf 1130494775330652172) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 974899)) (node (node (lf 85231410240267290920763402) (lf 837755299711893532) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 134152566636692) (lf 8486457137089800208438) (lf 134152566636692) (lf 134152566636692)) (node (lf 119311441764505) (lf 1130511270018580522) (lf 119311441764505) (lf 119311441764505)) (lf 7919747166)) (node (node (lf 123705863938201) (lf 8855256902879259574312) (lf 123705863938201) (lf 123705863938201)) (node (lf 13624713411) (lf 954875278302806092) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099727) (lf 8781623031379431981064) (lf 122610245099727) (lf 122610245099727)) (lf 3211625)))) (node (node (node (node (lf 1597587) (lf 1026919677798285323) (lf 1597587) (lf 1597587)) (node (lf 1017906985415508131) (lf 8486466136592473571368) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 117111747289283) (lf 9150611993433217990732) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 720652913172807692) (lf 1859683) (lf 1859683))) (node (node (lf 253963) (lf 6862999526919656341528) (lf 253963) (lf 253963)) (node (lf 57727112224777) (lf 8265105209906579554348) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336164282380) (lf 8855473103149164445786) (lf 42336164282380) (lf 42336164282380)) (node (lf 13282196226605860044840) (lf 7969849220534656024624) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 7822122132367603810436) (lf 1035911484293300248) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702695) (lf 8855401024664405458996) (lf 11879702695) (lf 11879702695)) (node (lf 48384216547396) (lf 1130496975293464602) (lf 48384216547396) (lf 48384216547396)) (lf 2023543)) (node (node (lf 15944730714125) (lf 9150566931048665137180) (lf 15944730714125) (lf 15944730714125)) (node (lf 991273) (lf 8855446061760190873654) (lf 991273) (lf 991273)) (node (lf 52232909905947) (lf 1130525565012131902) (lf 52232909905947) (lf 52232909905947)) (lf 3293449))) (node (node (node (lf 13221568645) (lf 1035947767908483083) (lf 13221568645) (lf 13221568645)) (node (lf 125905692598437) (lf 8855464068462118993960) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736546106338197510) (lf 981901274113589332) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57181383442468) (lf 7010510433512864399392) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 3288473613) (lf 8264961083723387158552) (lf 3288473613) (lf 3288473613)) (node (lf 58827831877675) (lf 1026915280154820652) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 8855473108646722584676) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929895) (lf 972881980096708670) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117658348617874) (lf 7822194192156302082076) (lf 117658348617874) (lf 117658348617874)) (node (lf 7583703081) (lf 9150611980239078457396) (lf 7583703081) (lf 7583703081)) (node (lf 1761367) (lf 1130512368859136032) (lf 1761367) (lf 1761367)) (lf 16577650871)) (node (node (lf 1302559) (lf 7895981175048344272936) (lf 1302559) (lf 1302559)) (node (lf 1126004372998013082) (lf 7896161328929044070458) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224362949183415074970) (lf 1130534361642156102) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227941))) (node (node (node (lf 9740061028098481635332) (lf 8043483061248158040088) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 88859811084653856798556166) (lf 8486313016404165951532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1777863) (lf 1117009263874359380) (lf 1777863) (lf 1777863)) (node (lf 61029808365607) (lf 8781623044573571514400) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 3422724115) (lf 8855355973274968883224) (lf 3422724115) (lf 3422724115)) (node (lf 26941055131685) (lf 8486322028001467220020) (lf 26941055131685) (lf 26941055131685)) (node (lf 1974479) (lf 1103489669972656136) (lf 1974479) (lf 1974479)) (lf 7584202856)) (node (node (lf 14563877013) (lf 7527091322972686172188) (lf 14563877013) (lf 14563877013)) (node (lf 3691421747) (lf 7896125297933001785398) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882133) (lf 1130496976098770982) (lf 66526426882133) (lf 66526426882133)) (lf 2056413)) (node (node (lf 14966841503) (lf 810740299017388072) (lf 14966841503) (lf 14966841503)) (node (lf 516129) (lf 1026922976736215098) (lf 516129) (lf 516129)) (node (lf 6510338135) (lf 7010429355525432049672) (lf 6510338135) (lf 6510338135)) (lf 3195205))) (node (node (node (lf 81000834017446539126980612) (lf 756688307395821592) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1384489) (lf 837764095804915756) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385855918090) (lf 9150611998930776129622) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1071983720075411622) (lf 7969849215037097885734) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 99516071190675) (lf 9150548914451132366872) (lf 99516071190675) (lf 99516071190675)) (node (lf 1062946280693907620) (lf 918833287144243252) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5704933443) (lf 1130512367516958732) (lf 5704933443) (lf 5704933443)) (lf 64877763379250)) (node (node (lf 102815008792731) (lf 918820093004709916) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292327) (lf 8043744286519220420662) (lf 12819292327) (lf 12819292327)) (node (lf 16711885015) (lf 1130525563669954602) (lf 16711885015) (lf 16711885015)) (lf 17249018097)) (node (node (lf 1008894837821505680) (lf 8486340035802906968104) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14161600707) (lf 8412679180088710447180) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926708908190) (lf 6051198665889813790732) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244399))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 9150503887250951602216) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 981896876067078220) (lf 1613893) (lf 1613893)) (node (lf 6510329944) (lf 7231790286609372577804) (lf 6510329944) (lf 6510329944))) (node (node (lf 112711552966797) (lf 7527046284777389129752) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288670247) (lf 8486421102795223040044) (lf 3288670247) (lf 3288670247)) (node (lf 120410416439491) (lf 1117010363385987158) (lf 120410416439491) (lf 120410416439491)) (node (lf 66527500755045) (lf 891803992664358950) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 86321931657349) (lf 8855419023669752184856) (lf 86321931657349) (lf 86321931657349)) (node (lf 3288719403) (lf 8265096207105371308084) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 1130488178797658132) (lf 14295916739) (lf 14295916739)) (lf 2056439)) (node (node (lf 102815008776339) (lf 8486457122796149047324) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120623157) (lf 8855401025763917086774) (lf 8120623157) (lf 8120623157)) (node (lf 123709622493337) (lf 1130512369932877872) (lf 123709622493337) (lf 123709622493337)) (lf 3195139))) (node (node (node (lf 1409359877) (lf 1035927976698888203) (lf 1409359877) (lf 1409359877)) (node (lf 55528894308389) (lf 8412697174696010661928) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758931077) (lf 1117004865827848268) (lf 13758931077) (lf 13758931077)) (node (lf 15504023779) (lf 7010483405318030360596) (lf 15504023779) (lf 15504023779))) (node (node (lf 81605370723245044590002182) (lf 8264952076524132401176) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318121824421) (lf 8265123224305089069100) (lf 97318121824421) (lf 97318121824421)) (node (lf 130305886871693) (lf 8486529217773582450784) (lf 130305886871693) (lf 130305886871693)) (node (lf 60480320978986) (lf 8781623053369664536624) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 10671562899) (lf 9150666008041444212760) (lf 10671562899) (lf 10671562899)) (node (lf 16040452267) (lf 981883681927544884) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237843) (lf 1130514567479771162) (lf 121510599237843) (lf 121510599237843)) (lf 974951)) (node (node (lf 17594132365324) (lf 1026906484061798428) (lf 17594132365324) (lf 17594132365324)) (node (lf 34638576115739) (lf 9150611981338590085174) (lf 34638576115739) (lf 34638576115739)) (node (lf 51683154018330) (lf 1103500669115629636) (lf 51683154018330) (lf 51683154018330)) (lf 3211535))) (node (node (node (lf 13221666949) (lf 1035953265466703883) (lf 13221666949) (lf 13221666949)) (node (lf 125906229502117) (lf 1080956277062713384) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430036163) (lf 1008922871877861460) (lf 14430036163) (lf 14430036163)) (node (lf 1099008066820260004) (lf 7305703374689027883040) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10805715085) (lf 9150404799263056248856) (lf 10805715085) (lf 10805715085)) (node (lf 90068884532267570048622602) (lf 9150620983040286703660) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1827023) (lf 1080990361923174502) (lf 1827023) (lf 1827023)) (node (lf 7449960495) (lf 1071964470836527172) (lf 7449960495) (lf 7449960495))) (node (node (lf 18143619751945) (lf 6715425576528734748700) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030849705) (lf 1116991671688314932) (lf 132503030849705) (lf 132503030849705)) (node (lf 531473140380483654) (lf 1130534359092019232) (lf 531473140380483654) (lf 531473140380483654)) (lf 8121032793)) (node (node (lf 6375596059) (lf 774711501998358568) (lf 6375596059) (lf 6375596059)) (node (lf 516151) (lf 9150539925943575281722) (lf 516151) (lf 516151)) (node (lf 14832853149) (lf 134704670769240) (lf 14832853149) (lf 14832853149)) (lf 3326247))) (node (node (node (lf 11342651529) (lf 9150287705672744402968) (lf 11342651529) (lf 11342651529)) (node (lf 127004935774371) (lf 7822239236948668891180) (lf 127004935774371) (lf 127004935774371)) (node (lf 14564237449) (lf 981902373625217110) (lf 14564237449) (lf 14564237449)) (node (lf 4353927054535982596166) (lf 792723701350400036) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 14161191059) (lf 8412670144302153367576) (lf 14161191059) (lf 14161191059)) (node (lf 26391299309580) (lf 8412553066105004310580) (lf 26391299309580) (lf 26391299309580)) (node (lf 16175079629) (lf 137997836943368) (lf 16175079629) (lf 16175079629)) (lf 132507192107185)) (node (node (lf 119307817394313) (lf 8412535038512355262492) (lf 119307817394313) (lf 119307817394313)) (node (lf 3557187621) (lf 918834386655871030) (lf 3557187621) (lf 3557187621)) (node (lf 66526963769429) (lf 1130514568285077542) (lf 66526963769429) (lf 66526963769429)) (lf 2007261)) (node (node (lf 6509830173) (lf 7822239234749645635624) (lf 6509830173) (lf 6509830173)) (node (lf 4765294659) (lf 9150620990736868098106) (lf 4765294659) (lf 4765294659)) (node (lf 6376087583) (lf 8781388844198808289288) (lf 6376087583) (lf 6376087583)) (lf 3342663)))) (node (node (node (node (lf 548883) (lf 1080956277062172683) (lf 548883) (lf 548883)) (node (lf 6644129827) (lf 8486457129393218813992) (lf 6644129827) (lf 6644129827)) (node (lf 55531042021381) (lf 8486511192379956658252) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101321433) (lf 8191020978444014092300) (lf 15101321433) (lf 15101321433))) (node (node (lf 918828892453732493) (lf 8264916047727113371672) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7046766631) (lf 8265096202707324796972) (lf 7046766631) (lf 7046766631)) (node (lf 119860459299010) (lf 1008926170412744794) (lf 119860459299010) (lf 119860459299010)) (node (lf 66527500754985) (lf 999890383721447462) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117108257235077) (lf 1008889886529028120) (lf 117108257235077) (lf 117108257235077)) (node (lf 3154468903) (lf 8855392017465150701620) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 1130512368053829652) (lf 14430134419) (lf 14430134419)) (lf 2056403)) (node (node (lf 981871590655615122) (lf 8265105201110486532124) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120623129) (lf 8486484158687564480566) (lf 8120623129) (lf 8120623129)) (node (lf 16711950553) (lf 138000521297968) (lf 16711950553) (lf 16711950553)) (lf 3293443))) (node (node (node (lf 2483134469) (lf 1026932871938015243) (lf 2483134469) (lf 2483134469)) (node (lf 99517145063587) (lf 9150566937645734903848) (lf 99517145063587) (lf 99517145063587)) (node (lf 125908377247941) (lf 8412679184486756958292) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 7231844337501482516506) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433759) (lf 8855247886883911794712) (lf 1433759) (lf 1433759)) (node (lf 792726454291169416) (lf 8855419034664868462636) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15906480269) (lf 1035951066711900256) (lf 15906480269) (lf 15906480269)) (node (lf 16175177933) (lf 8191237178713918963774) (lf 16175177933) (lf 16175177933))) (node (node (lf 14429708441) (lf 8412471988117571960860) (lf 14429708441) (lf 14429708441)) (node (lf 8781505959783715651750) (lf 8486511179185817124916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510599237781) (lf 1130534358689366042) (lf 121510599237781) (lf 121510599237781)) (lf 7986798647)) (node (node (lf 88521223348365) (lf 8855473069064303984668) (lf 88521223348365) (lf 88521223348365)) (node (lf 34088820293658) (lf 1080963973644107830) (lf 34088820293658) (lf 34088820293658)) (node (lf 121510733439131) (lf 138001863475268) (lf 121510733439131) (lf 121510733439131)) (lf 3326223))) (node (node (node (lf 319495) (lf 1117019159478976523) (lf 319495) (lf 319495)) (node (lf 8412526040113757855906) (lf 6862999537914772619308) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503909063) (lf 1026937270387376212) (lf 15503909063) (lf 15503909063)) (node (lf 1892455) (lf 7231979448788838760480) (lf 1892455) (lf 1892455))) (node (node (lf 11879456905) (lf 9150422813661565763608) (lf 11879456905) (lf 11879456905)) (node (lf 102816082649251) (lf 6863008549512073887796) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714443) (lf 1130480481410842632) (lf 16040714443) (lf 16040714443)) (node (lf 131957436235982) (lf 8781650087062056714310) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 5972893717) (lf 8264952078723155656732) (lf 5972893717) (lf 5972893717)) (node (lf 132503030800529) (lf 8043618185729653817398) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430134471) (lf 1130507971080994852) (lf 14430134471) (lf 14430134471)) (lf 1153058410315284696)) (node (node (lf 12819112095) (lf 7527082322370501181480) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309471) (lf 9150548933142830039098) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832804045) (lf 138003608305758) (lf 14832804045) (lf 14832804045)) (lf 3260715))) (node (node (node (lf 352267) (lf 7527028270378879615000) (lf 352267) (lf 352267)) (node (lf 127005875298467) (lf 8412535047308448284716) (lf 127005875298467) (lf 127005875298467)) (node (lf 50033081294923) (lf 8486511197877514797142) (lf 50033081294923) (lf 50033081294923)) (node (lf 127008828350631) (lf 7010528451209908797478) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1220629) (lf 9150539907251877609496) (lf 1220629) (lf 1220629)) (node (lf 97318390292621) (lf 9150422829054728552500) (lf 97318390292621) (lf 97318390292621)) (node (lf 1843345) (lf 1130488178260787212) (lf 1843345) (lf 1843345)) (lf 1153054011731837104)) (node (node (lf 50029725442067) (lf 9150404801462079504412) (lf 50029725442067) (lf 50029725442067)) (node (lf 16376045732) (lf 8043735279319965663286) (lf 16376045732) (lf 16376045732)) (node (lf 123709622509781) (lf 1130534359494672422) (lf 123709622509781) (lf 123709622509781)) (lf 7986864191)) (node (node (lf 123705863954589) (lf 8412535045109425029160) (lf 123705863954589) (lf 123705863954589)) (node (lf 5570650179) (lf 8265096220299510841420) (lf 5570650179) (lf 5570650179)) (node (lf 123710025195679) (lf 8191147077034557440008) (lf 123710025195679) (lf 123710025195679)) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 1035922479140667399) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 8043744278822639026216) (lf 11476983971) (lf 11476983971)) (node (lf 13758931139) (lf 8486529206778466173004) (lf 13758931139) (lf 13758931139)) (node (lf 15101272225) (lf 6051252709085342334988) (lf 15101272225) (lf 15101272225))) (node (node (lf 253969) (lf 8855211858086892765208) (lf 253969) (lf 253969)) (node (lf 57727649128485) (lf 8855392013067104190508) (lf 57727649128485) (lf 57727649128485)) (node (lf 5167988804) (lf 1026940568922259546) (lf 5167988804) (lf 5167988804)) (node (lf 66528037642281) (lf 855777394668585002) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 117110136348821) (lf 1026904285038542872) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 8412679166894570913844) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 1130491477735243802) (lf 1744981) (lf 1744981)) (lf 2007269)) (node (node (lf 1286173) (lf 8265123215508996046876) (lf 1286173) (lf 1286173)) (node (lf 8120606761) (lf 8412724203990356328502) (lf 8120606761) (lf 8120606761)) (node (lf 9150593986187843240088) (lf 1130514569895690302) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3211529))) (node (node (node (lf 9463472261) (lf 1035944469373550603) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436579) (lf 8855446054063609479208) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172895966150788) (lf 9150548947436481200212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139264549) (lf 747682207518474266) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1187857) (lf 7822239225953552613400) (lf 1187857) (lf 1187857)) (node (lf 96768366002312) (lf 8855446056262632734764) (lf 96768366002312) (lf 96768366002312)) (node (lf 5302214727) (lf 1117015860944126048) (lf 5302214727) (lf 5302214727)) (node (lf 15906480301) (lf 891817186803892286) (lf 15906480301) (lf 15906480301))) (node (node (lf 14429905043) (lf 6641602571436743295004) (lf 14429905043) (lf 14429905043)) (node (lf 62125695672361) (lf 8486529193584326639668) (lf 62125695672361) (lf 62125695672361)) (node (lf 9002984002601856041108) (lf 1130500274231050272) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16712130743)) (node (node (lf 990879889489084556) (lf 9150666010240467468316) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 105015911211163) (lf 8486421110491804434490) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675210) (lf 1130522267014070342) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178785))) (node (node (node (lf 79790579942186610048679940) (lf 6641530511643681980440) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113757855876) (lf 8043591158634331406380) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630405) (lf 8855473099850629562452) (lf 1630405) (lf 1630405)) (node (lf 65427989127239) (lf 855771897110446112) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1450129) (lf 8412634115505134338072) (lf 1450129) (lf 1450129)) (node (lf 102266125508770) (lf 8043600170231632674868) (lf 102266125508770) (lf 102266125508770)) (node (lf 1695949) (lf 1130496974085505032) (lf 1695949) (lf 1695949)) (node (lf 131407076245678) (lf 1071975465952804952) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5972893705) (lf 8855247889082935050268) (lf 5972893705) (lf 5972893705)) (node (lf 1080961229026328720) (lf 837769593363054646) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798002144061571270) (lf 1130522264732368932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056379)) (node (node (lf 14966579355) (lf 8264952085320225423400) (lf 14966579355) (lf 14966579355)) (node (lf 105015575691422) (lf 981886980462428218) (lf 105015575691422) (lf 105015575691422)) (node (lf 1826911) (lf 138004682096744) (lf 1826911) (lf 1826911)) (lf 3277107))) (node (node (node (lf 42334217805837) (lf 8264898033328603856920) (lf 42334217805837) (lf 42334217805837)) (node (lf 1035927981128999074) (lf 7822257251347178405932) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 58829979639883) (lf 8486529212276024311894) (lf 58829979639883) (lf 58829979639883)) (node (lf 135805189808295) (lf 8781442903887011250214) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 46732801155093) (lf 8486466127796380549144) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318390243469) (lf 8265060178308352278580) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1130496974353940492) (lf 1728595) (lf 1728595)) (lf 811091)) (node (node (lf 85232590831888008332066826) (lf 9150422815860589019164) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1499191) (lf 954863183674900534) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 1130512369530224682) (lf 15101272279) (lf 15101272279)) (lf 7919747134)) (node (node (lf 123705863938193) (lf 9150404808059149271080) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161584323) (lf 8855392030659290234956) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099679) (lf 1071931485487693832) (lf 122610245099679) (lf 122610245099679)) (lf 3228009)))) (node (node (node (node (lf 1597603) (lf 1035926877187244043) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 963862686348263464) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 1035940071595622476) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913040483) (lf 8781442889593360089100) (lf 6913040483) (lf 6913040483))) (node (node (lf 253959) (lf 7527082313574408159256) (lf 253959) (lf 253959)) (node (lf 3288670217) (lf 8412679162496524402732) (lf 3288670217) (lf 3288670217)) (node (lf 5167939596) (lf 9150621008329054142554) (lf 5167939596) (lf 5167939596)) (node (lf 61030076801099) (lf 8191210149419573297200) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 7822230220957885309074) (lf 8855473066865280729112) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819243183) (lf 9150548929844295155764) (lf 12819243183) (lf 12819243183)) (node (lf 48384216547348) (lf 1130500273828397082) (lf 48384216547348) (lf 48384216547348)) (lf 991351)) (node (node (lf 18143888187405) (lf 8412724189696705167388) (lf 18143888187405) (lf 18143888187405)) (node (lf 991257) (lf 9150593966940080570422) (lf 991257) (lf 991257)) (node (lf 52232909840411) (lf 138001460822078) (lf 52232909840411) (lf 52232909840411)) (lf 3326217))) (node (node (node (lf 10000375941) (lf 119853881704455) (lf 10000375941) (lf 10000375941)) (node (lf 99517145063557) (lf 9150611973642008690728) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736550504384708614) (lf 8855419056655101018196) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 55531914428452) (lf 7969741125347505913888) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 2214731785) (lf 8412535036313332006936) (lf 2214731785) (lf 2214731785)) (node (lf 58827831894059) (lf 8855464070661142249516) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731143) (lf 9150621013826612281444) (lf 7449731143) (lf 7449731143)) (node (lf 7584211051) (lf 999903577860980798) (lf 7584211051) (lf 7584211051))) (node (node (lf 117659959230610) (lf 8412490002516081475612) (lf 117659959230610) (lf 117659959230610)) (node (lf 7583703057) (lf 1035926877456089140) (lf 7583703057) (lf 7583703057)) (node (lf 52232775721031) (lf 1130514567882424352) (lf 52232775721031) (lf 52232775721031)) (lf 1117028512710705334)) (node (node (lf 2214846491) (lf 8043555127638289121320) (lf 2214846491) (lf 2214846491)) (node (lf 137451504222362) (lf 8265096210403906191418) (lf 137451504222362) (lf 137451504222362)) (node (lf 9224371956382669815962) (lf 1130525565817438282) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162407))) (node (node (node (lf 9740061028098951421958) (lf 8412417942723020161048) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 88859811120682653817520134) (lf 810742498040643628) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630345) (lf 9150666041026793046100) (lf 1630345) (lf 1630345)) (node (lf 56631493189671) (lf 8781650066171335786528) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 3422773267) (lf 9150503878454858579992) (lf 3422773267) (lf 3422773267)) (node (lf 26941055131661) (lf 819754095341912116) (lf 26941055131661) (lf 26941055131661)) (node (lf 16175079631) (lf 1130512367248523272) (lf 16175079631) (lf 16175079631)) (lf 62129789796400)) (node (node (lf 10805780617) (lf 7822239228152575868956) (lf 10805780617) (lf 10805780617)) (node (lf 3959857203) (lf 8043699250522946633782) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603545) (lf 1130500274633703462) (lf 48934106603545) (lf 48934106603545)) (lf 2105589)) (node (node (lf 1318945) (lf 8855247895680004816936) (lf 1318945) (lf 1318945)) (node (lf 4228259873) (lf 8855464078357723643962) (lf 4228259873) (lf 4228259873)) (node (lf 6510338127) (lf 7010483398720960593928) (lf 6510338127) (lf 6510338127)) (lf 3162439))) (node (node (node (lf 95118293082253) (lf 8855193843688383250456) (lf 95118293082253) (lf 95118293082253)) (node (lf 26940786663461) (lf 9150422824656682041388) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 1035945569153761366) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1108012517094375590) (lf 855775195645329446) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 117108257235091) (lf 8265123213309972791320) (lf 117108257235091) (lf 117108257235091)) (node (lf 1062946280693907596) (lf 8855355988668131672116) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5704933395) (lf 1130514566540247052) (lf 5704933395) (lf 5704933395)) (lf 2023669)) (node (node (lf 120407194837147) (lf 9150503880653881835548) (lf 120407194837147) (lf 120407194837147)) (node (lf 16577454263) (lf 8265105215404137693238) (lf 16577454263) (lf 16577454263)) (node (lf 14564384921) (lf 138000118644778) (lf 14564384921) (lf 14564384921)) (lf 17249018081)) (node (node (lf 1008894837821472912) (lf 837761896781660200) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15235342531) (lf 963882477557563468) (lf 15235342531) (lf 15235342531)) (node (lf 1008928926440472734) (lf 6124985642184786214924) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p44553 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf447e2809d05ee364402083731a8e3f346b7828705e23604105804f060e01bc7d782db0eb61d643aa87070e020ddc7cf815f04b634bc03487c1047a1e246eb874d0dde3dfc3d887cb058a2aa478e81af010e34542468f2501b6370c23a81771f3a3eea554c75715513f367d7870d0e0e0ca410882a9016a09d47e5c44d0cf10dce7e2809d05ee0dca7e4c8050f7d3f1e40387b09f8b02747de8fc3863e3f063ab8fbf83b20f527dec75b0eae0bfc18183250fd93ebe3ab8f8581523e123f6c21305b1027612b8d81013a3ebc7da8d9105be341406382571b023ebc7da8d91013a0b7c68282dd1ab6010404481a91a5e065c04e82571b023ebc7da8d9105be341416e8d5b0082022404687550fda128c6e1859f1f773c146e94fb9900a1f7a3f6cd9105be34143f684a31b853ede05387b1100e1e9a3f6cd9105be34140d78d1501b601bc24987551e0a12ac6e98db31f22071c3f64fb5839e3ece3ab8fb1863e0f527d7c1d91f5d1fb61f4817708f61ecc3ff87ec9f473e8c3d64faf9a8e0f847d6831f1b213eb63ab83d49f570ca41ea4fa589c602327bdc7570eaa0642409c1d51ea50b06071813a857f20143ca409d83b21d5c1ea809d06520c7c6b782871b21027604e82571b0201bc3ac87570eaa1c1c3808fa510262ab453c82c1057e07641e883d506ee02ac0598329063e35bc6c8825b0f861e2c3d483e11a8e3eac54d8131111a07fc1cf8f7b15613eae3aa88130a7a18046e98f910bba029c553833f09da2aba7d4c45f0aad3e9e251848c9f4b076404e87570eaa0f441ea837706fa02cc182831f064a35bc7cf8d911b02013c105825b1a5e01bc3e1878b0f523e946e98f910b3e029c6e180bd091a128c6824fa58eaa0f847828d469f47096c7d0c7910f893df631086a49b9b065400e8491155302cc1ea4a4f8f8a029c3c887ac86e70f846c842578eae0c9416a409d813a3e6c6a38fa11a5e06f46e68aa904fa293c12b815902760df46b78281051a356c67480451ef9095e13e870106e60dc4127c24f002e095a1b9c7570eaa1c041b94a4f84fa1d5c3aa8701002a006c071825106e7356c1b9822714ae05cc5274fa1837a3e7e3ab87551f3102760de8757013a0f527cdc1bd0eae1d540df8f9a813f082c12d409d837a028404f809d0eae1d540598329064a3e746b78d811ba6082c30083d106ee096c3e087890f960b0c7cd87590eaa1c1c38081730a9604c43a7888d073e2ac27cec7570eaa071c7cdcd2f1f3303a40ca4f97814e1f4c40287a49f2b065c0cc819b1a2a34147c9c03f01113e463aa84bd09723e3e6de8f2b1b853e3605480ab07b13e2e1948f89842209ca7c3c21104e93e1605583d49f071c7c3bb4dcd9b9a1d6c386870108c619127bfc70d0e0e3e0a6e6cdcd1efd3e0e136867a9f03006400f824c9eff1d6c3ac87550e1a1c1c38086450e96109420d8acb15622a2c24784751b853de63ae870f0e023de27bec0cd00d13de621485329ea71d5c3aa819495533d4c1e98aa915823de46e6cdcd0e8e375a7bcc70d0e0e3de433d826d13860e842c8889095533d4c1e0877b0eaa2aa43ac87070e02178c54f8f7b8af21d3a7a9c75515522acc2ed8f531ba50f4e3ab83d187a602bc1e84f7987822aec3938abd0d861dda7bbc7190846173c2994f758e3215cc3a7421984321c4a7b9c7150b121d2a7b8c067056d3dbe0b881a09edb1c7c3bc4f6b82123da638d83709ecf13c405a4f6583ba3d341ea47518e2a15f43a84f618e6e3cfa7acc7371eb93d4e1e085d71ea629bc7ac873d0ef21dec379871f15823d945488f670ab216047b088909ecf3d4c53783c10bae1de438f8ac10ef63d6439e8f63157e1afc55e4f638e2a3d8a7b2c7150ae62af435f8abf1ec71df43a54f618e2a147c07780f706e2296a7afc39514b53d7638a87509eb73c840104f598782175c54f8f578e521de27aac1e90ac618227a9c5d707823d427a7c7150a0615cc7a74f518e561de27a5c1091e953d3e08b85349e9b02cc2ff4f4b8e2a0dc27a4c10b03693d1e38c85030aea174408585349e8b1c6408883709e871c54399874c9e83034c1a84f3f8e2a1d2a1ddc75707753cf61e0877a9e77006c00e86309e73174c04081f7036d3cde19182d29e6b1c5c32287690a653cce10983be9e630eec1df82131e5f0c941694f2d819e0ab40344f2b89960fec2484f2981c6046a792cf251e4f3c9c342869118453c9e614868718413c9660e8c1b0d16305a3a9c77f0ea53c8e1a087bf100a1f4a1dfc757077d3c8610a87129e3f13342484f1d819a073478dc15f03f13c6626a80b49e2f039c28a4f158e661d42789c5db0c1508062cc8f051e0d07ee10080a903f53c462c787529e1f1c543a94f0d815e07f2785c0d306ad3c2607e86198466008230ac6190c2a1daa783cce10b3e33922fdc71b04821932244c3f5091117e62fd80b10bf13c160e886111e07131c2fe44898942130c2444f018a1a143c382836f1dff092c11b80209dfb174c3b54efb88ea168a77cc32705a9172e2e5876a9def11d42d44ef58e0a044c1b84ef381ce03b40da4ef189b613bc05a4eef865609ca776ceed189215746394eed8ac2159c61a4eeb8a0e14240104ee98b1622ba773c33b0dc53b961b083c307593b8e10b832304f53b862ec8edf8a02168a76ec38d073a27d276dc33b05c9) (q (ReplayFast.packedGroup 6 0x6e204ac3d31a8a1c1c38686831f3a024c186827d012a3ef412b820119ee35746bb80bd097e1e1466b80670eba1d6c3ac870f0e0e1c0423284690dde35fc3a58d7b0a661b6c62b891f0ad6332a3c2c0251aae016c12e879500221e143ef843c840307647cf80951f7a095c7eb83d30e0e1c343418f9d01260c3413e87551b8a331c10084c3091a138c7d382df15861afc5624fa79a8a33d467e8ccf1fe212fc6ab4cc784fa019c6634dc584fa1d5406180c1017a33c46678f051b8902561e987070e1a1a0c0ec8f9f012609f47ce80951fb23f5c80482010f23130c7d34201861a1d548018791018603046698cd119c208043508c9aa00712ec25f8db48f2335143ab87550f2235946928db51fe21a843e18be319361e2c0b98ff68f2340347f887c51aae1e4467087e5200540363ab87551a36359c35083eb17c6326c21e81730f271f9c05387930f5d355e3df87c50f0a1e443ca87e51aad40261e98fd91a8a3e74049830d04fa35746bb8cd7097e0304065900901663e9c6bc83eb087a1f7c3f287850f221e543e2805b000a0972804c1d91f3e34747eb875707b202d41bb84c704c235f43e181c7200f1e2c7fbc7a9014d3f663ab832505aa0bc41574dc9814e1e943d487850f161e543f18d579fb2016a04ac3d30e0e1c343418f9d012609f40338095198e355a6d7c0a7087a1ea46d4c8030fc535a617882d49aaf019c04983d31f3a1d6c3ac875708ca11a43778d570db6401c6bf4d578e0e1d64380874b0eba1c3c299875b0e1a19143ab891f197a315c665856b1af637246d4832505aa18e41788d56998f3514383870d0d060c343ae875b0eb21c3c380846508d21bbc299874b1b5e1b6c48f8cc718ae332c3e9856b0f0a35a43df8ff09b5f35146dd8daf1ada12fc1f38ff1087a3ea63e287f10fc9331e3ab8cc717ca0af41a04d45809e01446b24095818a0f4c383870d0d063e7404980c3012a3ea43ad87590eaa131c78286ef1f4e351469f86db0d42331a7d4c1d90eaa131c78280b5064a34d204ac095061a09f46e28ff71f524022805c20305b14026033803703b209f43ad870f0e1a1c1c380846508d219142ab8141027a0ddc00d80e304c20ac41b88d5d05e209527fbc757200e35f26e2c095061a3fdc6b58ff108d21efc6e28dcf0f0a1d1c36d87f30d393fde04a830d0eb21c3c38387011f523fc46b284691ada1d346b485570e8e14fc6414ff1841609727d4c09b012a1efc3e287850f221fcc3f28fa908d236dc6dd87470db61a727d4c43d08820f9c29f846508d236a2049c27d07a63e746af8fa91fe2024c05b90091ae23fdc15b500387d610f27fbc037041607647cf8d1f062e400c3e087c50f121e447fb87e51b1a131c7fd804f0eaa3e9c6c486011ffa14f46c3866307d6110a801c317009e402a7fbcffb0f961fa47fb8fa71b121a842cf82c508fa0b6c249808c9f4f1d547d34ff183b23ea41e98d5f1f3a400c8048d7104160c5c027827d1fe2402e12e86551b1d3ff63aa8ff29fe33e7c68f8ffb062e013c3aa87c30f161ea40538ffd038e3fc2804c757200f0c9416a82f105614016331843ca0071d5c036806f1a3e35c47a983252003006c16c4fff864a0b627e6cfcd1a6d3ea63ab8fa907a13ff60df8f9f1a3d3fce2a986009f530f4c6af8fbd04ae35c41058cf91f3a3fec18b804f04fa0ddc12d87c30f161ea47d4806b037a073c05380bb1a6d3ea66af8fbd04ae35c4105831704fa013c1bb825b0f861e2c3d48cf900d63fec7f980a701763ea469b4ffb8eaa12ec25f8ff99b123cac6c34fa999f201ac3aa8f051b1a130405380b919b2057c06a87551e0a3e7c3ae870f0e0e3c740ff81b90c2e038c7d4813c9fef130426184c51b12361c7fac6a107d6167c23f4ff38eaa3e7c68f81c7037e3fc66c68fef9e0a34da7f6cf2b1b713fae6928f2b1a4d3fa601c80689fcf130c05a4fe586fa0f427f1c3e11a793f863ad87590ddd3f7e40187a89fbb0f8468b4fdb853e33427ecc00708793f5e036806f1a393f563618a5c9fa706bc7c94fd1832e0664044803f1a151ece3ff87b29f9f0df41ec43d386fa0f4a7cec75707a20df404e4f9b8eae0dce0ea83d4813b0dcc6ad8d6f05020dcc04e875b0eae3e740de8f9b1a8e3ed417e8fc5864a0f527cecf9d1f8636427cec3731ab635bc1028faf013a1d6c3ab87550e1e1c1c19882fd064a0b6400d88131a5e01b47ce8f7f018603046a38ce9039e3c1423480b5098a057c2ab813c9f3b0c947d784b51f2202d40ee8dd29eff0c240278757014e1ea43c583d10f860ddc12d4f1b86ee0f421b9cf1b039e0dca78dc7571f560dcc7e2809d05ee364478d8ce901820bc46c08d6f04163f3c7bf83071f5e1d5c7e883d11ade013c1bb825b1f3a0afe15f87be9fa3065c0fc4f1b9efe065c7d78f1b06e70dcc6a34fcf9f8a027417b8d911f760a1c6b74fbb8eae3eaa7bfcfc5013a0bdc6c88f7f19d20a7c7e283d306ee3dfc674804d013a0bdc6c882f11b020c1c7dd87850f7e027c1be8d6e9f773eec7e2809d05ee36447bf8ce901820dcc6a387951f393eee1e983771f8a027417b8d911efe33a402683731a8e0bc46c083071f5e1d5c1ea83291ade0a2404f87bf0f0a3eea7e6c1a91ef53eee14f80c1009a1e540fc81af1a2a009c0a580569f3b01340a2815900ae009c68a4f7f8eae) (ReplayFast.packedGroup 6 0x3bfa83fc75705da0b5a83ec0450422093283dc0a906a141e628085d90b4941de03782c29f971b2c38687071f9541d67a980e5037541ce18e8350a0e31d6c3ab8fdd86060c047edc31b05b120ae3ab906686e33e7c1b847fd8ab2186a1b8c82b0ffa347c7ed8fdd06e2341c415827d206d3f763fe8d1f06e2341c4158fdd02ca3f6a7eec7fd1fba347a3fec3711a0e20ac13e87fd0072033c837c15b00d11ff63fe8cd0a0db200c835c7e3087941a638383828ffb34b4152882a86e320ac1c8837085ef032417b87fca0b73ed468f437181de1c041b8905b105641a41ce8b46a0d31d5459387010e0e1d643a785810b262c6c2fc85e31a55416e077870120d20dc482d5069872220aa833c21706460b62431c86301e603dc4c4486391d603e4431505b90561c043838759115a0e8482d478f8fa2004c3f8878ea0a71c1c38781610aad41160548fe8a0870fac21d4fbf8dda1b4a7cdc6bb0d053e2618e8f88905b1aec33d47ad8f5a029a415c82b1f7e277438083711f361d5c4ff83c520a23ed40e783d107aa40cc0ac837d06ee02ac18283251a3e346c0fc8d1d105a06bc16f8ceea0273ed47de4fbf90563efc1c9887c9f7f3e7c7cd882b0eba1c0438387590e1e05840ac874f1a5214d45248a11070e15744f98131143d3e6e3ab882b13fe0f147cd8f9f1a2d3e6e4158fbf1f3621f27e0c5010bc616927dfd051105605140a481511f3e341c66880391f5e01a27cdc75514561d743ac8f9b14923db42eb85db0bc628d450f857b0c353e6e38087070eb21d3c2c08593143e418451a4bdd86be0eba415cf9f10552d5e69c83e11b052bae16c8d72905b013c68e8fd70416404c04f482b9056347c41683db1a4129f60278757013e096c8058d1c905b20ac7cd90451a3d20ae4158fbf1f3e34841e2875714fa0d0c7e08b5690571d5c834904306e641a482182db04ae419c3ab9053105a20ac68e8aeb1a360c3c10581d905920f643e6837710061f0c04f4aeb8e021c343ad8757054e34641b7864717ba2baa834d06720a62d5e7cf8d210e021c1c3ac8757078e2d5c1c182a706de1d34575839517d5419e7cf906697bb08a45ee50679f7e415682a8d20a0cb0b243e688030f86418e1e3809ea0c31ca482fc5dd0ef141766cb84bb1b45416e3a68b46a0a70f14829505981ca065282bc02b00b541561ed8d1e9f5b410c7d650539f7e41466908f9f83a63e7a7dfc75720863efa7cdcf9b20870cb418f80929fc30cb41ea4fd386c20f2c1d74d6d818e3f4a4e4c4ab0119271e198904520863e746b689c70d7e3f844e4504f9a3a1a846934d6d87a60a1c1508d6ca09b03340af80689e0f3c1c668504b850e35aa824c1730bce34aa823c7551e094116198809320870cb47e050418e1a1c1c81fc67f0dad40f626480b4a077001402d503989aa17f281bc0390f9140d60628cc6a0670394409503181523e4a684cd09206233b40cc8ceea063067c0cd8d069a13342468b819d19e11f2606880688f1320143e442e385c61e2467b502f818a01a2816c7551af23cac6bb4f7f84163dfa815c3250eae0b641018f7ea0531d54246878b0926009403d50278416198c1315025809e027c13086631aed408e40187c285c70b8c16f8d4a8f33200c3cc4027809e0a2401350218eaa12ec25f8d671e56359280fc0d5203b185c0ff4f9781620f623c5c7551e5612342518cfc8f130b746794027804e015a049c75703b23f1404940959ace198c6da4093812a0f4c3c580930f12359a3d1c8070f4534467cb83408f130f4c7ce87551e56405a049cf9d07a602543c58789012609f46888f9d1b77198c32a8dbaa0370ddc04f4f1b8eaa346c69386631e5634923c5c1d91f3e02541e98f9d0f16346c32a8d2c8f173e743c486a103b202541e98f1b0f1635ac80490179aca194c6b64f1b9f3a02541e086610ef202547ce87890d421e2e3ad87590eaa167c36086ef19411e260ec8f9f1fae02547ce8093061a09f41e987570eaa357468e804f0cc635dc7959009202e35e46be84bb038e167c05387a70f521e243c587e90f86406c78d825aa0371d543318d771e5635e425d80110d8611fa80ac0cb0ffb0104044409583b23e7c7ce8093061a09f41e98755012a3cac80487fd202a35746be8d1d1af2130480cc071202e013c0ec90091afa1d5c0e380a70f521e2c1e887c306ee098280bc0c108be335a80ac757064a0b5416c900f845a0ac23fec1d9012a40247cf8f9d01260c3413e83d30ffa344435090151a36403c6b5501580de013c1058ff120270b143e09011900e1f2a807cf9d07a609f404980951a221a843aa870d0e0e167c7efc67b1935344603781d920121d547958f9f1a4e359c6df81c7041613047bf80c108be33823fec33b0ff921467ef87c28ffb40247cf830d04fa344425d86a10d921ff43c587c310a235ac806c04f1fe1214613e875b0eb21bbc3aa885119423fc42cf8d1a9a230b7c16e82db00de40243aa8f2b061a33fc6b38d551b7e013c7f8804109821f043e187890f161ec43d487fd0d920af4688500989a23ff2688c7551e563e7c693830d019613140448ffd032e36fc26081c7014e05d406180db1a7e3f4c6884fd99ace33847f880c11e453e9e0df819b1b8b029c03d8d7b8f4a20143d04d4580860232663c03701112b0e3ab86bf17c508063ae80370072))) (q (ReplayFast.packedGroup 6 0x1e541f2801f009a00ac02d843d04fa4272208cf9f0fa620ac7eb90b7037a013418880a70f52200c3f187a5100a1e54057841103a236ac872802b0c9e016c13e827488233e7c3e9882b1fae42dc0de804d0622029c3d288050fb61e543d0875d036e433c69d8cf10056104403d80590a2e34240a2811ca19f0c4485b8f9f0fa620ac7eb804d03b634ac6d58d0100563e9a85bd09f097e12f40ed8dd2a13f433c845d0df211607646c1508b8fa6437c05880af0eaa422c7fd8d910da642ac6c384b7213e3622845c7d31056437c6b883111f3e347c1d48fd7037a02c4057804d0eaa1d5c05387a7100e1f2c8458d871e5636248558d910d422f5c107c2c90ede1684107820d0df911e618883a9001e00440bd84790591422e7cf87d310563f5c86f8d71062206f402680a70f52200c3f180b10eaa363c85b843d07ca0fac84550b7816202bc3278653216d43a61ee8d36a1cf0a8c6e4c04d1b91437e3e983e107a60f6c86f50e5816201343aa8dbf1e5612446dc83e50879438e7958dbea1bf073469c5003a00636f425b8dc2a1b7076c6ce50a78f4a029a84bc7911b2d41b6026805e95d742c41858d728fa707640e68aeb1a66358485380b1015e3efc3e94aeb8fa607340ed8aeb20da350c86783df1b1941b683680b1015e1f4c36b864f039a3e7c0de804d0eaa1d5c86d90971a2e02fc7f590c705b2007c101849107e201c469350c79fae347410583f09fd71d5425c84bd1fd5425e86d906d016202bc3e986d70c9e1b4c0e681bd009a1d5403690df218e43841f884b9097a425a870c0c10dda34da863c0af0eae080c10590c6a1bf01b486d8aeb20da02c405787d30dae193c36981bd009a1d5438687070eae02fc33f84391e56437c101800d04160b6481684b90b3e029c3d387a9100e200c3d887c302f60f2c13050df87e212e437690dd87be362286dc7d305120a446c790cf816202bc7df4aeba0da02c405787d30dae193c0e681d903b606f402690511a722bac6ce806d017e432c84983f0a1971d5425c84bd1b2e42ee7958d94a0db02c405787d30da60764836831506121bb46c1506d816202bc3e986d303b2358418586ed1abd1f4e0ec87d31f233e4418b83191ac13e466b783151b451f4e86581cd03b2076c7cf81bd015e01343ab87d31ade34bc6a38da31ba63e4403680a70f4a20143ca906d1b020b641098d5b02a242fa836cf9f1a5e01b40de804d1f22029c3d388070f961ec405880a90eaa0ea410582c305b63e540ba81790006167c6e1848d09263e9c814c7911a091f4e86581d903b63e7c3aa87d31ad6367469590291afa0ea483684bb097e3fb67f68dbea0db40a46be820b1f3e34ac03681bd016201343aa80a70f4e1ea440388030f961f8c16486a11b7e3cac2488db907ca4012814cf9f1a5601b40de80b1015e01343aa875705b2007c10984911ab236fc1418029097643523e9d0cb039a07640de804d098241b481490bb00da029c3d488030fc6433c3e98d33214e35823e9c0af21b61f4c14482830fd9436e0ec81cd015e1d5c101820515d60b643f690d987be34d23e9c4c1037a013403680a70f52200c3e187a5100a1f4c0ec81cd07e2096c1bb90db21b234fc2cf9098a1b702bc3ab8d731b060b5416d86c1068143661ef909921af167c6c450bb83b207347cf90baa05307640e6906d1f3e40a485dcd211a2e0f7c68f506d8982432c7cf81bd016201343aa90bb06e2346c86b8fd71a3a413c05386a11e5612443d48f1b20da349286bcf9f037a02bc026908920fe33bc68c806b004a0a0c86ac0a721a71e94402879500b542ee0e681d921761dcc69c50bb8982432c0de804d00da029c81487a5100a1e840ec877300da02bc3ab8d7305aa422416d90bb19f515062a086fca1a31dcc6b950cf816202bc02687550eae11b4248801f07ca0b646ae9005205940a626090cb037a013403680a70f52200c3f187a7100e1fa43d288050f4207340ec80b10eaa433c795848d0922124c1f283f50f22434486a90d319fa066c81450d580da358c67a802b033601ea869c04d200943460268d33200a34f2867c06d09821d543ab87731b2e167c1f7c6a117ae11fc1d5876d07dd0dee1bd86fc949f1d543ab8a4f1a7143363508bd6a19707340ec81db1f3e02bc3aa8757017e030405c8d171a72350c6a38d3719e242243c88d35149f34fc1d486a10b3e2f5a1f8ca4f04b90fbe1f783f10df941b61f2906ca1931d5425d84bf212d431e16c8d34a18b0f144f150c385b60b0a860cd2b03a2345a5a6c3c7169942661e39098a17f0134141802900ad2bae05787570406082c57550bb804a42ea85ec64f0dad42ee0cd8078a173360483f8d5aa16f1b5c6c850b58f2235e2859cfbf1ae142c618883071b0542be1ee8d42a15b02c405784b7097636e46e990ab8cea1b5a854c6a11b7d429e1ef8d5ea14b01340158058a1470c646c050a18eb21d6c37786751b0e34f41ef8d94a13f138c246509d8c9e09d284dc4c11f2121464288260a1331d543ab83c5169d425e69f8f2b1a79425669a907f1a61424e1488d9ea1230b6c1a847d18fe21f423f6c7571a9a1fb46b8507f842641fa847c7e3087542360ed854b0279422e2488d888fcf1f643f350898eae0bbc16a47b58fe21ed26bdcd7b014d421e109824ca10b1e9c05350839ae20ea46c150818836) (q (ReplayFast.packedGroup 6 0x419286bc04d014e1e9440284570f2a415c6d550d5896e0fc432d8dce9ab313242ce8dbf1f4e01b40ba86d30dda363485a8dcf1afa35640df8d4301aa02d26acc3070546030436b864f009a19446dc90ab1ad6082c7f883f10f8611dc40187cd0591194606084b721cd0b1e026875710560b646b58213062a0b1c6ac459d80da071c86b830506420cac196859d216e360c6b090f91b3d167686b832706560c8418280b30b3a167c0e3806d0eaa1944795848d0f2212441f286591b82138c02686cf0c9e41ac6b28d87051243d2835c04d097a401c6d24dc1818202e467c4da5809a41aa32cc59f038e01b40268a4f1ae240b46ae80b9004a12f414490d48ca30c9c1958321060a01346bc8d891ace030410582891b8243e46da84571b4a00ac02d8795100a1efc7f8825b0cb219441bd50f9818212f432d90e6a1eb082c367864f0bca0fc286bc59f02ea1d5c87a84c90da63fd486b50f79f6a362287ac59f02ea13243698ff521e705d426486d30dda02d46c480d521e30f7c69f4ff58eaa3fd285ac75b0eae0b5416c80b5042642d2870c43b00b2433e29e814502793e9e7d390e1065a433c6ce50e182ea1d5c86783d51b393e9e0b8817300da01347d390e1060a0c8419683271a2635cc8658d830172009416f8d7b00f1438626481750eaa1b4c8708ff59fea1232870cfa70b3e05d43ab90d787aa365a867c1750eb61d5c1d48d7d064e0b5416c82130992433a869c4c90e1a1c1c3ab832d07b21b5c1be867e9f47082c1468fa3014d3fd627580b49f4f167c0ba875b0eae0ea47d38ff5064e0b5416c8213216636d426290cf8da602d437690b581960c0a859c757064e0b6400f8755099e12427d3c3a90b3e05c40b9806d02ea01343aa8439097a3e9c06a84c9213e35e4527848d0172009405a849300f60c146bd4fa7897a10e42cf806d009a1d54264909f1af234d4527848d017e00942498fa7060a0c2c859509f89921c34383882b064e40fa84bcd55058f029c141802921a505d605780b11f3e05d406080b9058e347c67787911f7e43c2845c6d321561bb46c342c7839a0b1a7cac7911a0134ee8618dc29a27367467d859f212d293e6be8cf70b3e42d23e9c6ed19f236343c890d688231bb46b842c783b205d405f80b919e21e443e9882b1a6a0b1c6a38a4f03b6350a163c175017e02c405790e10da505d63e98f9f016202bc3aa841102ea349479590ab21e105d60e681db08221f4c05880af02ea076469d4175a13e1f4c84584111a2605d47cf882b1fae06f402680a703b21e9c40387e90f961ec47eb81bd0eaa0b1c0bc8177001e428c1d48d951b463cac8758d96858f06f40548755032e428c7ca82c71b2a34e479581990336365c6868cfb0d4200fc23e849301150b1e3aa875707520b1c5eb8f2b21531dcc8544f959a8e368c7ca83a905b605ec00682c2a147428c6b9509d8ee636023d7c7af014d05d6208908b1f3e1f4c4158fd7037a02c4057804d0eaa05d40e781d1216e34ec7fa8d13014e1e9c40387cb213e40c4795909d215a430e3b98dbea15b0ea4107c6a1041d42766e9859f1f1d40c66de87731b7105d60ed81749a7734ec18883131b2a42ac6d14d3b905635cc6bb90ab213934c681684bb1b01343e84e8d3a858f065c69e81990336343c67e82f7206234c46a941758fa6422c2088d1310563fd47cf8fd7037a01340ec90b707520c4405382c70f4e201c3d887cb02ea000c00682c305b63e7c3e9882b1fae06f402680a70f4a20143ca908b015202bc87983509a2702c405787551f7e426c6dc90ad21c50b1e0cb87d3105610447fa81d9216e0c441d48f9f1fae06f40268755014e1e9c40387cb213e430c6dc8dd31a863cac0cc819b1b7e344c68086a120620b6c16350c3a16e1d542cf8f8f07ba34f47958a4e9f1f1d547c750b78eaa36546ce8f2b0b3e365a7fad02d0b3e35f2208cf9f0fa620ac7eb81bd009a427c85b84111a5e34748618313014d34ee6b983131b45104620890b7213e3e7c3e9882b1fae06f402681d921b635cc6d18313014e1e9c40387e91a763fd46cb4d3b9f3e1f4c4158fd7216e06f40268411213e368c6b98313014e02c40578755092234ec1fa8d92a147428c6c050c3a16e427c3e98f9f016202bc3aa90f1092234ec1fa8d229fa3124c2464d31840e430a208c7d31056427c20890cf1b01104684f841121e23e7c3e9882b1fae42dc0de804d213a029c3d388070f960ea47e882c305b634c27e8d09f1f3e1f4c4158fd7216e06f4026909d014e1e944028795087202bc10180051fa243ce13e805a9fa31c34383867904e934c60e6909f082243c41d48f9f0fa620ac7eb90b7037a013484f909d014e1e9c40387b10f4a20143ca908b015202bc1a8827d054e016c0018025005205d46988fd119e5424602680a70f52200c3f187a7100e1f2c3d288050f2a00ac1f3843d00b6193c13e82750406424416150f18fa620ac7cf90ef86e2413c69750ed99fe34142cf90eb8d4211fa872c59f21bf1dcc6e150cf8fa620ac3b981db1af9428e3b98d7ca13b0c448514411a16e427c7cf87d310563f5c0de80b1015e01343aa846d091a12442508791092610446c08d75063234ec053441187ca006400e801f216e427c7cf87d310563f5c0de80af009a0c4405384111a761dcc6d94d3b8f52200c3f187a5100a) (ReplayFast.packedGroup 6 0x42ac3698d771fa219843f188030f52029c18584108b3b05d42ce8f951a2640247e8c659213e35da32cc439096e19627cac30b062a357a689c1750b3a13540e2806d009a029c3d488030fc61f0c33090091aee344c19390bc9b9f0c9c85a4d13809a1d5c6b28d771b0e0c9c16c828904060972330c75502ea1354300853d009a410c21c8659a13e35e22cec4d506f70c847df42c78eaa1c3438387570b3a19646e9837b1e5636e41638f951f46367433081bf02e6350c7da8d8d07a6024c8258d6b0d06198c4fe46619ba6344c18984bf00da013410586610cc6373c1f84fa39f2a01b40e28fa29f2b02e47ca4fa39ba60c4c3aa8f2b1b7212fc02680a70f4a20143d08fa31b1a1e442618da51a013e8e3aa8f2b1ba636e425f8313009a029c3d288050f2a1ea440187e30f8640a46e983131b7212fc0ba804d1ad6082c3318263087a11041bb80070a7a016432ec14502810b1e2ce86591ba61d541bd8f2b1b7212fc0368d7d105635ac18b86631f4619746ce81c5058d3e8e32c8d7d06f6030486b831b1b190b1e4158d6b0eaa3cac6dc82c71b92373e1448d8c858f0c6c163437b8b3a19646e981750e1a1c1c3ab8dbf06f602dc05f80c10172350c6c68d011f6a36744ff8d7d0d420ea47d1831d016a13146dc86791b9e194c5f14fa39ba635ac7d186551b9d3e8e38687070eae19ec5f14f7f9ad6374c38687070eae36e43418d638cc62f8a4ffc31b21110dee2ce86591ba636fc25d837b1b3a19746be86a113fe344e1e98d6a93ff167432c8dd30cba35f4189806d02d61d5c3308d8d01260a247bf904913fd19860368175009a1d5c18f8fb507b2350c1bb81bf1f4519760ba87571f890dee2ce86591ba612ec036804d038a0c6405387a7100e1f2c1bd882b215a35f21bdc59d0cb2374c25d806d038a013418c80a70f4e201c3e58d6b06f635f435083a904160b221bdc6591ad616746e984bb00da07140268319014e16846898d8d05120dec36d8dce86f70c6405387a910061f0c3ab8d1105b60b5c10183f104b6198432e837a9a271e9c40387870f4a20143d0865900da01343ab831b21120b5416c8d0105b6080c0128473a12e01e42398cff82de004a32cc59d19fe358c7fa865901720f4c68946598cb2167467f8d631fea35d4189909b038e01b40268755014e1e9440287a120d60f4c6c18fd11a25369616f8da4a0d733fc6b1902982ea401e18e8fa69feb401c18e8ff4a00f401c7fac7731fe9401627280b49feb0f6c6c84fd185be130c6d2cfd1212d358e67f859d1b4a3fd46b180b91a260c7c87b4d638b3a33fc32c8da51fea35d43aa80b309220fd41f283051e56426c0e3806d009a029c3d287a9100a200c3ca87e3200a0c7c86a906b0cc6357c6b1802b053e016a802c59d1aea013485b90051ac13fd63aa80b309220f941828f2b2136071c036804d1fea029c05c877320513fd63b987a910061f8c84d804d1b7a178c21d4da599fe05d46d28fa721ed369632c859d213a35d4189875519fe3cac84d81c700da013405387a9100643d486a81750eaa176c2618ff5091a12441f280b51b4a13a436186c1196943566ca8d6521aa361a87ad00719fd42762ce8cff0cb2071c03683a90ee642727fac4c31fe9427684e80b9205142766b7820b06221d5484d804d014e1e943d38805100e1e543e582c3200e364487282df07ea3414252848ea00f05d47d3c4c3149f035c05a465982ea1d5c527865910563eac6b946598b3a293c6ba909b038e01b432c8fa7060a0c9418d90b71ac2360c33180c1051237227d3c65919fe1d543ab82d9003e368e26184909aeb3e746d14659949e1d5467f8f2b0b3a426c0e3806d009a36046ae8d73062e196486b90071ae919662ce8d811aba0c5c5278d73063e19626bac7c3062e05d43ab83d906ee0a348124a4f99fe167484d81c700da01343aa875b1f4e02cc182848d0922124c00f801907ca0fd484e882b063a35d46b8802b0182293c05380730f4a0bfc40287a10f2a1f6c03e805b08260b8c13e863304a1427667f8fa701660c1484e831b21ea43de3c88dc0a1eb16743aa8cff09220fd484d81c700da013405387a5100a1e543b990e5809a35bc6c88db30512415a84ec59d21393e9e67f859d21ae3e9c415909ca1af05d405b8fe69f4f16741e08f9119fe426c0e3806d009a029c3d288050f421dcc7d35097804a01f27d3c06d0eaa1d5c6c082d505b20b6c00f8213091e356c24984a3005201f46824cff8b3e167484d81c700da33fc7d38d79212e365c194831f1ab2435a84bc59d21c93e9e67f859d0b3e425a6acc0bf018243dc69f4cff8b3a167c6e18cff1af20c4c84d81c700da01346ac80a7017e030469f8d891f6a3e9a6acc59d0b3e370c67f8d79062605d43ab87a910061f0c86f8d9707b20ddc6ac83d31acd36ae1ed8d8899ff16742cf8dc32136071c0368dab018202e46c4908919fd435e6b38d8921ab0a247bf50979b860c947d3c7731b2d36ae026875710560b646b38213062e425a6acc04d051a027a2cec06d02ea01343aa8fa70b3a356426790b3092235f41fa8dab00561e4468080b920ca0c14190832b1b1a35ac16f820b05120b0c02d87990f9941962678ff50da535662ce8fa700da01346df8d59060a0c84195832d064e36346b58d9d1afa03041058289038a43546dc90d708ee)))) (q (q (ReplayFast.packedGroup 6 0xea487bcbd702f61a8c3b880e101be1bf287ac7e1100e1fa286ec31b0169434e18d90d2a1af013405387a5100a1e5402d800507e1434e3ab82d5217b0d3405a50b79ad61dcc6b7508f8086022a821cd6f0cb6375a04ac439087611041f283eb217202546e142c799f627fc6b9420f8e0e0e0c0a0402582ea0b1c1078025016e02fc0608fbf1fde0c7c820c4c701693f3e06b9096804b00943aa82c702ea3f3c78290091fc73f8c6c34fcf9f9e05d485b831f149d401e02c8d749f9f00941638175041e27f68048d9480b305d43ab8fe0804b0b1c3aa8175216e180429e85fd041e01b4026802513fa3f3c6ba83d3097e360c8038fbf061a06fc0a980a70f4a1ea440288030f2a1f8c02c800708753f3e21c82c702ea083c036832b0dae410c327904720ca42ac8698d832162367c3288d9693fb009421c90b7041e0b1c036804d0eaa1c3438387571f9e35d434184bf0cba42243f188030f52029c0df81731fde3efc0498f051a66198c14489fc9f7f1d547df4fcfa16e10e481f8fcf096e0b1c3aa81750bfa083c820832d0cc2365a820c439208140fe3868707060a40fa803c60f1b313f3e0128439058e1d540ba90b70c0214f4036804d1f9e029c3d287a9100a200c3ca87e308760f9400383eb2172016c6c482891acd3f3e10782c70eaa06fc820832d1f7f3c1469c402588721d541638175216e1804107806d009a1d5c0129007063a411c7df8d752006410c18990ab014e423c7e78d96a1571d5c0df8fcf1a71423e1f5853d009a1ea4401908ea08720ac3ab8fcf1ae53efe18e8fbe804b10e485b820f058e01b40ba804d08de35d425f90ab0cba1f8c40187a9014e06fc01290471a7e34e40b6c31f1f4d00961078439216e11bc6ba84bf00da05d4855804d058e19743f188030f52029c0b68173037e1f7c40287a102d61d743aa875708da410c6898073004a01ec23a89751e0a06da32ec4bf08721d540ba86010a7a013432e83e507d642e404a8440a1731d5424850ab860a293a32ec4bf0cb9428636c86c115852f9652186c3148d2b0e3ab8ac317c9422618683171abd083e16381750eaa083c05f90891e0a402469e5089858e083c05f80b9211203047f78d13075202dc0ba90b7212e1e448215097863a02d2844c7551e0a33c2821c4390eaa1c34383875708de1a0c7828d3f1a8e34cc3508d629fdf1d547f74d138eaa3c1469a89ff19e12ee66c089ff1a0911be3868707212d083e237820e88ef0cac832446f8eaa410c163420f858e05d410783ed08de4272239c32b215511be1638473041e0fb43aa8175096a17f41d48757097611bc23b8bb91a26435419590a09a2705d425a90892052344a850c4e70da540a6386870706421b5c824867e87db1d5421c84b720063c148798d3f06424372107c47306220714163806d02ea013405387a7100e1f2c1f69029041e4272814c3ed07820b1c81490d521720cac36986d7217a411c85050d582ea344a85ec31d0662422a85cc755058e05d481485fd08e60c4403681c51aca082c68990b9217a13b436750bd809a193c1f882890522363a85cc321205205d47df90491b7940a626884d51b790fb6239831100da071402680a70f52200c3f187a7100e1f2c16385d702ea1d54814820f216e180429e843b07da168a85bc4c7058d083e1d4831100da083a3b7c76f0df942b60208090a05342b48148dc3065643ca856d0ad08e60c4403681c5009a029c3d488030f8640a46b38d8920c70a2483150ada15a0c7481490f31b8542b621c82c70e1a1c1c8148dc309aa425e190903ea05311cc188806d038a013405387a910061f8c3d388070f961ec41638479205111ce163847320d71d54821c4cd02ea35a62fe866189c21232239c2c702ea10446b4866106320714163806d02ea013405387a910061f8c239882b1af2410c1f59029898e19760ba804d0eaa41aa239c66106320714163902908e6197484b509da01236d284bd089058d35960ba90091ac942260ba900919ff361c3aa83df1e0a34f232ec31900da071402680a70f52200c3e187e30f4a20143ca8175087233fc6b380951b120a2412e8261002200141bb844300ae14f432e4cff80da013405387a910061f8c0ba875507d633fc6af8ff5016641ae300853d08753fd63d288050f2a01343ab82d904263524014829500b533fe1f5804d014e1ea440187e302ea1d547fa447380da013405382c702ea1d5c18d907f13fe0b5416c82db040633fc82484731b6941262688a4e88e71e9c40387870f4a20143d0806d009a354c67e802908e533fe036804d014e1e9c40387870f4a20143d090490052412c6b38cf507d633fa825c04d0cc60a0c1f850498f4e201c3c387a5100a1e84036804d1aaa33cc1f5802519ff33fc03c5029863201b40e2804d014e1ea440187e302ea35e46ae9029208740246bb502982ea01343aa83eb1feb198c221853d098e1802330c2c7082205d46e186611ad3402480146619b0220ac6b783c11f2207140368175009a029c3d287a9100a200c3ca87e30b3a364414486611a2740246de466187d605d402687550eae10ec02d853d004a00a43008d051ab602cc6b4459d8f52200c3e187a5100a1e546c0882b1ade0f047c88175009a1d5c85c831b0506081485f82d904b6051400d8377027510460e2806d009a13542ce882b0656) (q (ReplayFast.packedGroup 6 0x1e9c40387cb0f621e944028795000610e404a865d075235846ba82890cc63fc232ec7070e1a1a0c06f802500da1d543ab8bd702f605e45ea800d01b6065c36182c31a2a439416d82df008e34141f7c0cb01110256383809f0e1a10e43418f910786000c012806d009a1d543ab80951ac235cc6ba82890cc6326c1f882030d7e0b5c16d8d10812b027c1e1806d009a3e4405387a910061f8c00180951ade35741f7865d21110fbe0598ff4812b009404f87070e1a10e434183c300da01347c880a70f52200c3e180030eae0a243b88cf5012a1b6468882db21320b5c1bb820304b50256383870d08721a0c0128755012a198c6d983ee812b01b402680a70f52200c3f18003012a374c87c8dd699eb10e43aa87571b02409433183cb17a91dc604f83c300da01347c880a70f4e201c3f480030eae02cc2638cf50ee20b6267acd8121a23e8a04fc3c30006037c036804d013e352485880a70f4a20143ca8cf51b2736546b0828908ae415c6c94cf580da013405387a7100e1f2c3d88003004a0ea40bd8179001a065c16182db05be0b7467a8fbf809a029c3d488030f86418a6a4c4c901be05d46a48dcf1ae535261e184c90006037c1859028878707140df8fbf1f65027e1e180df2162000c012806d009a029c3d388070f621f2c04f8d61075205ec0bc800d032e0b0c16d82df05ba33d667a90151a91027e3d488030f860134144809f1fe20ddc32d90991b3d40c61c19098878710e400184c9213e40fc6b981c507851dc610190308007037c01281750eaa000c3b88d9107a6024c6af87ed1b0e3fe4841c4c51ffa35c4350828d14553ff619290b48fdb0f4c6af80931b221d5438687070eb61d5c21c86630d06326c5ea8a2905061fb415d86a1057a3624555879105fd1fb66b883250fd91dc602c800381be3ff40018d87098a360c3b88d908007037c6c181c500da01347fe8d910632029c3d488030fc6420c4158002a107364442884c70cb93ff606f8d83038a13247fe882b0656000c8454ffd81be13246c181c5004a01b40ba804d0eaa1d5c7ca80a70f4e201c3d890951b0e3fe46e78ffd1ae2420c87b8d8ca12b037c6c181c50872427c001c0031ae13fe63aa8ff8a123016c0029030a1131dcc6b5503180da013405387a910061f0c012828904b60ddc84c47718ee23ff60ba8ffca0530f0c0ba8dce9b671afc64d48519b0636443b8c7731b19000e036804d01be42c405387a910061f8c3d388070f621e944028795057600940ba908302f60364007800321c10f0e036804d014e1ea440187c30f4e201c3d887a5100a1e540128d5d1ae60a2402d8003000a05ec1e1825a87df1d5465086c3193902767c890890139037e0ba83ef063a037c25a8a4e81bf0fbc18e817501be07148558fb5208e3eca06fc3ef063a05d43ab83d501be0fbc18e882b004a05d452786a3898e1324244859d0ee636e22cec4c51b29122626484c51b7903862628d7681bf0fbc18e80df0eae214206fc3ef063a037c0ba8a4e81bf0fbc415806d009a037c2648d0f014e03842638d9c81c31e9c40387e909920fbc41584c71f45037e1f7831d105600940368175009a132468780a70f4e201c3f480df1ae635d47d3900b1b2d037e036804d014e1e9c40387b1015a0fbc18e80250eaa1d5c2ce83a917ae42440bd87730ee236cc07080df0912437c35186fc9b731d543ab8db91afa374c79583a9219a36fa7d1c02500da374c6be8fa31b7e402e1f590ea97a31d548054bc98eaa1d5c5e885dd1791402e63386c3088116763b9859c9f6707140e38d9c9b6f05d418f875707b20ddc7da804d051a096c04f8205212927f63ab831f10a305d41ea43ef82ea3ecc1f747b790a2029a23cc30f013d0fbe01281750eaa11e406b83ef096a0dec82e8d5321750fbe23c80d7004a05d41f78d9d098e0dec6a989fc87df11e406b802500da05d402687550eae071c3db837b1f2235d405387a7100e1fa46a98d951e56365c05a831b07de35ca6a9cd751ac21d5438687070eae10e4331868319362f5405a86bf063632746b98345057a2aaa3dbc4791ac201b402684c3098a13246cb8d951f2235d41f586631b5d11e60ba8479096a1edc81490090cc31d5425a81750bfa198480147b78eaa1edc84d8dd3097e12ec87190308f6f12d41bd4479838a01b40ba804d08f2131c8148f91014e1ea440187e3012a19746b28479098e0714036804d02ea40a47c880a70f52200c3f180950cba1e9440287b70f2a1d542fe86031e0a183c8048d3d1b6e054c0f590bf032e066c6a982f719f902563aa81750c0214f4026809521a911e6805837b216e0714036804d20160dec7c880a7004a1d543ab90d308723cac23c90fd075242a45eb50fd82ea1dcc6be90fb81ae437223cc1c500da013405387a7100e1fa43e587b1004a16747c780d70752082c23c847b02f20b0c2498077032e0b6c0478d04a1a700940ba87550e1a1c1c3ab8683206243ec3318c9b17aa0ea43b986bf1afa434c64e50fb8f4e201c3d881c5004a01b43aa87571ba616741d4817b17aa1dc407080df0cbe1bf2805c4c91f22402c2629030a0171c3438384390d0642dc0e2806d009a029c3d488030f8602cc01287550eae43ec3318bd507520f2c3b98d7d2016098a87dc1c500da013405387a7100e1ec401287550eae374c2ce84c321be) (ReplayFast.packedGroup 6 0xdc42bb8d2886e31d540ba86010a7a000c026843b0fbe20143ca8f0500be054c68b40e18006346c038830b001a34ac87c8d2c81bf42c45758d70804b000c1b881750eaa1d5c02a80df1a4235d40ca801d004a1a846d18d96804b037c012831b1ae5037e02a817501c20f0c415831d01be12221e1c0e1000605d43aa875707a60f0c79584911a4a00740ca43c387a601547cf83c282ef1dcc0bb43c3800605d46928d2f0b3a0c6c82483c287a701547c880e1000605d402687550eae0f4c300853d0cb211b424684910926007c00e83e507ea3d4c6918d2f1a363c6c01584bf08861f7c3f288050fe21f6c3e284131fb6000c1b88621009a34747f88291050618f232cc0e10eaa05d41e986010a7a01547c88f9f0872400c001804d1a5e346c693859d0cc60fac83f84431a321f9410282830fe21f1412e43d380aa3e7c1e940df8eba1d543ab80de8b3b000c87740e181c202cc02a882b1f3e1226001837102ea34bc7d3904e81c3000c26380b306e205d43aa87570b3a122432c819500360b6407086a11f4e13146da4659898a34922cec0b302ea3e9c001800d00aa3e447cf84b50166000c1b887571a5e346c693904f00e241fc4ff82d91a3233bc10180b9209511f62ee8c6488e336043318d5c882313341e143ed8006013483f89ff1a3233bc141878487a7000c69783c38ee634aa1bdc3151ab90b0e32d8d2c81bf3dec0ca80e5016a032406981ba81b710ec04ecfb90f290156264837a804b000c0ba87550eae34846b99001032900360e48f9f1a55000e0ba8755004a000c05b80c1001a01546e087911ab201647ce83d301261fb46af90831b0d0166196903c80ab003400180b9017e026c04c80b7004a01b40ba8757063e3ed40b683d91a7e33c44ff80b51a6a13142648d3d1f3a402c3f588030f8636dc1be8d32801b000c06080bf001a027402c8175004a00343aa870d0e0e036c18e8fa700aa35d45278d97098a16743508d9f0cf2194c64d405582ea009400180db063a3e9c02c80b70eaa1d5c1d48bd7212e131c8548175004a000c00680b701b61d5c3aa9097098a131c05f87010e1a1c1c3ac875b1a8e374c02a89f9054e191c6eb86790e9a2f4c5ea868717b1015626284c7000600943aa875700aa232482984db1791036e02c8175004a000c05c800d016e1d543868707058633ec6ba8d610f22365c350809f098a02d48498a2b068e32843608fde813f35846ba87550e1a1c1c3418d950cc6326a02cc0030182003405f8059013b3fbc4284059800602e400680bf1772344c16382c31056003e8688d7c801b13241bd8003018200946c1909902ea132400180b7016a0cac8344003804a05d406f8003096a029400680591f3a0f4c049800f097e40847fe8d310512027a02cc059001b000c06f80250eaa1d5c00680db2136003c1e183a917ae1b1404e43c38006036c84d875520ba3674795866081b7003400184b502ea036c239832b20ca0f0c6ca84b71b2d0f0e25a86d302ea419401287550eae0ea48798bd708e202d42758bb481b7000c25a81750eaa036c16190cb1b3a3fcc6ca42c3804a05e6834909881b7036c0068003096a05d43aa84b7097a05e46ce8d691b2d05e600184bd096e037c01283a902f241ac1f6417985761d543ad87571b7e1e4417f8d0105be29e206dc0df000605d406d8d871ff212e48048d8c81b7000c06f84b7097a36248358d8c801b000c06f8755001a426c00780db097e12ec0bb8f050cc2432479583df1b2d05de3aa8fec81b71d546ba809d9ba63c1404ac3df1a8d003e7fd8d90801b000c06f8175001a35cc007902d08da12e42088d7c801f12f432c906b1af9003625a8dce8007037c0128003001a003c7ce83d30126027404a829f013f013402987550e1a1c1c3ab89f914561b0c15e86a10d7e28a47ec8f2b0d05025606f800d001e0f4c04e80931f3a000c01281750eaa1c3438380951ffa35741448a2b0d8628a43418439203240b204ac17515520032007c059001b000c06f802500da05d40268755078602544158aeb014e1e9c40387b10f961fa404f865d0ee200346ba8d951e56365c35090eb08fa003c008849302ee0b140cb82db05be33ec065808e801b1a8c57583c300da1d543ab83a917ae05ec0bc800d01b6065c16182db05be0b743c58cf50ee61a8484e8db88ee3197404f83c300da013400180df012a20ac57580a70f4e201c3f487a5100a1e8401287550ee235d48058d970f22130c6d28cfa8ee3197404f83c300da013400180df012a20ac57580a70f52200c3f187a7100e1fa43e587b1004a05d43aa875707522f5c0bd8179001e003406d819705860b6c16f82dd0ee233d43b986c31f46110c29e860099eb34546828d5b008a0fba3b8c06d015a131c2618fa321da1dcc0448d15008a356a32ec003012a20ac1ed8d72813f0f0c036804d0006037c04a882b15d6029c3d388070f961ec4195809f0cba132436b84730c9e36548738d9e8cbb0cac012806d02ea0ea40bd800d05860b7c26490650dae02d4879864f0196340c239865119f9027e195882b09921b5c239864f1aee439c6bf4095812a0f0c036804d013e3e4405387a5100a1e540018d93012a027c32e8d6f1aca422232ec3c3013e3e44001828900da013405387a5100a1e548484095878601b4026809f1f22029c3d488030f86))) (q (q (ReplayFast.packedGroup 6 0x334a006c757001a02bc0de80571a42349c68d8071009e0c5402a90ef1a5e41fc4ff82d50976346467782db005e027c00780bb0ee6430204fc00319a212542328d2280af027c06d8056813f015402b800d03b6117c0704057801a015c6cb8d61016211bc6ba8d950cc61c1c38686830eba1d540e690db1a72167c04f86a11ae60b1c4ff819b036e266202bc00d00ae02c42378dc303b6430a02bc707001a02c4237870d0d06076c1c190990b3e35ac1bc8172801b003418d8179028e000c66d800d0eae0c6c16c816d00ad051e006831b028e05e606b8177898a02d20bac5011df505ce3ab859f0b42374c6dd8ba916aa1a7c1d3876e828f003418d814702db035c820414780aa1d5c006831b05b2015c070c00319d201f63b98ce480af006c383870f070604ec0a181630aad003e6bd807c801b1c343838757001e003487781c51f66365c6b08d731aea402435086831b2a027c331817317c500360708d2100ae0032070cfb300af402402b40db8006117c66d40a1878e256a02fc4d30169003e007805521de051c02f845f01b5017e06d80cf0eaa1c1c38780e100be0284782855681c31c1c386868301b6033c3ae87550eae03846cb8d611b2a35d46a986630d42167c5f18d9d016a05c42fe89ad040206dc0da84e102b602341a1806881c31c1c38686830eaa0ea40708d671b6a370c3318773158636fc27685fc81c30ea4383870d0d061d543ab80e10bfa05b43508be31b76405a0b6c7070e1a1a0c3aa87571ade36f46eb865b17aa2f8c23a84e1176d03861d480e10d421dcc7bf40e18e0e1c343418dbd1ba6167c070414d8d4242845f44147801e015426384c5028e34ec6cb4147828e36746e983a90d423dfa0a3c7070e1a1a0c2cf86a301c2027c3508d7481c31d543ab83a90ee6410c5ea40db80061d5438687070eae335466d8ce119d20ea43508bd71e0e40243418d6319bd02860af857703fd017e0af820e804f033c05a400f8eaa003c7828d1d1af235cc6be80258b3e05e2007cd79004e360425d8d5d009e000c66b80cf004a3f5c3ae87551a6a003c02f80a7017633dc01b80b521a235f42fe84e1011a022c1a1906f0369017e6c084bb1aba013c3aa87a910061f8c85190090c0235dc29e83eb08e2110a007cd81098e003a013c00319ae033c19080b51af234746b9870709aa35f42cf9030804b0094188830f1ac100961bd8d7280071d5c0ba80251f5600940ba87550eae036c6e68025000605d43ab80271f8a3472013c05f0006347c68d82890eaa036c7958d2508da009c05180970142009402680e11f3a3c6c6ab8ff081b73e7c01281750eae3f1401281750eae3f842ce405f804e028c04b80a1004a000c0ba8fb500be3e7c68d8d17038634ac8048d2500ae3e742ce866307d9015e26a846e804f009401380db00ae05d47dd40db804a05d40a3816d0785015e01381750eaa1d5c02b8195003a124405980da80af009c02f87551e560094001804d0e1a1c1c68d8d251a3e0a2418480571f3a024c34184bf0cc6431c406902a80bf00940018175009a1d5c18f8fb507b20ddc7cf8d1b1a2e0a340a8805f0f2a20143df8a7d061e0c5c68e90b31a5d009e01281750eae3eac0138f9f028f030405f80250006416c68b4027804e3e7c0018d1b06120c5c68f80551a5d03863ab81751fc20092013cf9f004d036e3ab817507aa0092013c027004a0f040018d1f1a4e346c06d84bb200d036e14480031a4e01c40128175009a1d5c053902b0f52167468e8803065a1f0c80d83d8804f27f4012c00320a2009400181750eaa009c06d882b01be11dc07081c1001a13342fe8f9f0c22345a070c7551e5611b400181750eae03847c78d25032a007424884cd02ed03860018175009a3e7c68f8fd71a5e030425f80a70f4a1ea440288030f2a1f8c07090b9003a0f941fa8d2300564382070c003082234ba06dc755004e3cac012800302ea01340708097014600342668601217214f41f283f51f3e348c68f8d251a3600ac14480db00b503863aa80271e56000c0708f9f1a49038601280270eaa05d43ab80e1032a00746d140e19f2a015c2368003009a34bc68f8d1b1e3612fc060828921ae355c004825c80af1d54795800302ea013426790b3217200741fa8f531a46347c6928d1b1a3a00ac060828900b61e5440287bf05863fc2013c0e107a60dc407080251f223e7c00181751a5e167468f8d271a4a346c03884bb004e402400640278182013405387a50f52201440187950f860a24060800302ea1d5c02b801b01c60b6468380ab004e05140a3814d1a2e407469440578006013424490bf00ae3464011802b042600841f98d22891305d4026814502760ddc81d825a86e303841b883d390563e7c2ce437181c200947c88f9f0872400c00187551a5e349c68d83710cc601c40018d1f0512030402683790f6d038600181750eaa1d5c26480e109120cac2398d251ef6065405a80e507a5122607084c9004a3e7c24443d38eba0f4a244cf95000605d43aa8d271a4a346c7f9800302ea373c68e80711a3e03040068d2b1fd63efa1e9c0d5019606ea070cf9f01c10f0e0ba80bf01823f346e040e18992009400187551a3e349c185807101c20cac36b864f1a5a19441b8c1c1001a3c1468b40e187d612dc01280031a3e03040ba87551a360a2407086010bfa) (ReplayFast.packedGroup 6 0x17340dd4a7d806e022a53cc5f50a1616da527c1d301d206324ffc6b7096527f632681fc93f31c4c79080210c5209524e4c50b0b8217ac2db49758276050c2a5816892e71d1c34e4671839a07fa335c66b0ce21c4a464c31f06ad21461ff83fd0e2520fe15f825c90571c242ce480783b202d2402cfc90ffd200e0ed813a9003005403447ff86f211e23fdc61f0c7d1fe62cc817a8fef0efc1ea47e983ba1fa23f8c5710a063dda3f7c3e708751ee6071814280b3076402c41eb83d601ec3d187b88fdb0ddc130437f86fe1c4a364c3090caa1b6c36447e9865a3c623f1c35f075912b62e785348363032c0d884ad01151f7e79082508fbb0c2432a86db1e46097220ac25d0f821f1c36287e70e96105421f855d0d351f6e080822f00411f661f984548faf3c8412a47d39f421e7483647cd898a11523e5c1d905811f16196805e8f87109432247bf80363da412a47bd819627223dbc3f907ee1c4a3dac77d1e1d1d4e11587530f99059606681651fd11ec630881fe8f5704f43d4c73d07051e9e13087a59f5210f21f8c04f07e11e8602787b68f2301446ab478d821a3c223c5c07120151e1e02890268f0b1d5c79847718e2a3c4202dc04d00b50176026805c84b7013c12d42c580de0b120bdc06d02f510fe028843e887b014421e443b80a210ea221c05108851106028844084bf013c12f4263809e098a12ec04f04b90986027826088f701c423d407b80d601ea164c06f059111fe038847e82c71c540b1476f90061fda3a9c8030f791d3e40290a68e9b1f64400474b8fb21fea380c7f10ff10d8e3ff83628d47201c35146c5900e1f721b1c7d706c5004e3c680128d471e1c0094479809e11e2330c0c5006e01a232ec7331ee519662e88f4e8ca31cd47ba464d8e2a1d4a325c7151e29191e38b86468a6b1c6429a45b98eaa16e22ddc7550b7516f63aa85bc8b6f1d542db46458e2e1912324c7170c9916fe38b86488b431c5c325453b8e3214ea29bc7190a6d14ce38c85328a731c6429c43758e360dd22cec7150e990ef63ab83bc87731d5c1dc44898eaa16fa06dc46d01b511de3998f6286df1c6c1b7400380063392239c00319c511c60018ce088df000c66f4411800633621f6c00319ad0f4e0018cd48787000c669437b8006333a1b8c00319a10b8e0018cda858f000c67342c3839a056416041738f061daa0b3c1cd02be04ea0b1c57d0e6a1d2a0a6c5fd0bfe142c2de41478f6a1f1206fc5dd1535036e7e1800c80fb1f643f7405780763cb202ac03920dd009600e8436801b3e7c006400f81ca0082006c00f20aa003c006882b00aa43ba007c00d1056000c38087550e0e1d643ad800f004a336c6cb8d7300ae360c03e82a90e9a353c17e836f05ba036c2cf90471b39036e52b8395156101f6012800f0006053466d40578006336c066882b0e021c1c3ac875b0556015c06f8d4f060200dc034816702ca36643a7836f1a1a0dac6cf829b0e8e2782012c00f001a1c043aa87070eb201f406d8163028e0aa43a68dab1e0a1c041b783a907b636342cf802482c7003c0a3814d9e3a0804826414780fa000c1ed8cd881b70034415807d07b635c203ec00f001a20ac3ad805500fa0aac02b80df01b60c0206fc2ab01a641ca03ec0030eaa33a4782807c81b700dc826409f8e8e2d6204ac1cd0169015e155802f80764132012c7550eae2f641ca8ae4801f003c06d8b56801f036c0b980db001e117c00680db001e009402b83a9058e034441580df0eba1c043ad870f200600bc04a82a906de0bf40468cc7095606d423480670a66038c0904095801e0ea416380d110561d7438687070eb61c3c8178465080a19e404a82fd198e056c0da4095842209dc03cc129004100be1d481c510563f5c3868707013e051c13e82a90cf201e40178094828f131c1d4870d0e0e1d5c1618679029a025604a8d90814f084412840579056015a017d0a1005d009600680db001e071441580df1fae1d6c195802509921b4c36b86d90c9e051c0b183a9058e0b0c13e82a905fa01e405382e3005f00bc1b88d37017a33c21b8c0c3017633e2171c0d11f49029e25b8cfe80f301447f1402f814e1e9440287a105c634dc6a68cf9033600bc170807885c70b8c68842c78eba1d543ad8757007200dc100803d1a1212cc4b9897508ea25c2161c0d10eaa01a427685f9025e17f20b1cd711a6a3f446bb80c302c5051e19584c90da61b5c068882b013e01cc01b80b5058642642cf81470fa50b0e136812d00d1036e06d800d063a076c0b6416380a20fac6d740db801a20ac7eb80030eaa1c1c3878fb30586336c6cb8d731a72367415580cf0972167c02a8d751a1e1a8441f80db1b2a402c3f587e91006201c3f187a7014e02ec67d803700d2058c6cc85570a7e2f42161c055215e1dcc1ee8d46804b134c239400d804a003482a40258eaa00946cb82c31e0a367438383830b3e000c66d87010eaa1d642348d990e9e367c3a38b950716057c48442c3804a00345ab420f864e1b5a03ec00300f905ce8788d88804b00346d5800d02e60f6c3aa8f05004905ce1ed800d21d103863d580a6804b00946c6409f8eba1d6c17f81b700ae0ea404f80e10b3e051e1ef8d4281c31d543ab8a7907be0b7c678409f8eaa1d5c69b8cf91b1a066c2cf8972801f000c0078cd880af43646b8400f87be)) (q (ReplayFast.packedGroup 6 0x7ae0cf81eaa00319147fec7110a713fee32d828b0612030c5dc8443001600447f64ff98d82199a76cc6c1078e3592767c20b07e13b36187900c88e31ac43b540db81b611c2748c6270c8d09fe13f8dec8d031c6c77e467d8d021c2433e4aeb8e3e1dd223dc3eb08f51e5e008800515d51b1635686448827104c36287969d1f1ad43b54e8589f214726f8cdf11d1e3a143298e909be337c476686551d9d37c632d86631db109fe13f8df09feb0bb41a84ff38b8e1daa7f8c6b50c913fbe313867e9fdb0c241f847918f2209727f5c71104393fa61dd82d89fc708147efc31704b93f6e090811b0ba214ca7ecc019003e3f5e77585369fa3219c1ca88569f9b167c0bd4fc38a1a3efe201871282b3056409e4263861e098a7ddc5c5090629e27dac39b072627827d9c39f11893eae267840309153ea64608687117d3e9e03b81a69f4b1c843a44fa38a063e7e39e87128f9b1f342354f958b123dda7c8c6210c753e3e0e78d4c9eff3cc437b86a49ef71c7c3a4451b8dee146c31f4f758ed206dc0da803f01193dce31386449ea701dc24f4f4f8e7a155a798c5db0b453cb635e8f238c461a9278ec6b7010e0bfa78dc41b085a0082012c01500493c662c38d0c9e2b010c048483f907e016a788c06705713c2639786230df93c1e1b083cb1b013c1630f86fc9a27163c79f45798af2344a6e9c6f706ea373e07785229b9b1ab43b54dc38b1614d26e0c6bb0eed36fe033857f089e11aa6dec19b0c1936ee07781b89b7317242b7883a9b6f188431e4db588ea1a926d9c6930c7936be2b48dab89f6147a6d2c4f90abe147a6cfc621057a367623a86aa9b330af41d94b55896e2d526cbc2bd0d4d36562ed85a49b27142c2de4d91833a38626c6c323042e09d26c4c0d3054e41ca6c3c31d04220a9c13a4d838d8635926c0c2bd075935fe10d87129afb1c4c10d83be9af701bc18387ac9af317fc05484f49aef035c27a4d738cc611026b8c48b092235be2e288269ad70c540e48ff69ad304341ba4d6781920bbc0464d658e4e1dda6b1c0d3039e02d26b0c0d303a202d26afc01d1a863bac08e4d5b9ab637c41468e749abb033401d80689ab70a84143829f1bd9356622380209aaf142c67e4d538c4218fa6a7c67504f5353619280b49a9301240104d47840e0b8483b4d438c5a34fe39d87129a7b02b405586d29a7712fc329843c9a73074c07481429a6f1a9c69ac3c11a670aec1dc435b8de21dd21a9c35b01560d4a698c5d3010e06ea697cd2f1a6227843498b3c9a631a5c34889d89a5f2d244ef8695167534b618f83d89a57164c3264d298c3e18f2692c4f90ab6147a66cc3c71ea12f5e34a8748909717243b548458b9214ca41ec737106f1df42ce48278a1616e2092c0e50319047e0928015023d126635f8776871f01c4035838f108a1384413438f97ae349442285cd071e212c41e806d00e201ac5e4883719b21262693c4070a393496038806d109633d441e484f8a6616163888644871f212c41e838f109e01b40388d25108a16145e488369a4b01b40388cf49a4714147bb4d1f864a0f5a5e9c5050a6521362b98d0c9097171c3aa807100de212c5e98ce910992f4e1c7884f0e2a1df45e9876a9a3b14cc3858f3e9a371df43b54d178196023268acf3f0e12191a689c7351e7d343e2ed86089a1b170c2828534871f0e3c4254be987ba18221c7c38f17d134260c283be8b57178c2d54d078a0a14e2682c24706e9207e214880d8a0614da1c7c38f073a0e544068d01103d340e214853a9a0309041ba4cf98f021daa671c06702d120ee28185349063160c2994829885e1682405c24706dd0e3e1c7883d01de01b4038806b1792069467c8836871f20ec1c7884501de1704036806b034a202c418882919c606147b685d70b7120ee07784f70a0a142c41b883b19df157428f4ce98d7e1aa2671c3c1108f06141dd483180da01bc1d8c3c5076120261e083ba876b171c67e438f99d220dc2b386070bba20ec2eb860d01de3404677883d0e3e1d241c788090a4a101c6828831108e0ed40868d03103d20c6348840b109a138c41843b5876a03f467143b58e2e1d54010862b0b7e08dc79083b5024534162038d050b6e1da42e288310816211c31486449a0b01c40358485104f126c418438f8eaa0e840f1838f073220344058827103e171c39e871b02260dbc2db871308061f6a681c3870262209a680c4f70a3d33fe2ee860699d303bc036806b19d206944054cfd830a16e224ccf770a6620c4203849899f710a479a4cf999d2202a67bc62b004133d62ed85a699b301b403884f70a0a3362677c06d00e22f22674c11719c5339e08a853899cb18ac314802099c70e5440f4ce18a0a16da66fc3452179336e37f876a8ffb077c3fe4cd98b5220f20fbc1f703de02d266bc10b0a69335619d82e699a709041b74cd188ae14ca5ebcbd71015333e2c48f62998f084c1694be997b2211a5f1c07100d6126a5ecc07100de2f425ebc06d00d62f560f381a289e713cc05a4bd380e201bc356884710962f4631086aa876b1c2c2e385b9030a20a439e882707960d84036806f07692f2627d85a89773013c3f28da91f423fdc004825c8e9f01c425d874e976f031c05a4bb5802a09325abc5c50b792d561f58aeb887a027402d4ae583a203548204ac380560304151805a9553) (ReplayFast.packedGroup 6 0x156c8da51bf89f246f6205851ca37315fc2ab50838d521aac5e886bb0c3a188c89f8b3692eb138c8dc87630ece16b423682bb234e25d4261848b0dde1aec10791bb0d52420a8ddc7571a8546e68d683bb098613c483551b796721a544ee51b597a225445968b172367079c8d8c5dd0c1146be1fd84cb091525d61a5897517a2439a8d6c4e3076e46ae2dc8401106546a62b3855d18e22f4463651a7967a2f445a351a58b8e06142dc83bf0e0a144c20082cd2316122c3c080ad0162008404181b9036e041c0ff51a3870a0e545bd51a1870a2dea8cfc391147146761c2896ea3370e145ca519993c20e24571519786ba140437e5195872a324a4c7c55d131d464e1e783b8a3230e4449a518f8bb61de28c6c5cf0942130c29985070a0a12428c5c7570ed546260f381e11215461e39c8682a30b040c01051838d56460630e8644a2ff178c2d1517d8e52178c3bc50478042046c823517b8726246a8bcc0b107ad45de35f85e315d5003e299853507ea003a8bac5dd18c545ce1ca8cc299cf173c2188ce6a28702bc0589142a2e30c941b9516f8722292a8b6c39d13a132563618c94a2d700641295169871a2e928b3c3c10ef145961c98924a2c7143401051618a4a14741b5851aa2bf2d248938b34a2bb1cac1e3877695a70e34569515b871a2b5a8acc0d503da02d28abc26d0cf945560e783baa2a707cc0905151898619142018490a29f0e7c454514d873e22b28a5c7390aad452639a8556a28f0a043344bd997b21aaa8a2c40307ea1912845c31b2115433610d90cca2870b6400f8490a2831a2c7d2513f8e7219e289ec3c11fd144ee38887090aad44e62128f72a26f074c074818ea26b0f1c56f513381f21aac30e86f70df20db4291821f080e1682898c38d15b144be2ec8608a25744ac355512d899e1b4a895c6f70a3d44a687b8ca2a24f3dfc595512597a24172891c16b077544863139106a23f03e488ec1e7034d446e11e8648a23313ec29151178e4e44563608774a20b441462d511384f60ad2888c7350afa155a887c0d706b144362ed910b83ce182a884c2b705da0ad2883c7330cf144163608c54a20726cc07c8c5aa2031afc3618cb0a1ff1afc3618c56a1fb176c2ee8c2aa1f31afc3618b40a1ef13ec79850f38a1e1c4a878c5e318dd43be4eb839d166943b60f38608a1d70e145c450e987220e5452450e7873a2762872c39d1251346e38a8d1aa12b1a4c84a50e38ace1492870c975168d437e1c88a10a1b70f141d650d9878a2f8286ac3c520c1434e2dc87050ed5434607c8d24a19b084c32350cb870a2e6a85bd061216d43261ca8385174d431e1c68966a187418464350c1a0c22c6a85fc38d15b542f612485a0a1770e5466250b7870a2e1285ac9b701f2317a859c39d13bd42c63608d64a15f072c05a50ab872a32da854cbd1072a32b2853c5591eb9428e0f3855b0c1942860f3860ca13b0e54629509b872a317284cc16b20dd425619e86e2a1270e344a3509183d2215a845c3270ddd422622e867ca1072d1c83fc38d15bd41ce570838d169123862b088e0a0df079c0d0506b8596062405a5069872a2632832cb0917a22c32831c8b1071a226a82ec3951355416e1ca89b4a0af03e40d25055864e1b4a829c5670ab62c7a828c1cb03f925d61ce89dc8fb7076c4ba47bf847e1f6a3c9c0e30f7d02ee25e8792805b02ec0164ff98e4e3fe26b5c04f1ad535e62638d788fbb0a2c3ee45478e46151a827c0d30ce13dfe35f8f7e9f9b071c7e64fb5873e3ed27d1c7191f4535ce25f8d729ac70c7c6b145ab8a0216aa3c5c4b70f151e1e18987869063172441848498b8e2122408c5c3102140260eb900882b307340ac504b8d0a34a26a7c32b1a9d355e2e38d568ee31dfc3b841918eaa1d5c0c9801d032202c424881d5001915e63bf8578836300fc0d8481d8116010c40e50499032410c046504787ea14e267ec48d0916007c2008cfd05ad410e00b8019207f0b4c059848a97c7198c3c84bd98dee16a2424c1850b7520d600c88338986122a417c81d011a024405688110919207600c803f1a0e123a40cc0ab015a0b4c00f848a902b188c355406b903a2f8c0354811830a406a035c06b00de205435a86ad0d6620d466a8810902b2064035806f105e1adc357881519aa212240cd03f10321adc5ec8832a07f01ac037903b84520ba240ccbd9103140c62ca8f0e9b4b03dc6d24db3844e36ca817c7290ee920862b88532903b40bc41286ad10422f6440e502f80e201bc67488209a3b162468e502d863a09e27c4c21104ed1ee61538f888f2f05043dc81688f231e5c3c842638416098a815c045024538ce1cf8395113936462058d528a8f157427c8546833306646c88e32a053172429a4c1f9a5218f43108c1ea04f178c0ba50258e76189c33c502198b2102c6114a7d818a29f249fc93b127e102c49e501d8426094280dc5050b7140660eb8124a02f1c4c3db90158c5e0082806c5670e913cde10b8f36a0170c541bc87a0a01313342d985fc83f3034c0fc81ff06a20d64238c5cd0f0211c2803c67d0cf20e0439c8142a00707641eb46d1842209ea367c6cf01661b427efc55f0ac61594625479380da014429f81c70f261fba70ac35d0df935ee3318fde8fa3173c29c41eb89f61472016c02d03d5067e83b87d11af506660cf81991c29))))) (q (q (q (ReplayFast.packedGroup 6 0x1ff44ba903f21463cdc15d8395235e11b480189550b8e06148d550038d521aac5e886bb0c3a254480185c7030a2066341870b0b711ff64ba90831f4e40fc82181970246428c15d91af08da47ac3fe88189f4f1df4261848b003e422c16948199596309c8f38cc28ffb0aec8d7846d17a220643fe85c121521aac35488150c3a1aec8838ca68ffb03e415d875708da346c5e88cad1f4e1e043fe912a903311b415d8bd101f2079c40c87670b5a3e9c82888152256156423b81a700ee2aea828cbd10eae0e145b186ab0e6e18743894fa795823e9c60e481983ce180c23682bb17a203e40cb904910323cdc3ab91a920a2346c6fd8ac100ee30728d4c46d17a246bc2dc88270e161c4420091a9236a122c2678682a3d7469c8f18bd10d521aac80186bb0c3a441a8f3c22923cb01dc174508392ea40fc851839508da46bc15d90831e6e1d5c8f18bd1165a17045e886a90d562cb480186bb0c3a1e0466d8682a107065c841503f8036007481f5083872a420c8f1ca5f16722bf48efc40b219b01dc24e50a3a08645148668020a1070e5484190a2a393297c57e80770345428e3018395214541a6020808a92eb1d5c4ba90691a3646962d883bea34347bc1eb50e595a646845884ad3872a2b4a834d0e52392138c8d290e523be41a44a551df89c643944ba91af08da477c1ca91d91896452c37f87030e2e314c7be86bb0d8619e462c51dfa3b22c1c8a586ff0e061c5c5848f7d0d761b0c33c8b0aa3bb47741b651db872a46728e7c385173d467e3438fa4a1cb138c872919f08da479c8a58717239e0e548f151cf967246b457e519fa1ca138c8d2897508da467c8e751d584da19fa8e7d1cf22961c5c8ea839523bd47568ea8958a39f47944d1519f89c625d48cf914b077e1bfc381871702d606241dc83c123b6415c03991cf05fd476e3c091af08da476c38f87770d761b0c1ce86ef0cf20d2c4ed51cf8986337a8cfd0e512ea473c8f490efa1de0e548cf50e592ea138c8d28603239e47ac87251ef815602cc1a2848b05fe006404550e5a3d243948f6d19112b143968f4839521c947ae4ba91d8a3d30d2c11e82fca3b3079c1df83b902d60f045ea83e300e60cc417f51cf92ea138c23691d9239e479e65b83951661477637d8522a39f477465691cf182947961ca894ea3bb0e5459691cf15ed4766271846d23b247748f1ccc3235a309a8f0ccd9176147762b38395236f2ce47bd838d236e1a1c56f839f06962cfc1368f719ee222b28ecc97509c6469423691d923ba477e4d591cf12fd47760f391db01f241bc0d3816b00e60ef417f91d38782474a8edcb3d1602473e205849d239e354a8ecc97509c646948e6839523ab25444a48621081618ec34a91d51251475e065808aa3ab0d2c17e82ff047613c404551d386620f8a8e8c49d239f087c0398300a39b159c85051cb95f22bec8c1c6c31ef944962018630a0ff0e5483f505b870a2daa4bac975059a138c82d91252306472684d8b0ca3070b348c1905b057611b48e48395102a31628e4c8151615416e3be918320b60bb4323913d880620ca892c9750e2e452c16682cb09c644948e491cd239e462c2d88cb7227a430c1c28bb1026e472a8e7c763213a472a8e6c4e312ea44941ca91c8a3973c6c32286490806092401051c9a34a2d1c1ce89dd047a47161a59133857229f653e8302a24b25d416684e3234a44948c1846d057644cc8e25183a306007441951c78722281a8e2c395102a26c28e1c16b104d460e31386470c8a09248b9c3f50041449623684e3235e0aec16582cd12ea1c5c8a59124939f0e744e7514b8f0217048c55125902a1aac354914b224a187435d86470cfa08f4139514b902a1aa435d9025224b1aac37b8b43165e159c6939182a2233c6c322509d8a26062c2dc505d8ab215744c9850b2295416e37784c3041d400e59c8815166d25d615d84e3235e11b44ba905d0a16400c84e8bd1072a444462e5003a0ba142c4ba82cb0576138c8d791a508da44945e8905b0ab2155c7a786ff0e6a400c1dd85b123161e048b991ad8816125a8b9cc270ace304282dd11120b5449682e850b12ea0b2c15d84e3235e469423691250ab2155c7a786ff0e6a1ce480183bb0b62462c3c091731986159c6545173902a0e5465f5125a22245cc35586f70a3e03e4892505d92ea0aec27191af234a1d5c236905d213a2f444c48c33235a15648e18c5d1a36170462385dd1ec6336439b8b76a38715842768c46a35b0e5462e8d1b0b8246cc623509d989e205462686ab0d52187435d9107213941764ba82cd0596138c8d2875708da417468d85c10b6246b42ac87b4a36b46d440a8c790ab632a28dacca70ab631da8d6c2bb235a2f448da8993237e25f28dacbd101f241ac5ff91b3182146b68d68c79195246cc4d351ad857646a44cf89910bba1ca489e8778a35303e4895505d92ea0aec27191a508da41745e8905b235226d46138c8701f2102c27c8522a35313b48d4505b97a2416c07c8395184e41ae2058524a0bb25d427191a508da46d43c085c1235a41742ac861b01aa130c835505da38603e482e51c3872a31f48e0c4f90a3d46d68b982bb236a44928d6d1ad077546d61ca8cad21a231f24bac2bb09c646bc8d2875708da41944ba8d1b0b8216b488890a3a36a2cc44aa90a3163546d65e88b2d162e) (q (ReplayFast.packedGroup 6 0x1ab44c2846d1efa181436189868c0b1ab44c2846d1efa1aec1c2905112bd13fe27f82210d5201ac236860510321abc5fc86af0ec242a44ba46058d5a1ac43b0846d15323d0c54844ff872a088635486b10d5e47fc0358a5315e2252c03b86af20ba2bc2035c6a90d5e46bc35686b108da47fc0358221134e25544a1897b12f9088635786ad0d621d8411091e301f213fc11491df06da1be437d863d0a3e15643a38f0f184d13fe07c90571511088660c8819157901ae236806b044233f435486ad0d621abc8ff84ff0ea61d84236903f134a0e547a189aa89ff088489e806a89fb1c043f242218ea61aa435886af23fe0884357876108da13f41ca8f4312fd13f6357897884431d4c03586a90d5e1ab43b4876108da088411480f917a20aec1df909b06da05ac37d86f50342147c1dc81df0ab20f04787861b0ef2181460a422188da40fc1ca8c1680eb1bec1b6406b80d601d423691ac80eb01ac35486b10d5e47fc3a987690ec224ec07c846d17a20aec1df816b0342077c841839503c2186c5458593110d01ae35486b10d5e47fc3a9806b0d5a1d8449f873b072a1674560406b80d61ac4236894914a201d481f894080eb102c35883a308da03e424e807508163df45e886c70d86205c6c885230442351c27e84ff0f1d294635786b123062a1a4a4c6ad0d6240fc55d47538d521ac435791ff0d5a11b43a98a5114b633f435789490d5e11b45e883c705760efc0b58a8509da2bda52dcaf910322542528c7530d521abc356846d14a2296c5688cfd15b5296e3a986a90d621abc8ff846d14b633f439d86af235e1ab42368fa71f56414252dc6af0d5a2be44a880770d5e1ab482e8af894a33c8c3a9c6a90d621abc8ff86ad0ec20e8c23689371faa296c52887531e86298a900c5dd0ee947fe3b491fd8ffa3422791c6a90d5e1ab423691fd08da1aa48ff846d1e4547fe35786ad0d8647f657d8cfd166d414639d86af235e41427eac6b10d5a296c3108fd50d4947ee1ca896e905720ac32251f988b219fa67bc6490c8e10cc67b4a919522460c54951f78ede3fda8fac1e90c1912962e2909d0906061468485b90e221e141dd85a1094a10cc0db80811f1d47ce8e08b7ea3e31cd47b151ef8a163d3a8f5cb3520c22c7a869c757030a434a8a9c6ab057634248494081810206dc8a981b8a38732dc0f38d250342470c64346a989c61aa28f3cd350eed47363618b42a3970d3c1a380b4a36b1ce42278556a3571cec2ce51a99e6e0e0a8d2c1e703c2229a895c6c3165d2a160f38bd505be0f8a4bac38516b524fe1c28a6e8d531aa4684893f12ea252c542883313092a162368989207e261c8d78f7d0d760e54895898c92eb25d449f8a85152a2fd489ec07720bb11b424d4a85906624fc4ba846d150a11b481f905d227a3df435d8819235e2fcc8958bf8a27b46bc6298c4d0e2a130c2458401080646ec883914516e541768d7846d15222a645498f7d0e661aec828d13d0cf12a161ca8a5310322bc249fc6a91a1246bc4ba8a8520a224fc4be894312f620cc4d3497b8452102c4bd89b50c7e1bdc30f851d135a156423b497b8c821a1c31f89ad0dee417428e493f906624fa4bcd03f12f524fe4ba86a91a122a148288395127e46bc236897919fa26ac81f87150986269424587330802100c8dd867912ce451635d915c92f346bc236897f12f2130c7be903f09161aec4bd8403220d24fe236893b127e125a828c93710662554236894912a233f62058bd1093a0b846c84a85906625d45428cfd072a03e48d7846d151220643ab8c19184e414438a87370986122c7dfc4011f7d2a265448abd1596102c29285230ab213dc27c91491541415e07c8a89157a102c1c38a730a4a148c2ac855d09ee3d3c5504cfd88da20cc8f14a85906633f43548975072a2a1407c846d20ae20648d7846d207e305c1148f7d06da1aec37d835d0a3e130c2ac848b1e1e100c6118b6b0e7619e260bcc1d1e86305a854c7370b39415e07c87810efa0efc0b5905700ee41bc60a4a8581f242a42368a85235a2b0481f8f4315752a168d7846d150a2a2c7be903f0d762a1c895d13d220d42a63c0877d077e426455c50a38aba159c636509b845236dc1b686fb21171d1c28f508383ce2a0a67eccfd10674514419503f8c461b0c3524cfd8d52469467e875708da40fc8d68b01239641963be8f42a07f346c59e4cfd8d52469467e47538ea62f4267ec97519f93e9e8e58f7d0d7619e267ec46d1f4e0e8c67e903f0ea7102c3108f7d062612746c8863b00ee01d41038d470d2a1d4a81fccfd08da46bc8e58f7d0d7640fc33e86ef0986035c2459097080206242dc503f8f02473457b4cfd88da33f27d3cbd119fb2be452d881980ee126a3fed03f209206146ab81b702b206e2354c975207e428c3ab87fd0d5233f440c89890b8e346c84d4819872a3cdc15d91af08da3e9c40c4cfd92ea252c2e384c319f91aa63fe8975207e428c15d906521063cdc15d91af08da1aa2832c46d12ea0aec81f90a30ffa4192841ca9517ea479c62746a997a220543548c4d0d7619f2828ca8916ce08a4821c35d06d9400e39d83828ffb25d481f90a320923cdc15d91af08da3e9c3fe9003103226d46138cc30b8e06140dc840b0b7203bc27b852290332f4435586a91356187431186bb0b8e061440c8cbea007) (ReplayFast.packedGroup 6 0x206460852338d663dcc65786c1244e2ad2918c82f11b612962e38d090ffa1acc25248db8d5220bc46d8395246212342678f2b08da42fc9199129224248ba919cc5d2242481a918c8db0d6611b47b990bf245f481c4a090f7193648b6360922786761b82903cc3d22a2315285fcc5b21ee328246dcf2b08da311c64784fb219631c45e4816b11b60e5465b87350aae15642c0851f01ee243a46dc71108021e1424786b30b4121363ab9016905f20bc40885c30a0a16e40b5846d072a42fc46d84070846467424b884d184d467624b897ca1d308a432048dba17e0e5441788110b8614142dc816b08da14e429980ef11b620bc2e185050a7203bc85f85b902d641bc4178505072a204490350bf872a20bc40885c30a0a16e40b590e891b7489c0d081e311b6467485f8aca91b7309c2c688daa44f15644da85730c0e17744c952079f2a26d2874c46d196e3e54916482f8442108c2e78395105e43a49138539240e3e54651520781de11b47ca8acb198608a4903836ca1d30e54795846d191e32dc87492278a0e368a417c82f085e47261fa848e905f20bc11051b78e4e1b0490051518bb6445a8a4c503229143a68a48c71219714048bf482f8d664542354c82f0d51411e82b90ca92ab042c29d482f80d6170c41785050b72427440884e7208d20be03587190b8620bc3be92310a0a43a42dc816b1022068c23691b712aa2cc40f391c8a36f1df42e185050b7205ac916884d070a42a44b550e9905e489c03550bf8b1a2252426d06f217e079c837860901de03cc2ee8d0d109a163447c482f89c601ac2e185050b7205ac40881a3245e2d1c4aa8b31105e079c8e490e9236d20be0d1806b102225540f385c30a0a16e40b5909d105e4722918c6b1231548be0d1806b1022170c28285b902d60e544da8cb720de03bc0798d0d0b162492916cc111342467455a522b8d5a1922914c7571f4545d62ed9174834701ac0d1877d0b123c3a913c5051f2948961e39060938308a411389c0a29315cc8a4522387262422910c6f906d9487e0f383e2a43b0f1c5ca51a9a3520ee290dc5db19b1486639d862f0e25485e1eb83baa42b176c30352138bc6176c63a41a383461aa2908c39f1155480e388870b2405483e1ce89d28ea71d4c07283bea41b2c8c5968adb0bb61c7c905c3c70ef148261df8f2f077545e60599178a40f1bec798514b8df6452a902c42f22a1480e1378682a3ff0aec35551d982d646861e083bca307178c636514b86da452c31f509b8c5608c432341a389c6068a70bc6ad1ee5068e0d188338d5a20ca417c6ad20de03bc29c843507ea008440ec62b046a191a0d1c4e3230601ac408881d0a0a170c84e85b92136068c823882f134625141148d53080e14cc2ac858b0c1a07a4433482f80d614142e18811213a16e48239183103a426c0d1846d23422ae460a822900ee1274203882f0a6614e42c581fb1226046c0f0913d1c2d468628285c30b7205ac8d051a7870a29d28c1c06b1022207428285c3213a16e484d81a31582469c2738811135614142e185b902d632b40f3906f01de03cc29a91830ab246c28d3c9ab02d6411c60e8bd51959068e0b5846d14c647642738959167a2cd48d381e70342068c07782e10a72478e2038d52a3b325640b5904716022cd45eac07717a9454e39c8712a1370e54035881121362544271806b102211b481f89530c4201ac282871908da130c24591bb22a5426e40e806b102214142e185b9213a138c0b5846d208e426c8ec50478986122c00f8019208e161c00751d994b22bdc8cec077093a06948a5c40701de14e240ec4e3103944ae1e683b8a1d341bc85fc55921d12076358806b0b861c648a585050b7205ac84e8811217e44ac2e18505103a473c8ce91a183ce41bc07780f30a6a14e42ac84070c1217748c1836b1aa5460e48d857518f9207638c85050eae11b48c182bb103a2a148ec903f136120762e185050e321d5c40e518397a220543558cbf0c3a34fa895c395217d43a60778d0ca1c31cec80b50bf8d6201ac38c914b102211b485f91a7166a256415d91d8a17f01ac40885c30a0a16e48708189217e1ac42368bd1057646841dc50e18d6201ac2e187192296427440885050eae11b48708b2d1efa2f4489582bb103b1cec8dd8713091618bc0568021103a44f418050e1a35e1ac403585c30a0a16e40b5881108da43a4870513d8b86141402480450a7143a6408850517a20aec8ec83b9078241844a685711e9d43864a8909b83ce41bc077853521171564306508382d6202282bc7150eae1cdc389505185963c72801c38516e13f561a583029f4f0e145c84f2389f6351e27c8c6a980f304487b8c06982f325c87b8ca89337268487b899a92932ab45938c971946323c114871f0ace252460b836922c2146c31a86fc982f328c647871f20192fd687490e095770e5459c4a918eae3bf2543c39f11492a1681f8cb294b71b0c393877494a309b4801497b86d21bf24bcc391145d25d61ce89d4929701cc15d830092932504114836d0df21bec845863c92832ab487b8ab4927f1cf47e1493b82d60ef240bc567172d1e3e1148db68ea70efc8c9818e80d701ac354c4e30441181637f87030cf10886261848c80d701ac35486af0d6211b48ff822109ff2fd44c488191529088611086a90d621abc8ff806b09fe))) (q (ReplayFast.packedGroup 6 0x177481751858ba245fc35f9185182e489c54d5185a44e2ac28bfcca3182e319c2ee91170c0e326c2ac87331ee61d8479f512d8ba232846528c1718d2177452d912d193940262e887571c2e440c64f8ca31a6f188c3618d371b0511f61ca89f908fa40242ed917f230a26cc52d8475232a1afc3ba877b0de2468637983c10d4e169449dc2bb12754656614912d184146162ed85d10c16181c2ac81550a6614ec385810b1eba24928bfc5d10d6612cc30385590a6614ec38881ab0f0a20a2804c5db0ba21d5c70b9103201245fc4d98a5b08ea308a8bfc5db19921c9c3bc83c1077605ac83c8c871e8e45928a4c5d10216162c29d51158e3e445289cc73b04da189c33d50098d5a4022896c7331ee644a63b0859ca2071ab468d49f993f2440a294c70b0a523cfa881c3951926427485bc3851715427639b85891eb936ee2e887110c5618a48c2853893f310a46dd839513f211f484e85d1216e1afc4aa8c15182e2fec871c5e3205d437e8ae8b60a19b1cdc85fc58d1eb942de6098cb908ea305c8658c72a13b1acc804c5d10966411c0d59008a08f1e1432450098d6640024aac47519d20aec4aa83b89e6313dc2994dbb991e0e5465b84290ba2305c63887290bc63364612c77912622e6a60bc5030ae614ca54ac6c10d161b724fcc5d10eae1ab468d919508fa27e42e88a950eae1ab468d8c1708ea0e5460a4c19872a473a60bc7570d5a346c1ca8a85180f10a470b49f986ca27e254ac7570ba21ab468d90aa93f31ab42e887170eae10bc25980850c8a192438887090f0a06044fc447d88fa133480485fd151307741dd447d86ca11f24c4c6b32271250e38b86b3152124c61e0886289ff1c5c3ab86b30ba605ca23ec93110223cac27f86a908da11f44c49149128612342679121136640fc64e8b8f18ca1afc395920093131aa427f893108fa20442e8846d1366262435f89430d4a123c30e86f908020fd429c80ef06da087c2df49b38bb633d4798816b0dee1bcc3558779135b0aec8d049a18bba2baa4c4cb93070e329223ec8111e5611b423e914910c60f041e6912d224240fc83085ad1901250e359920488fb174438b875708da1e0c3b586b3091a123c059801f0802100c16991bb0e2648a41dc871d078240fc3bc85db08f924c627f86a908da20444988f2b0ba2250c8a489890b55266e19586d28b5733a42d682bb078224ec2d5498988da218c4aac3c10b59250e1c287170eae11b43c1876b0d66123c2008395150a46ec5cf49318e2e324481f8cb10c4e24c41c28b9c92631d5c39d92290e2631cc27b917e90c71cdc8d4482f8d7e1ca43bb4827870a0e4c45e45ab878e2e2c2d58b7e8b6b16344aa45b1872624322d6c6bf0d4a1bc43bb44ff8b5a1aa427f882f1312218c2d8846d21ee2ab44a180f91a4a2a841ca89ad02d6209c2e291af151116c6354882f09fe16b44c4886308da268411489b3133608a476d82bb077e0e141ca904b02d616c42da91c3135a25ac82b861d1b6618fc2058930935b03e483749318e6e06244be89ad1262120c1368383079a40124cdc46d133603e41b686f90df618f428f86910ab244a4325922e9367440c4d990bf23be309469285c5246d26864d38c1701f2349463c906f103205ac6b78c1890c732d455a89a119520e5407c8229196e0db482586fb195e218c28f498998b6311c54a8989189e08a48258c5503ce0cec1c283e316ee437c5dbc3c114a125262e381b9036a41242418bb692830db417480731b75236e07781df036916b641785ad219a250446d8401076a1aa427f882f08da42fc8718c170816301a4a0c5d30b5a20bc4a081851aae342484e8483077648241e08325002e020405a83cf216d250623686a9105e13fc2d690cd208e25244a04dbd8afa192a4a4cc170452412c87b8c9b129243dc19d8dbd03d224148fec5950c95438e27f882f08da2504795846d21c547562ac919d8e6a3d72871cc1704520e14320863f21ee2e44349922f0c3a1cec8ea8a2aa08f42fc0c28d57208e3212866c6a918b643342368f2b187a176c90385a31dc213dc61987390aae156430350cd830a355c619904787762b261e090608b5b1aa427f8ca9072a32dc2d688db0802100c82345ad956a08a465a846d0b5a323c8658c710afa412c3258cae8b5b32d42d6904b195d218e2ac864a8b5b1ccc2e981851a12120c2dc8f3720aa1c4433d44ffa3fa218c1fa8407105e1aa42369231091e433427f8ac908da467407c90e30b59433655a89a1219a3042918c42510c547f643183f5084a236a6dec3e307820f1c87b8bff87722e4479b87370705236e24785c723f9218e918882f0d5211b446d923310c613fc56483950b5b46bc91a80f91a4a079c1c2906f17fe069c0b585ad247229cc5508dbd0ab23d3a91cc33b10120f8a5ffc1e720de069c0b58827154201dc5ff5235928626d419d86e10d761b0489089ac95932b2488189b3184a264e03b911c90c748cc354882f2462236c24285c5246a1acc91c84831ee6218c692899320de05ac6b88c7f245a2a824c9c6b31ee6250c91689ac90c703e443189ad0d82445c8ae85dd12d604c44c951c3936a03e48e15239a20626cc6929237990a426441352358d66171462d8f7318aa1b0488b85dd1866209c0b5898920de4574431813116ed48ce354923108da32d455a89a12466) (q (ReplayFast.packedGroup 6 0x44a493c52679922304c65891f788ea40fa6e7c76d24ce1fdc23e840d196a373c25285d7222e33646578b9b0e660eec90483c123ee1dea6e7cab5196a0cec23e8c4724ce323c27d83bf05760b94173821f00e6191c2df8769080e373c0dc51858d821b7a607c76d0d661094823476d830a06040b587f708fa1d5c8c2929925361db439b8c0f1a6e323493b929fa2523dcc70a841b0a29303e39b84fb1dee16942f18d3717f6303c8948e158c4e3dcc3238f1b089e084433f476da16e13ec5e48ef70b4a208486f876d1c294a7618d83b8a53730e45f78ef712aa1404624926b18594a666238c8f09f6169464785e318e21d4639a8750a4d71df40b1525ba2ba2e2a90ec407214e07aa70ac69f1c2947de35d86c1195e09bc33d5185830a10ce21992690f871acc3e147f7a4d61fdc8c28b348fef47dc23e80f1030a496c90e926b0b8e1c5c25285d70eae1e0c3b587f703be4a642b386088fef2a243ab81b71eea02ac05683bb0fee41240a65299961a470c58751f788fa03c490e926b16662cc48fb84a4a5131afc3958774a50f1afc3ba526ba4d6461692d847d01e2487425287170eae171c3c1876b030a2a242eb91850c16077c7ba80ab242d46160c292091af2142c39e9184a50b0cec93fc6bf0dc149ae1ca847d01e2487465c8cb7030a12942eb924f8d7e20243bd521d830a103290ac4cd091512960c285c7094a16ea8fbc5d723852a1615d86a681e303c45428b2b16422c9c1c68ad713ab34dc1ce839f164a2754452873b04da0e0c09883c1224e3db2542c47d01e22a14588925b16022cd427d8b4708ea298c77d85d917922c7c0b59267081a2d24796833b16861b8422786bb227d47863139290950b496c078847d150a36bc578856708fa496c078928715e13c260b5927495e313fc5784daf961a495c2b38be997d23db2542c47d10872c1c27d8b3115ee493c4aa816b081a2cca351c0f71b5d1036356927886671ce494440f1a4b60e545428c0b192611f462080f10ad2156c4848c6b0262466a078cab119461c5c3ab8333172a03c427b84f918d61034312c62722a510366518ab10666487493540f18e560d7442188410c66147428f8f090dfa101c206840901e2327c3128e170d4632943fa86bf0dc21b7419b869a8667210c42086330eae34dc64f927709ee14742038e17194a1afc30686070dc21b740e185df01860cdc19991f70d352a1693f921523c213ec54292658ab649d40b5929b180634dc9478c22950b11f460a926508ea3bec0b58a85251e484a8f0ccb70ad2156c4928c870bb604c48f05215a4fe13ec28f80ef03d6101c90a929924ea05ac942529b88ea43da94ccc1508ea25545428e171971485690a8cb6a4ff11f493f52978426481294ac21f2527189c2df5291889e44fa947d267089e1ce433f8f37077d4a3639d9288a5171ab47485289889e19fa24bc475092d4a1e27d927503d6147c0b5840701de4a1693387852412168400b876925014a0e27d85a4a4cb30549328c931dee32da940c1b50372031c046527f9882312c62e84ff17f149f627d8ef6a4f71bcc28e5279a4ce1e1432352778e2e189c69f527589f63652939c2430c9149c61c6839d139949be392872116e949b679585568867174c3598019010a10cc6d1526b9946360c64f5207a40e316a934c62b0c5248fa8c3c453230d499e3159208824304849225265992613ec625526387222202831d23920c5498626385fea4bf13342ff525d803614548c242cf843a0b3c05a525b92864966271878288fb10a423e52578bb62c9a928cb21162a2bdc8138b30a49b178c77d52498ba2156429d810b22ee2cd458f85631161490e31186bd0d4d457e458838b15c545061cf88a288fb174423e85051022061429985bd151213342b885fe9a3b19fc33c826b0da5161608b8f6888fb11f42e885891a3a14cc3b08584a24f17742ed8b1288fb1744804847c9dd32bfc5948b4509ff11d44d9447d88fa13fc92681172486042c8af9177022a040c92891271b76174429987170eae16fc389878502fa3ba48a086972422492439d823124b20ee479b82d3064e495a92cc3d7065a0ca492bc02124ab112433e5127a49a042c23e84ff022e490c8935247873e229a8bbd253114e159458a5127a2be449c9299246a24f45dc7bd9126a4a715b42b088a2a4a349340858711020616fc3c2817d0279493e5908af71dee2cc2926c5d10a76452429c85090a0e1c4427f924308fa16fc77f915f0ab23dec77486972492492e11882431dd549261cf886a9dd30e7c774524796422bdc59889551665491691b83bb039e06d2893cb49168e2cac5808475224d457e5a38b2b160211d48af44ffa48613fa8bbcb21162a2cc459a91771665490e2e886ad0c8a1c4431586290a72040c08a8020a48322642b18aa4a47f008491ec181241148ee5589079154948e61ca83850726231a2d4d0790b5223e423a88d2a46f06d40dc80c703fd48d62ec8efaa4671acc3225231872a48be1c2839113ed368e6d184b2a40b0c6c169482197163bdc5b0447d8ba211f42828811030a16f42668a890bfe2084217920187ea122a8e1c6bf15d5461638b87570c561c4a8bfc5030ba22082896c4751efd16d62e885b4a013140c410447d885211f24fcc9091e8e31aa23ec47d072a27e42e89009225a45fc35f9185232b) (ReplayFast.packedGroup 6 0x163429a50bf8e6e42fc5f752998bb6177447852798ba64a643c2836f24f14a961c98385072221b2951c6af1a354a662e9924524fe482400f801b0a2a14ac9444d7d8eae35f49044121a412005c3c285130a0a171c1b78120a4ff48fc23ec5c7030a48241df83bb002e0c9423e87fd8b8e06143fe85baa4d3171c0c283b50b7a2a2492f523f8b8e061438a875724fe021493487350a162d5c2428d7d247d4a3e8308c2ea4d349a493f859525131c2c7ae4085820e02140dc52678b8e061468f81ed1512499a93fc5c7030a250c4d992799f2a45424d9c505136549a60c28b57076a120c54485fea4cf16ec25381b6a4cb0894435525d8c421a9a92bc393070a22ea334c38b1209096612c8668a3eb108c8a45151a2a24822802c4d72009470e0b59078a253087c1b750df941a0e6c473508196462c4c8df8af4a0af23c4774c3931625304e1c28b6c97df1d5c90483bf00362fba5fbc85108a906b63ab8101035a48241df8bef803e14546bf4b8f881607aa4dfc0ef0ab2147a252c4070d8911f668b8ae5036d03c64df80f1030a11f42524b058b023d724dfc0f11287061486f476d8a1a3bfa287d20724f910ce1c589ec881b3dac4924163816213d2078c0f109c6143c078c1630e8203c4206843302c61db46478aa719221afc38f833b0dbe45743bb8d370d2e2e2c1e08c8d14a228923b6c43308fa058c3a080f10eda311c27d91030ad6210e7b5890e8edb10cc23e876d17de2554624476d886611f40b1874101e21db47b584fb220615ac4aa88d48edb13ec609910324fa499c776816b251d10ce21984e30866143e4a181630e821e0a219c1630e8203c423e84330a1e30f42b391f52511143e2ed921d0c1607a47b588ea8867058c3a080f1081a058c3a080f10866143c35f8f430e2e1d5c9139269152a268455592991535143e1cf8f6b120d10ce23e81630e8203c490e85db23862e3a0b1c76d1086058c5988cb71e96334c487839b1469058e219884302c603c465185db08fa31747b58a031249058e23e876d02c62c9c61e8f4b17ee24120b1c47d0eda143c3be8163081a2c3468a8b1a8a1f1db428792570eda2d1452f92270d822cfc66c905715bd143e6698f4b08fa26fc2878a11073623aa287cf4324d23d2c3ab92790ad2156c44a88f902c6489c3b086c10a1e24724dfcf4b18b6248c2b4927890871db442189bf1642324c7a58cd311fe0e6c51249bf908626fc0788ab1250a10346524a5781de0dd24dfc47d0eda26fc5828a5716521df40b18b131a2b156c67f4a578d7e489c52b49bf881a26fa5fbc56923e9281619b927e937f334c7a588d10d7e334c94289bf067a1b82468ca2d0736241a421c43311a2210c0788c15081a255465c484388fa1db4421840d19a63d2c5fb8955140a0e6c46a4bf7946e0e6c4884af18b2e1f32468c43311a1280e2b48fa691a311f446880f114062fe423a8f7f081a317a501c8d101e2176c578840d14052bc646880f10bb63dfc23a92652251280e27d8efb185123463b6847d11a22bc427d85db24f2156c5018ee90efa058c77d8af29407176c4aa8cd924ea2b440b5925c91a33d2c6698d15081a2344501912d14252346468912d171d10367a192690d5a103436290810c8d23461cd88d0971f2e3c5fb4e15899a123268accd31e8649a47a585db09f649e42ac85690ab634549518e151efe11d44374d159e8649a43be86ad081a1b1468a90818302420270ac5db0eae4a8c7bf86bf08ea234c19e81630ec2143c36f868d11b1143e38b87330e26143c70a52a39df6237293cc5db0c12077c7849278a54309042df5279a4f249747ba80a91a3d4a7e19b86dea537143438952998e723c0438952899ed6241290ec4fb0ace440a903c16b21bd44a630481e91ed6237a881cc0f0a3d437e3c2836ea08f3bfc1b74fa783d218227a1c113187f092c1ba4c0f81de3da23b6c3650ed92e3e27f8c3e936706142e38c0e91b74a043fbc04303711db623e876d030a12962528a891a3e06143fb873722511db63b687f708fa3e9c5c78f430e66415c4c488db13661afc8ae922714d526ce1c28b9291b7411c4d985db02d611d446d8bf725122d6a7a1cb8f1f4e1db43fb84331e86440c86f51458d7e4572881c9b30bb611d452d8cd916c93d0e23e925d02d63d0c86fcd37193a4a145554f439366176c93a847514b62fca5c7c7f70efa3d0c3ab87f72206174c7d3876d08fa20f4206816b208e0e1469b8b8ea08f26cc93a85db08ea33645ad4fa78eda1fdc23e90df20ae1ccc31392991f4e4a6494d9275089e2e448a2913e9f4f05ac7d388db89f6176c82387610ed23cfc2ac851f11b61822823d21d208d415e3fb87330c4e11f482b925d03024a7a86fd2a1240e0e1486f5207a54211f492e816b240e49d46508c9b245a2ab2950c47d107a1df4206816b02c64a6e94c9275172248946335299987a486c5bb525b8776347c05481cf1ee9347e1df8d1f0775493e19d86dea2a3005c00d8120a1bf2e445d791511751373e21685be90432dc441084fb1715303e2899209002e04823b6cc0f0eda1fdc23e8dcf081a437c25285d714b6493c94c8cb0a1bf103423e929b25461afc92e90df12aa496a92ec737241249e400f92a124b94a8e2068c91182613ec77d85e318e649e4950c76102c54a6e5f78c4912aa30e294cc7332253)))) (q (q (ReplayFast.packedGroup 6 0x20be630882f192120863ab92a3136629ac46a890502d62082482c71517de0efc39982bb1209235685b8b20911f174c0d6812101be45440b5888f11aa13ec2d285e3162a0e4c47948d591ca0e4c583488f96420e4c47f48219792143e5518229228a2b620d6c12101be1c547a58a9f0a1e174446a88210e6e06b47b44821a40e2082287c585153e3d2c09080df0e2a223c287873710c60f3c5f781810279223e5538a83111e2a3a287c0df02423d2c54f87570a1e346c46a882102d6496a410c821153649f466c85e317f52a6e5398c2c91ab318461c88ff180a13e42af91bc8a1f2a6c85f850f071605540a491f316e1143e47f88e50a1e235254fc7570ba64a8c06f8aad153e29b48a28ab6955b218c1e78aab879a401254fc0df0242174c3ab92a315360dbc10f8aa30b552a6e5ce8c9118e629ce2f18cd8911f2a74447855f171d29ae5ce8385166529a652c8aa714da2a7427d86689367400c58349318ab23d8a491c38b114d241e2e88f4b022e4912090c1210e2a142c0c287351af9048609088f18a0a49a2090c12106ca171c0c280df0eae49a423e87110a2626cc95183bb077e48243c2808505763cdc192808111e2485c1678483109213542689203120b440492e48f1830a0efc15d85c71512221e2dd846d17a104862e3818501be1d5c23e92a3077e0aec0908f4b25522cca090c185024249a2404c8091ea119a61ae87310df914a62eb877881bf1d4493f80f114d2037c29491750cd213fc63c8cd9153e4182334cbfd0e521de41e083c710c62d8a294cc6322ea1ca43bc83c1078e218c5c640df81be29a444387510a52176c27f8cd90b522e1441e8c848b6b08a419a82e48a53176c66c85a916ba1cdc66c88370a5116a6830908320f114a660088f116d1037e93f888701be49ac48340df8b52221c0788a6924fe14a406f8a9b0e521de41e083c710c629aa294c669120a4ad43be892319b214a463388f1172114a653989310ba216d429492a694e736441148b130ab64202498cc2b11e22dba491c5dd224e319c1148d911aa630ac20385b4920b241466c8a7310c60f0483090568cd32bd4604877d070a42a45af45a9910e29a47a586690b52176c4988aab09fe49ac4914aab8e6a07a42ed8b04926324c493588dc92631cd40f48b0491a711d467e45a99e9616a446985db09fe23e466c90611262230a540c77d2355234e0f485db0c1215642b18cd909fe32145c2877d1ec116a62ed8f4b1502234c39485010b522a8684187789503176c0f486090ac63364600883d16b9234628092348cd3221c93f8a810cd249fc44388d1194220f45c848d1a4fe221c4688a808cd33d2c33488d18e6a20dc4684a819e96221c93f890519b229cc39b836f0f0a05ac2ce877d255a2aba539c8bb1eaa2df2482c5dd25323ba43be90a907162df2446c045014d221e443888d0ea22412515c5db07720efc1e0816b0ef21bcc2d249058bb624148d08aa10e521de41e083c714e524162ed833b2342445c3038559120a08a417282bb1456192c63f4a2ba0f2476483049058c962cfa478c93120c1223693f8887111a23c455686bf0dba1a146de8aaa91e30cec9428b270452489c371838520961aec3498b91193628ac44ac44f22ad223693f88872566489c35f8b2718ce17741c28bfe910f1d447a58a6924fe22342ed88f1110e2a847aa8894910f176c7bf8475110e3d5454048f19e96481c482488d911a49e447852b98bb6280a1adc5db06b624ea853d20724e92c168538608920f1cd465088d116520e4c582890691a31cd438a87571e9623441b78f691a6e1efc64e88511f8614343db862d080946862ed86210d7e1dec8d08774a56f0cf495b493b8bb61dec93a86a7078224ea95bc6930dbd2a8e76d86a1244d29a63a88a68953f0f044318ba294d32a7c0b587570ba64a8c93f8aa314d23ba495a907924ea169461a84f7254d4ad67748f4b165231a4394838522ce2e4a79ec4070c7d29a679e80df14d24ace06f8a9b250e2ab279ec5d31e7a176c83c92750b4a13dc37992a70eea1afc6194f3da56633645ffcbff18ce2df435f8f3d10c52ffe39490610eea0f0435f8bfea56717749428c66a5631cdc957c5951eb92a8e54f816b0eae174c951927f255e4ac45519079155d4ac606f888d14d341e455086bf19b21dec4988a6894e7218c539488d81be22347aa8a9aa55f2a7c0b5927f0eae174c95192ad920a3ba466c92ad20f216945c386f322cf459c43152ad920e3d546344ee98bb617746344905a4f2336447890790b4a1bcc3bc877507821afc4318b8491e323c40f48609217e158c77448f191e24a1c4825279a53207a485f8393224d42fe19d83e31a6a44a476d4a9fa17e49fc3ab85d3254603c48ba9279157a2afc9438a9ea4f303c493f87570ba64a8c85f927922ea4ac495692af0ef20f1c5d152b18eae174c95191750e2a1cdc43183bf17de0f0415d810b037201cc3bc8cd50e5231ea957d175255a1de41e387750d7e2e92956c7290e562e02943c729250d42fe93c927f0e2a42fc39b91f517dd42fe40490bea5531afc92e50bfa4fe49e485f927f01be1de4394872b14d1037e2ed80dea17f42fc11485d3077e347c15d81ed036e01cc17450bf8e2a42fc95452ab8d7e1dea954c8091e964aa48938778a5531ca43958ad4928308a44a052a78216) (q (ReplayFast.packedGroup 6 0x240a207c73b04da18b4224867e86b70e7c43a41ad928648747b5838d0359068e1c689ea829f250c018871f029e30f42ed877907820f1c1dd8b7702d641e4619873d2351053e4a180310cb23dac0d1856d029e238c2ed8a2b1a6e2bac79b8a9b11d1068e38f87491ed61a1c1cf836f11c623a43c28a2b0e7602f61db91a8810b0e344f3407b87ae0cb4194867c806303c406f8031195a314c6618d37197e01ec64c85db06b628ac93a8cd90d763cdc0b58ba724121cec10d867a80f716ac0c285c707760efc90483c1002e007c8308c7d1aae142c39c8a890bea16f46be8d4d09161c6c040403181be021455c8031166a08a465b882d032e068c2c08db71b220e145cf8d371aa6103c03d82bb232602f20d1c0df010a2ae40188b35045232dc41681a31b223052229c73b23510b3e1ae872b0df90216416803101be120c2da8a6315962ac42ed84ff06b616a454586bb0d862a942e98cd924ea1a8c563873914ea05ac44c83bb077e1e1490480850b560f3c79b821b01021a0c22982ce8b6b037c4168031090616d45a38ca30d460e1493a8925176205ac1dd81310782430a2dac0df105a00c42418d37101216d43638c0b18460d6c93a8a2b0e761aec0b58f370cf6086c90445b581be20b40188483101234dc0cb85e102d605f493a8b2b10c608a43c78d53081e01ec15d80bd95560ee203dc2290b6a40ec76d82e50d3a02f403d87a30fe9178606f8031090616ac1df878524123cdc2f0480989fe36441148b2a8d8f218c46988ba8bc318841df82bb0d4e1aec1dd83c120c2086c00b8d370ba602042f083cf059e20242ed87790e3a1bd44a091eb0d8e4732404cc9f230e31aa363c4530d0517861df82bb0776347c43181cf0bb606dc404807320762b8a241c0df0062171c0c2915107760f042418b47070a41845d88131190d120e0c283bf2412086c00b8f3705760eec19283c101be20b42e381a30ffa4a042eb8a8901de497490b90610d761b0c241840b0ef21bcc29144839806308c39e867a8347037c01885ab030a0eec1df82bb2412005c10d8f3707821e142e391510102068c1e782cf09063eec5ab88490bae1fa4268925d24061b0c7ab8c828347171c0c280df1a3e499c54485bb21a6068c3c1403181be00c465b8ab9105a250c649858106de087c3c2816b17922a8c2718cb88bbf14343169152881b1afc3498820806320b40188f6b01be250c2068ca325722492206c0df0eae34dc8538f6b0e36242464f856903d20e6c3048a2f0bba31ac1b78f690f7e0ba62868d428063037c54f80311562486c53a403181be20b454f803117622e54310893b0d761b0c2d49275175a2e240b58739105d00c62068a9f032e2a9c1dd83b902d60aec39583c717a21de41b7927500e217842ef821f1082457417482e51aa6364436380bd00623712553ca9f07820dbc3c2816b02fa0f5c19683290e5649d46c18779193e177433e844f18d52a7e0c285c7077e347c15d8a890b7611b454f8bd117612a7e5e8840c905b037c6258a9f162220b462083850b522dec61b8393026223ba416c0df18962a7c588818518ba0e145bd83bf241234dc15d8f370436316492e873b10592a7e62e8943188216a461b8a2b1a6e0aec79b8c5924ba2a6e35d847694e729cc541c395165929ce0788f6b14d70e7c4854a69871a26fe1ca8ada93670e545844955a39e2cd2498c6911041241e1ca915a91ab019c23548bba0b62c02431d19b165520be38d8d7d077e1c4479b867a904336dc36f82dd24b910361c5840c833f082c183819e8cb30e341cf8f6b116d16361148aa48b0332dc6498ab911a6305223ec56b0aba23ca0d6c39f1175053e2b688e082430e7c45b40df81be03c40908ca9035a30340a7847d1916255441e8caa829f048406f80f1029e2e5a0d6c0df01e2048491f8c8b029e2e5c0d68c430242037c0788585165a1cdc1c98f5d0b1a242a0d6c0df01e2048439b84fb035a2cb432c83931eba160448546598242037c078886318d906b639b81ac829f048406f80f1029e3d2c1c5890a829f0e14596412181be048455a814f166208a432c88d518220e145cd8821188e17444178c172452101c30e863e90c7218c482c3c122f92086647838517361cdc27d840b104214744988cb491ab196406f8121156a053c59887570ba64a8c4108cb4905f037c090814f166219646478c710e52178c1c28c249043323c114838517363b6c15d83b9078245f463883930262243a32cc47d01be04842e38185156a053c59882290eae4a8c65a833b077e143e15d82e4829f048406f8f4b121e143c608847d191e053c6238659120e31c40b58fc0829f13ec20581eb029e148a287c5850242037c3ab85d32546250c6478cb5156a3d2c4878c4709f642fc7b480ef02aa147a23bc44f0cf904863a88120835b3da44df8f5c8243143c09080df035a208439b8863078234dc23b917d153a2c545fd822912aa36446398ccf185911de5908aa7180a20bc64682291b2211dc2c48c389043037c09081ad0a1e208446a838516c2409c5bf482196422b645398b148a1f037c0d681210ba6208484e850e8b57006c91e450f8eae4a8c310850f14b22a9c54e888f14d9143e535850f0b55223e3949196904306b409086211042037c5538a8f153a178c534872922cd208644780df024206b42e992b11041) (ReplayFast.packedGroup 6 0x142c5af4c79865609d2638c7750ef61c9c1e28be698d30e549074c678bba31aa609d0fd182531865f586c317cd313e0bf81ed0369311e39e90f2969f1ddc5a78774987b17447758021020614d261cc5cd19f12d3e8ae83c516a2176c5a74c338ef6359464f85db196530ae1c28b58984b04241ba4b4d878a2d325f7d15d17de1dda60bc3db07ba3922609cc2d0bc630e247fd29911fe178c4794a178bba176c50b4c1198220f6c1f08e5498233a7c1ee8e4a950f2a1c7da9262981b3ed41ce886a981330241c4838b11013026463839b13ed30161cf838d073a21b2600ca1507222c425ffc3c717df0f145ac4bd782fe16f25c7cd5b054a0a841478dea939b4a944e6838b10d52dbe073871290931c7c4244b69815a02c40ff49ff8ba627fa5afc5c70b6d2d760ff81b296130f148584b0580fe06da57ac5130b712aee55a922f23312ade5a4833d13c12ad61ca927091d723ac2ae856b11f12abe2b288ec955b304c58148eb986615944754aab8e7219ea553c8030aad2a8e343869116812a7e3a0839f20c529ce15d8a72953706142de4a8d8e4e320a543cfb5116129ce23686aa945702ac05483d693f32b1c1148b4289e708a411389ca89bf137c27949d589f613e46344949889e15dc2354943863e0f5a4a0c73b0cf524ee1ca8b0e92630d6c1b749018d721daa478c5eb1aad238e56682291691234e1c98b10910f05f454448498e521cac5c4482d8e6603c23fec4e10061164e3bf85931e7d178639b80f08b570d8c00940f18efe344a06fc4fb0a0230da035c4e909b202d2018c06b01e200c406f8a73195916062e8853489ff178c416417392161594636403181e2037c035803119862aec2c280f101be01ac0188cc3189e05cc64b921d157505ce018806b01e2037c6618943157502062b085e0806316ac018806b01e202043fe8f4702e616042b689010fe213fc46b41738b0a02062d5803100d603c40408173109216042b3856d0262239a2c0c3950b022c8a424c395241905ce7b581730ace15b4473417397d20e7c2ed890081031d5c0c2850b02e6020490483bf0e7a1c6c6bf45ab806201ac07885ab072a221c2b08b168b5716142d545e18ada23d22d5c03100d603c440885ab22ea2fa22d5c1850b560eec1e783cd078249a427b83bf0b8e03c4035803110224a3c28f80ef036a25240ef85e11091221e58b882f8bba2fa22d5c03100d603c4534858501e201ac0188a6901e201ac0188943071a16aa408d0a30beb158461745ab96e648745c6403180d6037c07880310e321d5c2d587fd1932176c27f882d183a31f469b8cd90a0632fc4088ba6829f042c6e140bd811a06da035c0bd00d6037c855814f017a01ac06f85f5105e3d1c43ac3931225210e39c8713108318b480a482f81be01ac2fa87fd192602f463a850124263bec60a839323ea244a416c50122fa0f0489185a4904318bc133867e8beb00c40a7c395017b17d403580bd0ffa053c1cf88a71e8e47d4928481199ce46ec404d21900411ff638c8505030a23c46be873d02e517d62c280bd80d602f4598814f073e210a05ec06b0bea2964583814f0ffa157458a80bd010302040b947fd8bea01ac52c8b07029e491c89887fd017b2c8446980bd15ee138c59947fd80d617d40a7871f17ae275c0c2878524121fd613286a28beb17d40a7806b0b561d5c1b78f6b043e0e743fa8db70ffa1c6c34388110ad6202448648118e363114404c5df06b51ff623e8c2d0aca23923faca0b0f4715ac43b45f5829e1c7c035836f1ed23dac3a48bd70d0e0e7c1c6890d10ee22f420787be8b6b101c7984453883a14e20a7c06b01be2cd42c2803080d716d403540bd8d7e24c2035c06b0b3202f40a785f50ac215b42298daf16363d1c4564453817a17d42b6855900d6053c06f84530ba21e8c7a385030a661fc42038497113d1e8e2b09253249247d4203849715e5114e05e85f50ace01ac0a780df08a61c7c2ed8a2b1e6e296c3ba8a9b16151e3e1cf88828beb01ac05e85818bb62fa2229c56120a62c0a035c4530b0201ac0a780bd072a140c39e87191afa06147a38a868b03114c03580bd029e02041ca8580810316ac0c2850b1aae171c1dd92090b7a17dc2fa83cd002e007c245808101691b1e2b0856715191a8e03382b488a7114c2dac3950179114e03580bd029e114c2c0c9d5164d114e05e814f030a0efc15d83bb0782171c7b685d7110e4302035c0bd029e160405e814f08a601aa2c0c90702e706142c08d5680d702f40a7890701be1d5c0c285c724d20eec1df8d1f0e0a2a240e785bb0ffa06dc03584a702e5114e4788906817b00c42da850308a61c64351873d1afa02f451546a3806216d47a380df029e196691c915e8bc3175c30445b588a6166401885d101be053c2da85db14560aec2f0816b2476169411484f70dee452a2f0c3bb078245f43bc8aa50dea25022dac5a9163d114e018871901be053c2da84530a7a140c39e8d7d030a2cac1c989f888a716d406f85e1030a31ac2ee872919461de452d83c108a6327a2f0c03101be0eec47883c120c231aa2dac14f01be16d401880df1a3e2a2440888628b6b061443145818bee347a0d6d2231655053e2c28031035a053a241c57110750d6e117823f004106b62b3871f0e9206b434386951ed6250c90e835b06de3da43df840f073e))) (q (q (ReplayFast.packedGroup 6 0x1a9a3f7c0450236062c1dd47a989aa4b823d3c6b30c9110ee251803f1a2d0ce62e8853882ab0de40aa4315864e46aa168cc831242157c62c4155862a098204fc0d102b6015407182a9013e076c3d58802813f034401d815b08be11a402a82a900ae11945f1809f1ad60f841ee8ea081771c2c1c1409f81c6027c09f8f590176305c3a3815511fa0f8460883dd0a7e3a6a05dc0e3013e04fc7ac837704fa0b4419c821300420f9420780bb1c7e396472d8e530cb612f418a87a68177304421d87470a7e320c32d80ba85a3038c09f8f59206610ec6088c170e8e14fc168443b9c8e0f6c72842d191fa0e4c58f823907762a945e782bd190d027e071853d0ea21ea47dd813b015e06f46088e6f05a210ec6b5809f067339041ed8e42813f09f432c82390776027c05dce3b07b638f204fc30f013e38b47278e451ca639443a380bb0cb60ce4563409f86f211e43e387e7013e38c43f78e2e813f0de41d4809f182d35ae72683db1cad10ee16887a90ea214f413e8e350cb20d6c1f2843b1c6e3a047388e871cea39fc7468311018602ea21dce3908760f7475b443b897a10ec3f28da91f4239cc74b8e93018635aa739c04f061e11e47fb837901863a8271cc06f00da38e271ac7a91c690b4610980210a1a3f6c11c83bb05a139be39c88212546008271ac53d0cb20d6c11782390776143416885570e7238d41ee8e6f1d6a3a7425e8ffa9cdf1d1c0aa892107c2196c74d4e3587ba39ec73c8e731c6a39bc73e80c3060e02ea5f1c0e302ce1ea40ac4413897e2f8a05cc02b07d2125420980b900b53b2613682b09d13173c29d4e838d223e42714ce291d123b243318ed29c5338a474186531d1538a632d86551d9538967068e25033638a23d2ce071bfe382425f820507ce1e92521ca3b25ca28fc5258685148928ee9738a43147a1a2c51d4a438d0e1a4452152e78d1e1a5434b8cbca5cb4b94662868d197d4b96344869319954b8e151906ca5c30cb436952df8b32063a1b8c19106e140a62c19028a5bb03ac0a152018986480296dc46d0b6d4b661b083aea5af075c0c652d58076094c12692d38d6a1912968c8a70bba228a338c0cd0ce13c0e0ed8f02a59f0bdc177821c8647059c00a904c842f085c1918272a59b038c822813aa46f48dc0e681b4a06703a48194f2980723ca20ffc0cd03fd4b2e26583fb08a94b2632a8fe30f8e1d2c34c52c7977210f4005c00b00220fc2962c1e903ce216a961c0e3027d4b061958278a57f0e341ca8ad0a57b04441ba52bb889a201a95ac1db1ecd4ace0248254a55b0084954c0fd1ed14a9e22d82b2a54718b4228867e99df13e4677529b8d224a663a486f10c794a3e088858b0a6d49fe3568241213617ec323837507f2011c07e8020a4f31c442dc85bd080648526a1c71b1a8549c67758532a4db3b8c15852679e3e49b2931c04922e5497e1dd80e90041496e5d683851685494e165803080270fa401a80128fdf12f43f7504181a207748205251864602d2924c4b707d610ea80dc5c320354916060805a99af174466b523f82e241e20a7c5d1029d48f62c58d0ca47710a436252238b16488a91cc2bb05f948be0458302a44710a45e9521788523dca907c3271afe3fa2906c67518f1481e7b4825293ff021c4ff4a9b8b8e2a6a8f9c6b5223520a6359882895eb171c57a481d8d6a20725e9c5c317a5056607181588b271cdc2c94d5f803e357a3d2c6630f4a35ea8ecc03b1eb5473e8558030a39b0d2c11c82b8a38f191484d8f1aa357035481e51a1873e230a8cdc5872051466619d83e2a32f08e41b7519381ea147a8c0c51f0a3a0da420391810df9461e2ed8f50a2db02bc05886d2818b031404644218c5210843224c17982e3a741f08e52a2cf30648984a798b8e29e232cca9f0cb1457e69c81b2951b1c7c546515b8ce61c4a8a9c3c5116545460ee83d494f32d7c2de8a7903ae02d28a5c73b0cfd36f62e88dbd0041440636682d8a1fb072c0ca4c67a426319c64950f39a8e0082869c62b2101431601081810775430e2868404a1831cf494d4c0d86020c0c1a282d8950f2a1c1ca8c0ca17f0eec0e78d1ea173471c58043b1857a0ec285bc2bd05c9095e208825706f542ae3ab8c38a14f042c78c50838e7243ca840c6ad0c8d41ee0c0810103713e7e3aa8f9ea0eb0f141d750639b2649842dd505b821207fa57ac18315e9415e18d82d49f3f142c7cf503b8ed641d40db503383a604f280ac0490c89400e057907a938f3e1418f835084af095c4e382df07d93f0610982d69f77074c074813a976b006c5da4813836e06ec40980e52066011c8b9800c9943328453142c58d420b12409c01f00361d540ca881301623ed685c800c9ec70e0c7b0c1d902791db638b8f9f0e2e311c3b64f55948a0e445a14a8d8e522a327a5c51501ce3da2798c7091ed63da42ab81db020204ea74fc32904e9395692f85bc9c970cb436b4e499ed61eaa6a3c5c70a26060c6a38dc5a42a16f26a3c5c70b72060c01040df81be351c6204dc382fe16e25ddc3c5177536f661e8103030206d40b09244993f327c77f4daf900e0e0a6adc3c72189344e58f8cfd8722288a67cc39522d9339e1e28bc6999f03ac3894cb5878a360a650caef057a2d1a64fc1011ed1326e32386290c560dd4647c10100411ef602187bc8a9b15342a48712990b) (ReplayFast.packedGroup 6 0x383457282ad1c061d1c34e87f31f92055412e8261001238123ecce111bfe1954102827d0db6380c1568dfd25ee3f8c3e3874b0fb211a470647d98e8e1a6a102cdff1c2203343ec8e13040a380c0af805700d237f401e828508be1e92102c15f040a382470886db0516357422d8ae59bfa4bdc96447d99bfe2b9470182051c12134c20ac0cd0fb202d419687ea840b057c708828b08d238342328e0707ce196c18480cd00d235740118dfd25ee081420a4ae586420334376835889fb46ac70986db09f91f660e787ea8f8b196c32a8e090f8a384a130c0c31bf60a1c04c80b71d9a098470083791c0a3e3c02c84c51c261b2470447d387be37ea33ac1c10c1f0df4702460181a237620a9c0b701aa034422e8dfb1bb23834708815325c50c5697a860084b70f747024063825a05141bb84b51d9e37643078063062a382425f825b1c2639d46ff431582623b3c30780631bb2026c25a812d028a0ddc18a92cb0fb2382c7038e110976429405a82a51c261e5419583271f9237fc23c8e00862b3b3c30781691bb2026c096814506ee0c5470984bb0982382c70790fb15ca09c46ff43158c9e0c5433a8e011bfe098c14687d28c1f12d4098812d08ba382425e860f1c1d43ee029932b21f63822995c12d028a0ddc9968e052622035412d50fb86ee051409890fb1c1e12d4096845d265605a287dc09b014a130425e8e131c124b2c22f864f0cea115c6ec8dff1c22381c14890a5057e0982187c309061e380c87d8e008c1f183c2ff532d826204b425a84bd097e383c70987e90bfe183c0314ecf82be4c44702845f1c1212fc767832d1c25018e06a806302d1096e04d80a5096a12fc70980b5064e0c847008e0304160a243e9825aa6230f746fd4d498f6e3522900c65b1c2141060148b549f7338046fe8e0305f60b7414b89c29e5f37ec1f08e029d9f12f48208e0e8fd70f6c70244fd8ca64bdc69d84fd0d311e2e1f5878b0fd636a469d4d11899619f241fc06f1d9d1b2670886db0e9a198c25f84691c1a1d1c34e87f31f723f24364474d85163842364c43d002235ea2d9c4a1240106f604b865505163b343e3874d0d921a8470581bd1e55016e22f8e0880131b6c32a828b0612080c00480050416380419282d305b20b6c1db83411bf21f543cc805b1bb220fc70784c1038e16ca41fc32520811b2636484bf09823824707883f041638041928ae5264520fe36d865505160c2412e883f0f8e1d2c34e8fc90f2a1f761cf92e285ab1b6c32a828b0b6601bc03680091c0237e43ee83b7064a0b6c16a45b38612013c1f88d110406082c16d8f2f1c01000632a8001262106f60de932d01aa37ec0df81c30b654cb62658655051635347008ecd1f921e548d784a11c0e2b0c41fc45f1bb116ce70785b31bf100060008009107d4cae30885fea653025c2a99033028a057c8368dd8a64f0f7c70253258fca1e7469d800700b54c8e1f08dfaa6430a3c708531f80fe06ea98ec36f1ed24ba6022811c98670e7c48a489f913e0e4c1cf8b0097831ddc38f8c32927b15ac2b68c42926f1ac41a592e891130f145e046d1878e0f145a9427984f21b4415c485590aa222449e80f7126d222607980f514a52156444885501f2220a6e1c5c71b85227e46f8395113d4836269920d0cea007c22a531ba04232fa98cc55b18014c3e1a58a87157604b49875317872a276298ac04702454c4e1ca89daa6230c5c14890d6a61f137466f4e6599061a5450e4ded85061aa26f0c18907750a6614c8e65054a378214cc299053637b2986c3bf03aa0ee2985c1f10c35378e430898701ee254a496c92d1bc5398e1e283c716a124b60f481e11259378e43b81e710a509fe13f930d1cc64c2c13f930d1cc6378a986c27f052e0a741428deaa6170a2c6f0530983ce3dba983c4570c891e9e21287a6a60b1ab42148648a60701dc07c81a6a30313e48c04e2588524a4a0ccc1991c494c062149008a5ff17242c18d02a5fb1d045434efd8d6e3bf297dc3c50eed4be613682b69cc70a44151829d1cc54bde6fe86391c0d4bd62ff92f38b8216f2978c50b091133de3598cf69e7b13dc37b8f3d06714bbe3588d1a9ffb173c2178ffd10514bb618090dd06054b5e00e851116ae4b5c2db52eb859a0ee285ec6b5086a42f2064c3010192022a974c23905f94b9e2bf8ce2a5cb102c7c84ffb9ff62c4280cc39f072a22a267ec39519f93fee2058b009da7425c33d4ab393ae2cb41128a5893832704559822314613b2e11389349d6f3a5c5a1409d813a0172750c46b1d3b032c255908e9b5b115c6d64e9b872a2c524b6c38d12d93a5e30f863a9d2731142b688e89d1b159c2b5890c9d0f263407b89589d03159c2b589109cff04ec00d827a9cf70d1c13482b69cf315ac47a4e75865602d2739c6cd235539c61c88b3c9b3313b4521472f86be366212cc72f04b1396e35e86dc9cb31c641c181d9199e3e8c09e4e57a03216da727c2cd077d391e1ca88a69c8b00fc0484e418d6a091c7484e3f847a38f635a86469c77173c21785329513311c010428383ae2a2213fc28304fe3792141ce3b05120a0c7334e3b9cca0a5473a4ae994ba2ba415e8b3e9c731da40db4e378e321d542e1876a9c6b1da417f4e318ba249c2062c037018938be0208d169c5b3ed41fa800c9ad736e42e4856f17c7011c29948038d7e)) (q (ReplayFast.packedGroup 6 0x3bc480284f11af100be0748df9037e18046ff81e51c2642143008dff009e03a46fc806d014a110400880b5016e03843d9807d1c1600bc0a98e0501b200743d0837709fa0f620d9c1e51c2600bc2208011016a02dc3008dff01d237e40528663097e06cc6fd81bf258d06ce05b80090826376203ec1e51c2612ec2208011016a02dc0a98e050c0237fc02780e91bf201b405280d90366382403e81370aa60f6470783a3038e3edc7e6407d836638240f28e13097611b40178441002202d405b81531c0a18046ff80e91bf203ac05280d9003a1154327807d062a383a0d9c1e51c2618046ff8663036507962208011016a054c70280eb003a33b46758e4b0da6193c3358e090366382c275848a836700bc2208011016a02dc3008dff01d237e405284b7258e06fc6fd80090f22376203ec04f00da071c3d080e106ee1ecc1ec83a31f9900be00886011bfe35c470840118c0237fc99086011bfe00bc0088e01096a013c0748df900da02940d98e0909a2132c2698e0f1c16384c0e3859f0e9e1a843d7879500fa0fa20d9c6011bfe00bc0088e01041612d402780e91bf201b405280d90366384c26a84cf1c1e382c0e380e11fee0fc43d98da90cbe19947e69249075615020d9c20b096a03a46fc80a51af6198c3e3883f0fce071c23f8e0f07d61334705402f8c0237fc0748df901d6110487d8e13098a131c2618e091c1e122470586630b3e00bc6ec80c1017e380c6fd8ae51c1a14fc6ae8c650256136c827402f9bf2130c70584c71c1e167c2628e13001206cc33e80091bf637fc2628e090cc626640f284db1919004625a86011bfe03a46fc80a50022071c0df8e0f1bf6135426880091c2638246ec86630ff1004625a80ad0c0237fc02780e91bf201b405280e10f5a3fdc3d98fa11b5212f4709802f09961334704866308fe00446bd827d0e9a380c00d82d905a60bb41ba86a906b111fe25a843c805f03a46fc806d014a12d43008dff009e03843d984bd1c263fdc6d480d90036382c16c83a31f9a383c2688e090cc600ba1f4c4b508fe0fac1f48e091c0e116c22c8dd91c224134148906c897b036400d84d5099e383c7f68e0a82a703a46fc80d900360f043e781530f661e6c26a84cf097a383a3cdc1530f661f3c87d80e91bf20f043008dff01d6006c6768ceb0f36193c3358e091c2235c47f49203838a029406c801d075220fc8d5c17b096e456e2cc84911c1535c6220828b0522380c0138dd88f371b5c3e744bd9c163f341d48fe8861735c418543198aa60c2a0a9c7cf0f3603a46fc81c500da02943008dff009e43ec0708441096a02d40a98e0f01aa05b418c4153897a382406b81531c0543ee22080b720791f3e2208e130f9e02dc87d80b49fd33fa470047738aa61dca842c6551c213c7e26084bf0976383c7048e0b0aa64b2a3e7ce1301d237e40e283c10c0237fc027806d014a036400e801b1fd2380410583a90f9e0b243508e0b210a03843d9817b0b323c7c3b95085803a110425a900509151f3e03680a501b21f3c80887b3210a05ec25f84bb0b3238247958e0a83f307e46fd46018c020df4702915b1c2611048d59310a2b7110487d80b51e5f035406b8f2ea1f7131c3b9c7731c1d1806075801b19da33ac13d86011c121e2e33786770e2518066758ced01d6006c13d90fb1c26193c0748df90f161802852c4c71c1d1e2e25f80d90036130c2638e0b1c1e38441f5859f087a1e2c3f08e011f8e3fb67e683a305b1180622080b50c02110405a80b719d633b4075801b04f643ec70984bf04e609f432780e91bf201b40528dc9088202d40df838181aa37ea052d0a508820294709830d1c060be470840a58036429418280a504f633b467580e901d60e041be8e05241e3fb2188c0e906fa0eea052d15b09a638242678e0b07d6135470790a5014a03646768ceb0c9e10f43f08fc706220e8c7e690fb01da37e2188d0a5060a006c16c8e0106223f94702515b860a42946768ceb01d61b5c87dc66d22b542966ff830f862e384c22084c9061d35c62678d70a09b055c7065041a406486280fc1791c113fb61888e009d9f0a249224e7589a6110419080269b130c8481e4d5d8d7610e433e4c798f8e3f243f38795087a001c02e4ae582c2407a162c31305891fe6146879080030a4418b80008fb307641dd47c59afe0b6227ec49107461fe2061c0c3018237ec0048dd8888307640e6825b1bf5105625f845d1c110c6618c8dfa8647115c703431987be380a0dec0b51a9a0ca418f8e011bfe380c037820b0f8a03040de8fec813b194c04e84408617134c22a42f985f238141918e0101320c1406b909702f213242618e091c26382c32982611bb20df410b87b904fa41046fe42618556098410b42f986160c6417c4323860e0c4c17cce031c26035c264909684c300246fd837d04b508160049322819b382c017c3eb08790026004802f055203340e6815f02820dd43a88658819b1194004802f04d2117c70480cd1c220aa41558e031c0e0f9c0e684fc805f0c8c70880cd08d238343a3845f1c121194004802f25ee41341c080171eba28fc9498c79148a194c70940cd8012384413e829b054237f4701803b0422361c6c4920705f211947b9400980121324066820506421054701420589920252004c4651c2237fc7098655062e081413e87d908d2) (ReplayFast.packedGroup 6 0x3b3a015c02906f237fa014c029012e0012014c005001237642208fe71c1600ac704829f005100ae2208176805338441f58005018600246ec8441016a132470986530db64c9469d87010fce1a743cf87dc800b380c0028e1080470c6c7fa4005888200140148dff004613147048653005e384a014c0050882195432d8e131c120c8402f400580123764152807d1c2600246ec8441000a00a46ff867d009e437405a8e01028e0c7c7668e051f921e540284029800a01f470980091bb200442209097096a113470484c3098e0be47058e0f07d634ec3f3879f00561ee46fe802900ba051409d402b801237641f58d3b0fce1e7c038831d088233b4675873b04da014c0158dc900ba02fc0a281f8800b110402d8dff00460c746c38dfd000a026c80f400580123764008844119da33ac00281451cfe04f40ab837d0e7a38347028549014a086413a409b801237640148b550986382a02dc07d1c2600246ec8441062e013c86e80b51c02051c18f8ecd1c0a3f243ca805b1c1212fc3c8405b80123764028d06d028a0382027c3170012376422080b3096a013c3c8901e809f00246ec80110882036400287e5028a3e843f6813a805700246ec801119da33ac01580291c0e37f4013c2111a91002606880271c261104004802f1c0500260138e13088240f40138e13001202746fd40279c22009c329805a804f384422f8465009e37fc0138dfd050a1e92013c45f1c1212fc708802708ca381c1f3843d0fca3e840278dff01a211043648e0300a238041478ecc80a3437418d82ed09ba0d52027c09b071e117c70484bf004e119470383e7087a1f9c0688051001237ec2208d8d1c020c4c06686750f5e030c7019097063a361c26e8275009e20741aa40cd804e36347008e11205a3e2470182fb1bfa0a5c16e89c48137117c35d8011088219f404d803b04220084316900681371aec22f867d1c1212fc708802708ca381c1f3843d1b52034402880091bf611046fe9293009e098410b92511c06137406186db052e203c33a830d1fed013e708802708ca4bdc6fe845f1c1212fc70383e7087a1f8480880d1088238047dc8207212e0c7426184dd1c160d5416d82c4804f117c1028e03088200246fd804f004e0c7c12d404f9c1209f41028e03055a37f41558dff08823844027802f1c2619547f187c70fce026c26180cc809f081470182ab1bfe0c3c7088441040a380c0a98027096a0aac6ff827d001237ec0278e131cea13547048e0f0cb6070c963404f9c2211041028e0302a6009c25a82ab1bfe013c1568dfd04fa00246fd86551fc6408c0aa8ff7038642920aace111bfe195435d8071071e34447054153840a380c1558dff04fa38440048dfb060a0c8418f831b1c2638147008655038220fc25f805a813b0cb49934099864e19f2029c1c90c1d008e2208fce800b02fc6fd80530186380c04d8099016e11040a38d8902f205b406c8e131c12383c3f286531f421c040a981551c1a0a943a3809d0d36008c00280290c6609746fe8dff04220a9c9034155817e37ec2208ae482a70044220853d0a7e04f40b08e0c828f37640618e03013600442208321063a0c6c7098dff1c0219541488ecd0f8e1f9c0a38e091ae6433c63c41479bb2030c701831d1bfe0a441908e130caa0c6c7008ecd1f921e5418f8e0501c2051402e802b0645038600884410ee604f2052cdd9017e37ec0528dff0186380c04d80b704fa11046c48e130caa05547e4879515ca38340ab805d18f200ac1918e0881b3110405b80c31c0636247098179016a38242618d3b07d6382a052c0c31c0602dc13e8441063a0a9c15590971b1205e46fe8dd90986384c7048029017e382c6fd83eb1a761f9c3cf805d02ae2b94706407d888200ba036c31f1e8100be06b8d8880172ee400584428023029406c801d01d237e40368011005e01f47098321065a0c9c1958e031c0a38046ff80c30752013c07081471c120c64707830b1c163f3425c8fb6828f004403e8e130642380c1958dff050e0cb470283271c021ffc008807d1c260cac6ff804f01d237e41968e05064e38041d483211c06030c01780b300da029406c801d0f82408c7e391ab1fed0386008807d1c260cac6ff83271c02082c1908e0301860cb470280b301d237e407580a519da33ac327866b1c1238441459203028e097203ec01100fa380c18f831b063a38147008dff01c21f040a9864f06f2098a0a9c0e10f82004403e8e03063a37fc18f8e05063638040a98e0906f21e1a0a9c01100fa380c18f8e05016600743b9845481c303a46fc801100fa380c18f8e05063638041d4831d1bfe082c01780b3014a036400e90111f8e0b240bd86a122b501f6008807d1bfe025e19487ea80fb1d34017801101d237e403680a500fa383c2609085018620fc700832520163812000c0011c2101f603e8415097e3c7c7068e090c9e115c22f8e071bb2384436d8ac30f3a1c044b9407d818600bc03e8e05012e376400487d2812f00bc0748df900da029400880b3003a025c70486632015025e2a984550c9e435a03ec0c305aa3842017c011016602ac0748df9014a025c05181c7037e07147078dfb1c0a1fa40048d630652384c6ec8e031bfe0a2401784131c1100be22081bd1c2100462208011016a0e040d98e0903ca384c2208011016a00bc2608e0f0aa6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x543c9474d980a3022375c5c7189d1b9e35a91e88d93093c12982131c691a6e48388628ceb01147ad45cb8236047c0238bd28b4f045408188408a9727f43cb447f8aba3a1223ec47f168e152c598847d0bba19d458d447d88fe2d1c23e87470b9511f623f8b470a962cc423e8b1b0ac2169a23ec47d0b4d19d61c68adf073e04c4456447d88fe2d1c2a58b310ada11f2335d27b2019183e2e8810b0bef162c68144a589ee1c44252851c8b4f11fc7bd8b4688ff183c2a58b3108fe17743be8b450b4e18240f485f68ccb198c018447fa06222b423f859c8cc71adc54845a78b4e475458d45a78ab2152c5988563115a1ed42d3465f8ba23d2232ac7171b99183e3a88b1a8c031df481845a78b4e2d122fbc5a71159172e2a586071661169e2a58b31236e47f459f458f8a0a053a2abc10f085614da23ec47d1159152e04b8771168d11fe39b847e8a93187431d4097a29a025c58d847d871a04c456f4097871a2b7c3a08bf509da2d1404b85d7205e3d5c360847c8a83106429944fd821605a2275c59102d1134689b83ba898305c42d2441589aa1b4a04bc4150efe2d1c04b838d07b62b7c20a84ed168a025c19e89dd0efe2d1c260826d06620e7c7b844c1968a42c459f4097882a1dfc5a3838d15be2fd42768b4509820f045288b3f012e4612260c4150efe2d1c38f84ed168a0e3456f8bf50eee42c435d8b3f22722ce434886e2897f0f6c36f443d847a1e9a20ac43d168e10548a6443d8b1e10f2251c44f0e72140c2ab443d882a22b41cf8b4707163cfc39b8ade882b10542708afc882b10544ee838915be164c5fa4415882a10f458684a3097e2c6a251c587094512fe20a843d161a161c25d8b2709da2d142f184bf0b262d1c7b6911508fb0f0423e44bf8bc644d47b68f0f168d12ee5e985b319c110f62768b45082a164430d81df097646641f190b114be0cf459f89dd0c96002c5a38b39071a013c21e44bd8e663cfa20ac5c1164e12ec8be8b1b02622b7c1c68414897713b45a283c1226a164c5a3839d152a11f44ee44b98d6e462a25ac7171d1d128e09882c31b7111fe1c58ade88fb294459f447984620792221c44f08831ce468e84c9227d10f656f81311635071638c81c4882b15e45a34413946a0e7465b43f18eaa141489e87de861f0c3c77183b887d703e40d043e9a0e60e141ca8bb287cf0f9c66586c319990f9e35f86c119910f262e286b3090a107c25942c183b20df416043aba55a04347b443a98bee370a1c7c07705d50e060d8805e86f3109436243558d82026a193c5cf0a650c8e5da902a85870b0c30d431981c62a9a18bc35f06d90c560c29208861f0ca413d430d83aa0f5a185c10902d10c261c889ca860b0a4c6db42f9843e309216ecf6906de043405342d5802219ea105c55b237d081610582048593152c81941d78dd61b9c3b541939e9e04dc6ac418d831a064c0eb85b6858b005c00d811c857f044c08088408557378c15580f501f222aa155c8e901e62c2a063c0c7011d0a7e0db803f03690106022804103710a6615e92428523102c29140e781ce458a146c5c9022214d4283850906b60dd2145c20f1c960ee2144cd4310110a1e72b8d92850b03940c74281807e475a130c03f0115097628985111dfd096e8b3895484170a3c14c420585320a341408de483f3006c00a825083cb33942df41c98afe23520e3c6af0f02172a0e2c7811095070e64a8c9682ab044c0aa41c18d6208ec7ea41bfa38e426c6728f1b24e506f6205863a8367189c6e7417b8de6147a0bbc62d08a219e20b6c02101fa481a0b0c44f1fdd055e7c2880682ab09141ba40f781ea03dc4a7415382a603d407b895682a7262c0798b0e81c33f7c070856b0ada30b20a3ce8d1d2503867ef8c751fbe15a461b40d998ca177464640cd9dd23242061c0c3122623bc2ad88fc8187030c23e88e48187159c47040bf872e22ba052c0af04e9028e23a85a6813b1ea47ce409b8d0a1b7204bcb3f0d162d1203ec5031c7501be2ba883a80c70404682405f8e361daa02ec4231d11016e35a85a080a71c243858cfa80a31a5450c404f8aba46fa026c5d10a6a118c19c402b8e760e340158f6b073e22f2015c73b0e66459a014c24502320dd2008c7090705002e35a823d1d2100261e39152800f0c843768356800b128c41a8d1680033cbc00580071c1200140148dff061200246ec80c3009a110426280011c2202d41938e0100de00447fb8799009d004600080071c12131422080b5065a38141938e010012376400280291bfe0a240e481c5038200ac7078df91bf611e415f93288003384c0038e09098a002c00280291bfe00246ec8289018611040008e11037a0f24702400b800e38240048dd9000a00a46ff828900221104005813b027a0ddc2a98e0f098212e47098e0b1c223f9c1938e0108f23f243ca804f95860c8a005c0071c1200246ec8005005237fc14480c3002211040a280630286154c70784c10972384c7058e111fce4b8c02c83270f2a38144028e00800f0044220800b0146001c29e813d00c6050a005c0291bfe480400283090012376414480c30f21001e00584b7000e382a005c005005237fc18480091bb20a2406192010015001e2208fe7000a00a46ff83090012376414480c30826384c70883270cb6380476687c71f921f9c3ca843f000e) (q (ReplayFast.packedGroup 6 0xce42158423083243ca6a3cf89147724bc51d8d470d2e3dac7dcc39f10f1351e4978a3b1ed61a2c7b4836f0f7e103c6194cbd84da3d3c44a8d47002128ee51d90191f7204c41ca8b0d878a418458b4a3b8e823e74345892f1e5e4064136840f00ce0ad409488e1006126961ca8b16925f32f44978cab0d2e28c43458ca71eb62a0a497c747125e0e7c48c8b0d17d124be65e86970d1628ec49789a51eb63cfe1ca8950947732f479f8a3b1f7a0dbc7b480450e361d1c34b8757073e21e47a280fd141a0a2427b91029f7b1d047cec3951a5d3cfe79f91971ed203bc1b790990f093d6e1b7823f232e1c6c3ab873b04da1d3c498884110a2452a79fc68b1e5e29441e0901900ce4be4198921e997b1d1c65e86971eb63cfc8508a309eb73e742078f5b072a0e7c4a88d9710bd3d6e7ce8f5b19793ee61ca8ae69eb71d1c7db8f5b15053ede207826d0e76465c1c18f85149e07640fe83d51f620cb497c82b122ae40d4230835b0333038c0cc4f5b84da3d6c80c801100ce4be40ec8fb09f331cec33d8f9922953e7665e868b0e8e329c85089a4997b2f7c65e8a3d873a28f27ccc44d0da532f665e840f072a0e7c59d89191b2f019c7a08f4900f132f66608cbd0c461b0c6cb91971f11365e6608d97157d3e261ca8b3a9eff05c493a4f71999e3d8a7adc68b0e863cbc7a7839515ce2c5c1e2905e9e9f09b49464b0d82622c327a4c265045e0ad27a0c23f1ad11e367b4878d06dd3cfe4d48697125d3cbe1ca8b36865f09ac1974f298ed214ca78fc50d10853c3611f87851ed23b3e072811c9d9b1afc36e41dd830a211c6f181dd1a3d3a4e1e59186851b161c1464e8f81fa0dd245dc56f11753a36358834b05f93a2604385d3036d3a1e15e925c9cff1e0c34047998b9a07d43cc81b49ceb140c4214e71880e190230cc53906ea142428382450c310d261a183490169395e0558f0c9c9707340a04e3b8ba2343429a85091bb337640dc4e35880e33ea719c5d90c1507b60b481ed0285384e81992369c2309940104e0f80ee3862706c71b038d382e27c855d220538260b585ba9c0f1bc43a44e0588164034378863a9c0715ac8c94e018d6e021c1804dff843e37f615e8eda9bf70e5423e4df98aea34326f2c0fd1261378e0aa83b59a120ed41668c789bb343f40dd4dcf883a0c9a647c113191d034e069831b06b1250613789409b9b038c09e4dc9999e04f2683c5c31a0d370e04386b7060536a68948d289b131e04358805e9b0f187c342863a8fef011c3fb4d7b88b619fa6bcc6b3085e173c800484f8852162479f87610ec6213a67dc5d10a752a76384870b0b1233ea296c71916de14b433a4a8f8c56084432346c78d8e2a742ae8a8e9ae70074559cf690f7e0dba4e0c9c1156535c683382fc95fb449c57e8b209ad71acc7484d63877206526aec1d319220a126acc3dd1c99351e26492e09a870cd419e8acc9a77160c2e4853a9a233bac29c449f8816127a544d0c11511030e07080c299db32b46628cc31efe3262616cc2d071a0e245114c3f8aba1d22616c9e9073a2e22154c4650552084461f815b19da3da46164ced82b60aa4108803b1f1204a49038ce51ed24b52675c32b19c313243694c978f8214da64ad06705fd32463aa871318f3144c63c4c8d83ea17340da4c798a220082638cc71174e0e744f74c71871a0e2451f4c4f8ace284a495c92b07120e744b7492b92560e3449a4c3f80760aa43e44c2d8076094c31392d4981b3a7c6c683b8981315742b38a189773073c0fe4b558c5a0eaa5a3ca4b0676272a5a2c15b01c6411409e4b3f87c23aaa04ec09d00192ce62968f16896312c48474b31872a1faa593c92707262d2258dceed197232242ad8c5e961b32ac2ee8c7a955f15745574afd8bc62c5257ccacd21622b1a0a9c15310ca03e44574aeb95d62be4463855d11712be62af856b17112bae45b8b6d0aca2dea572cd1f07a12b7e4f689f70ace279a23dc47b21ea49224ccc6b51332207478d4ac3810e1adc6d14a919c761c444144a7984ca0ad252fc58b00b927f62c58d2293bb05c47e949cf847a0d2c9158e9d060526664cc8644938b007400c812290eb38cc43a499999ca0924324498b903a44424b9c17125b125568fd894681430f1405048e1845a08ec01048bb8a062112456c39f114103ce4568e8701ea03cc58848ad91de219c07c88b090eb2bbc1c988ce90c721d459a484b872a439a41fccb90ad2317a41ad16f1691207e7e8881f073e256240fc3931fa1204e7388a3e901f203c43f839313bd203e1c8839b115d20261ca89ce900b32cc52d8cb68fff0e5457c47f9a57e22ea3f6d08f05f51fae1cf88ae8fd342ec59d47e78fce27641c988788fcf0e6c1c888a88fbb40643ee47e1878a2f723eec91b07262cf23e9c18d0b791f3e1e590608f8f0e345c047c181fe043c01044bb8b8612ea3d8c48525ad07460e887b08ee7006c3b944b78eae204a23dc4b708f5155e2c585568f67046461f41778e7205da003c0d7000d114e2e7845284af3ef412b47af82b63ca2338c15b2599057e0af86708f5b1ce495147a58ae2207a3d0c5c319c11e6e2818d6a8f33074c7cc47958e0e1c34367867f09a61d5479592e100191e4e38687070cf61d5c7e5875509c612347f2800c8f232bac63847878a1629e23bfc6b118191dce00a8d468e9f) (ReplayFast.packedGroup 6 0xeaa3c5c4dd1ecd15162ee854480a3003c016834f026201443a084ed21de33fc634454589f2151228ac4490a2a1e2a028c4ed00a227f434a85f58bea310a4feca090ac2282a028d0a30aba159c028434f801e13746b98271069e4ad4007434f801e13741a7477f859a0bf21a8c77f10810d3e42d800f09e2138c4fe8741069e165c061802d0e76357c6b9827104de02d46d78351241a32f477a8c811772008277ac71b0e263da481b84729903006464043518e7619e48d784490e36003c3c9871304de09c41a7802d03a603ac28a80210b761dfc1a885e89b5f1c6c39d875715461c4c1dd8de101da145400c844919030fdc6404d739abe003c278873b0cf61b346d74d5f90b6003c27884e313fa1d041a78597005a18bc3168d5f0cde32f47b48c8f2639357e7e68010997b00540128c8180d211aa3bfc24506ea00fc3bf4aa3879a2a8a5f1c189079e0eea551c3cf01690d3e00784dd15460d3a5dccef526390d3e227867d0d9a0d3a551c271069d296600c8d5e947b3da4071931c93fb13b400749fb823240024cbc5cf083b10c429a8533083a1f02218c5cf0a0e3bac3e084310a7524163178904925f174438885a70a692416388862d0f8214d242ed0330775216e01692fc90b3323c7b446cb97c614d22f4c7690ec61bba2a1c6750a7100b6007802d032f2254366826d032e0d3e09c8f66805b003c276802c85ef0bdc450856516050bde2ae856b1145065e365844d0cf900b60cb82f7005a0e7c479402d8e8e0e540cb82f7069e00b439d826d248e3d6c7f683831eca3edc4cb90332036260a1a7cd73248d0bde3a38395032e0bdc1a791411eb63edc1cf885a869f35cc8a042f7832e0e54016873b04da17742b0839f15460bdc1a78f5b07063d947db903310b2406c42e434fa1da215a17bc26d1ae622842a188a4832f103c1ca802d001e09b40948a5100ce0f0473d92f9056a0cc41a5821f06b6065c17b85e9129e2c1c52c838f069e2bda2f4cf6d0bba24122a1c7550e763ef42d38e58869f1abc4fe84230b9e368a016c00f14a200b47ad81d91f620f5497c86cd08be455a016c00f005a09b41ca839f1146150c453402d8a2e103c1368067025239ec97c82b506960d3c10f835b14a20f040cb902b005a15645dc8168805b0e541a58331028a09b43a1892f14b2253c58a838f09f21de428f85e907c600b4175492f8a86241690f894c832f00c409683d4801f065c00789050d221a1c09889fa832f241434a8691032e2b24098800e832f32f4007c9050d0e1a440cb89fb120a1a440cb86870e82290c0078a3d18ae0a3449744fd83ea13f251ec9050d0e1a440cb8c8109f215740078741237a13847924197832e24143488a3d0d2a2b2251ec741032e241434886951442003c1ca8d2f147a3d145094a3d9ed204b408680fd108228f48a58c9d8872151a0cbc39f032e0e54136873b120a1a447ea88ae95471cec7f641979fa2003e48286870d22065c00789fb873e247a4abc399123d003e48286870d22065c6588741148632044ab89af00ce15840f3839515463d047a4860913f6175c2ec8c57193a162c77585c32036003c2db49fb8d0e1a447058c8092af3dac497c3951545065e48286950d2227ec564892f120a1a444fd8957032e0e543f58f5b1f6d32ae1cc88ec93f7241434a86910e8232ac51b8a211f7227ec5094fb98e820e546978c0f1a4932ae136840f00ce04a497c82b51a8e2384499c0d706ad24be48286950d2224bc49989050d2a1a446558ac9873e21fa2a1c4f90bba15842a18ac90021150e38f914b0872150a497c92f120a3ee4348839f10c93ee66b989050d222cc24abc95718e6159448849578ada158447d492f881e09b4482869100ce04a415a835b125e0e544ab492f920a1a4413680670252103c15a88e10062019c13682b50252103c1ad839516662bb486a8b1c920b24144978131123124be345892f186604c4482492f925e241409886970aee3ee420ac44f0e7a09b42078f4f112a208409b913b00421054030832108d6012415950078bd647ba51ec2711de124164828919120a24bc51e8741148631ec1ca8b3b051a382c6284a3d920a28f448c5001820a00827fac841229528f6482892f1fa228f2482c68b120a3fd463b4ff789f2464a7fac68b18661d1c3a08a43125e1a2c1ca8b37051a31347f2c4f922053d5e1cf885e9e3315942ae88e6920b1a5c497890514363f4451dc39f11e9289e094871b1e820a22482c69714763f947dc8f19120927ee1ca8f451a5d241634b8a27120a289c2f191371eae0eec1e289fa9fdb178c1c183c11ead3c6649786970e823c6450683951c1634ba78cc7550b221c642828f1917a648647f4c4190f813f964978fd11fbe40627f1c19b05cd3f7e136873b1fab3f341c14fd1881e09b4033812925f20ad44708d4709de0d5a6a3c73b1a8d3f360ec8fc7827a3e760718f689a8f0c7c19082d4947728ec6a389191ed63e226a3c68b18661a2c7b58f2e9477351c51d8a3c9a8f1a5c51d8fb919571d047b58f9c947735cc80c892f03ea09b439d859100ce05a497c810701f604b44208383229619ec1968178925f28ec4978cab0d2e28c43458ca71ae62a0a51dca3b1a8e24bc7b58919873e24627b0c26f229535ce39d8f6b1ed235cc1b7826d0f7e0e0c3d68f609f7b1c643aa85052432))) (q (ReplayFast.packedGroup 6 0x1fce315827500211f56098879f8e3e1d0467c90ef0a8a31a23b7cc450d1e282a3a5cc310d1e282234cc4f108ca118c0b48e5701290c8e0948ce480db1cec3a0800f0d5a3dcc945832308363bfc0368203180e04dc2cb845b818611cc1a0c0eb24ed0c8e97e806d801e1ab47b9841b251601b40abd2a91dfd01b600786270d5a2c8c036812913161d1c0ab4307977a15845df4157801e1ab47b9873b2516080c239815724ed0b7e39d86cd04e219ea0abc00f0d5a3dcc21684dd0c4e4a2c1268a8f12821b3401881570175080e22d82a91fdd01b600786ad0c4e01b405bc129131501b60078b23180e4a2c3568f73085a1374313873b09c61b643198f15049a421c1918203151e25047f786cd08b604b405a80b700d9097e4c7898280db051439d864f06ee0e0c0b4806d171e1a643f9876f0e963f243ea879f04be41b46f48ddb1bd60c1c16f83409647003c3568f730e7611647f7826f161b04a478d4ae781c6046c022895094d741a417f4a3b88421914388862b192d25463248647086a339248bcf9d19c9240e77f86290ed9239e324841f19ed01f62ba807c91af02b405881fc919b3cec5b748919e3239e4617488990be235c03b8890805b2224618856511d1003e00784ed0059232e3ab8e0c911315ac2ae88f690230f148be47bf855211aa295c0f90a3d0d3e2b6856111ed00b63df802d14d61efc0168811069e14ac541408f8b1634347f48bd2805b20443df8daf119636bc3df802d01020e7c47a91b310bd00b6408802d0e7a36bc3ab87190f7e0d3c2b88395229e465c1b78f69045e04146a48bd3226e1e12016cdaf005a1c843df808f111228ea465c3950b0a453a444c5dd0ef20e7c444408f9b5e20443df808f0ba2120c08b9018811f20446d787bf069e07ec3a38f5703ce0e548a791970ae21fc41cf88cb1122235c1e280771ca638647c2808e90231efc40888cd18860e545968e0b18d9204640887bf11ce1efc46688111476382c80c4889878a232a408c8890f7e23344088903185e245c7b589b2922f1774876898492071efc4818f6b072a2c5c27c906107820eec423816b1b2a2c8a481c7bf072a240c2ee8e0b21da2542481c34f0f7e003c58b80671cf6487463189031bc21e2a444c7bf119a20443df802d119a0e5439089171112417c61749178f7e245c7b58b0d15cd245e3df8917078a41848508990922f00b439087bf0a8a2f32466cdaf119a1efc1a78395122e406459bd1970061239e1cf88e6922f0e7c41788a892070f3c3c548d99216159c47348cd805a1efc098839f11960f146c18916905f04dc98e402d919a1efc016882f186523363df802d194e31341ca8b371ed203bc61981311a4a31da417cf451e5d1efe6d78687005a3bd43df8daf0d0e0d3c01688cd0e8e20ba449c419187920be1cf882f0ae21fc446c839511560dbc8cb8585047e224c0fd88610122079c70748cd828e23340a3839f0eae23a41ca88ab0e360dbc11f822f243a2a244818be90bae355c79d931c8f7f36bc343802d0f7e3bd61cf890c8f7f36bc3df8747005a1a1c77a8f25872a484277ac58521423bd23dfcdaf0d0e00b40a387bf0d0e00b4466c39f105f20bc47b47bf8d0e00b43df839f11d11efe343834f005a0e5490890a11dea3da41b780ef0f7e0e7c38f88cd078a2fa48c785250bae240c2058c85090a236277ac39f10c1370663c84889b5f003c6af834e9ae70e5458c4d5f80ce39ec2d3452b8b1613360888d9708323f621a7c02d069e14ac1ce8747005a0d3c6af8f691e8a04c40778a0d23821332645c5c10ed50d3e0168c8b005a1a1c34a8d5f1ed23d1409880ef141e33bc1a74d5f9abe3cbc34793169abf1a1c34a931299171a1c34a8c81873e21ea295c39f0a5524562b38a0e8cdf007c00c82508cdb0984181452b90f21a3c48a452793b60e6443d44cd94361a3c63b44bba306322a1d4d01b099a01621a7c7410d0e399216ac50b0751016628285c300a31f4c07285bc805b014416a8f4505aa014439d800f005a320408c810510822ee42768f02805b0b54028802d0e76003c1a784e309e2320408c8105022e0a0403488410976149c23580590cdd149e38c845d0a5619e438986ed04ad12ee08c81051082106422b8f6113f50d3e00780510e76138c26e834f0dd21b9425d866d0a4e2ee638c87550a0a1c4a293c719091a003438985270ed519b61a7866d002112ee007834f0d9a1e2c26e84e305aa014438c873b097612340068bb90e26141c64089fb04de3962640cf6905a92ee638c87110c5e18b44fd8537026610ac870434f85aa014439d834f04de320422e8bb89903003c39d805105aa0d3c137802d0cde2ee633c862d10b727ec7b4466f8e760d3c138878b04de1e4c22484570cde27ec5aa853b0052400c2f4434f8cf619f4388862f0c5a27ec5dc40db81b6095a16ac00f10b6014416a834f025a162c3c5873b04e20c7c33d85e912090b5642d800f19020b5265ec1711ded320636685a7825a1e2a16ac85b001e04b43c5827105a9013638885a700992ee684484570a6d2d5638c8eeb1a7d0b5639d82d4869f0f0438f8dc080a30d3c028800f0e3e13b42788cbd078232045dc8dc116a932f639d8383025a09c43c54b5584de1cec5aa867899033dac39d812903b201640fe90890cf619f4420845f021a05a25dcc26f0892) (q (ReplayFast.packedGroup 6 0x2dc05f81570406093435a875b25fe10a4949907d0871093690b800e8407189c2e485f7085220c4087845b1dd50596775843482af1724980800e817340fc2eb92da816f02dc036820302ae01b41018a47016f01b410180b7017e003c319836f1ed61644123824b0262240c35986431ed202441a9839d0d9e1f242938ec51d4e388c1f08e5d02ca11ac6fa92cb01723b42101c0b7017e01b4007873b115a080c3ad92770fe610e4137824d04ba0d042248f4a868309c481284db0da509363138717252606cc1ba87b719223c5a101c06d001e02fc05b8e91049608dc4c787f3115a0e8434b83410c4e191439d820304990e86007806d017e02dc748824b046e1fcc313864508361cec4c487171922101c4568e41123e087c15083a1193e225c46e838f10c9247e5168a13068207aa456c00f0e7602dc036836f046e092c481875b24ee4ab41fe88ac920702dc007836f049608dc094898e8fe71cec22790251fde136c4cd40b7873a02da293ca410d7e2f9205bc06d016e149a3e4c68f0d16283c2ae8a1c8d1f284c2ae8a208a8f09bc21cc6270e761c5c5de867a816f4bf4347800f016e190c0368951017e16442358439026233e42a38c6886830d04504856510e10d062ae856b17f502de05b92fc849b09342318472849b0d0400740b78d1e003c31380b71ee6012439d824d151e115c7f7468f801e4a4c748875b0c4e1cec036871708b6333c78d445b8e7609bc4a08f99065a0e0a05fc06d001e116c05f8429135e1fca0abc6970d1e0e8448f40bf817e055c01d87c90fe63da40ad81568fe701b422d8c4308b601b4293c395120502fe1b7806d08b61fcc05f8131188631b205fc0bf0a4d240e4ed868b13bd055e036845b001e1c5c0ab85590fe610a40298f7908d6131448a8a3b12062fda51dc429122a28ec3e6801f185d28ee2148a33a0121e943b485d114762b9a48ac5bf0c921c4479447f38fe62b14345891514652b166278a368fe71a5c3478cb10ace315a0abc7f3001e055c036845b085226be6318247046e092c775928f12062bc42c2821f18de1a5c34782a1135e2b141c78c2098df01b422d8a47873e291a481c5710f4a3de4082890298c716fc1ba898b8c5218ac4fd48618d6a262a3f9c7f3001e116c0ab886125f92bc691987d51af12186214858b18de04c47c087cc8fe7003c22d8157085216fc32487110ed214cc29c93010b161f56071813d015e07643f9415780da055c57887d510c2003c1238353171d291e43d868b10fd2186578800f0faa091c523886100621e147b480e526392186523806d08b62bc400787d5049608dc12381570e82329c63185970836109478d8c9f0122116c0fd886098c7318c653859708d61f34262862924663e1427a4ca7849608dc09b89030eb6263a631c24b048e00441c1864524661cf48198f6901c605647178e390239291e22d81310e3e01b452383c118c5291e57887d50262003c123806d1ed205640ae8353182d149e523868b0a4d255e4ab8b40948f277c1cc887e948329045234c6398c61a2c5199061143931be35a832384920c8c3224c6d8e3e318c3458a33141e151450e4c63946e284c2a28a20989b3c6c3244a418d1629023eac7d525f930be00e80191f021ad44c7427584ea0c7417e415780da116c0078157084a302413a821115e32bc41b792fc95e30dbc3ea415788b601b40078741185e084413a80ab016613d4919862902ae313409b8af0989b003c3148eff25f9310e34b868f072a2d0205fc697074202fa0abc00f246618a40988156985f1e9c2df862b04ea302605580b309e92fee47d869710e52ef639d916d1b912d76776869713fb30244fe49518c4e16fc39d82a91fde19ec226879fa5c20e0a0abc1570f3d116e007862700da2d7422d86b513124c1c27a8d3d2049116e0078b5d0c4e01b43a0898912a21d6c27a80ab1a7a03540688f99204a2504227844908ba115c2df8bbd25fa3bfc1258b5508b52ef61d5907d02d12d7626284c920492546313873b260e22b68128fef099209c4369476f872a22b2036c4ed00d9150e4fd8d04886b1f048cd4199802a10d44a884210e2e1914388870d0e12150a036c00f0d5a01b484d81bf002a06642148eeb0ede040c19c476f8332003c356806d037e005484d8eeb085204a42fd8ae70a6e04cc2348e7b0f15066600786ad00da066488d834b047a119415c41998332003c03686ad037e0054271876f177a40cc071813309e2345c5ae4bcd879a1e2a5dfc6ad16450666036800f0d5a273c3a3800f00da334c3b78bbd001e1ab403681bf09c61d042cb8015012207ec0cc881e977b003c356806d164704dc0df49178ace15745fd476f801e01b4356874b825206fa036c00f00da48ec214874b2456092c48b406d801e1d2c3568bbd049608dc4c7801d193e1d2c0078bbd048e092c3a084e3012201b459181fb177e165c3568237131e1dbc430c861033340cc0cc4861873e214c3478860977f003c356874b177a092c11b8137131d2ef6007874b0d5a192421689170c8d2c8e3568b23049608dc19186c508364ab2591c6471ad20c8a4c7cf1b19ca19123d1c18113311d2e3a0874b150d1dbe0a3868f0f461dbc2b688708f47159c3d1474b801e1ab43a589838852162c51d474b80da1f5409889830e9615843b749838ace1574637868f1431) (ReplayFast.packedGroup 6 0x1b0c4d390a1195122b6456838d174229c45ba891f12d124e61c68b9891db00ac007838d073a225c6ad8d8313e5236649e88d891cf119412b40758ba23d1c24f402b80ea00ac2c2802b00ea003c20487b9953e1d0e03381ed9e8e042c2c5814f0a1207b224fc739089e15c4281831909050e1e7b5830b801e3012015c4ed005507ae033830a80571d1c03a838709c600ac3568e17251606fc203841b04821dcc3a0800f03d64392015c8e700ea00c43a1849f070e003c1b7822f10b218b4224802b0d761ddc5a691951cc500ae01883d10e8219e433e802b0f723dac306859703be305a473c075093e113c1c387391042239c35d80310e86003c3bb87750bae0e7c5a780090a1646e2473c17710b1127e271838700ea1d0400790e514d22a7c12d92bf08161834292849f03be03bc03992e722bd0e1e03a803108120e1c70b928b0836327a1c3c99b070d237633e88b384d61e2a1c3c38d11ba23b44a388e71b021bec3a3910280eb003c03a83872516090470b841b085a08dc9568c04870f13b41c3871f141201d40078747071a22144b3896b127225944ad80a117d243541d882bd231e175c4b0816b17a2258c23692f0870f13b45048075001e0e1c442c36f1ed20c343c280e50d9a09ac92a835a870f29043a38a0900ea003c4ef83d1073e0e3451983db07c222145238386910b07ec45988c3110a0af472143879e22087c2718386948f13c451d4a41801e01d45048347061a0cc43a38a329477019c088858b02d207340fe4a33871a28cc1f181e716a22e6c53683b1057a3f8a519d0a11cc50c361b78a2d061a1e12516c36f198e0ee2509c111247928260078741125613b400787410e8e31c434a838d214227b24efcfc106dd266e007899b1ab5273e1b78f6903f24ba24cdc6950da1251e00789e30d2a2d4a1c3c00f070e299c5ad8b7700ee479438f899b0eed0e1e00787470e860e1c4a38ba3081646f44a8c6f70c7d251e6c88a6f0eee01dc4cd91e4870f18345b04075801e25444c48e17080e01d41c68ad1128e3d4c5264075801e0e1c4a8928b180e087c00787410e8e01d48724951872a003c84984e312a20e541c6800f15a229340078747139e13b489849cf83ce2f545f48d0f02d6175c80d8ad6870f1d041c38954935f162c5e9499b8d42126a4a8c95112af003c5694951872a2544007909292a3003c2718395071a2b4456d8a4d123f102c7a9407581f201d42954903872a29320b0c73902c123b60078a6f0d2a26e2473c00f16e61a544f348dd801e2e8c34a89f2915b0e345b240dd843e037244bc38d13e1219635889ce904b29ac17e4823a4da1b9a3f9c5091dfd1f2602c8d0c8f670e347d9479f8e820fa2397c2411849190e38c8e7480df1f0403745ab82e21cba2a3c00f153d15161c684388a4f29bc4b38f5316c507561dc878503aa01ea23fc39515a907ae0f5890688b717043e94439873e22fa21ac8410cf510260078ab487bf1ab44c143a5818a06ea1d0c0ad06ad0e6653e82b286830c8415b4275883e48ca05bcd8d04e9025e3df8fee80db018415a40338d66239a007c00f00da02dc01983950852083404b8203028e0d043458b19115615940f28cff165d079621481e48683003c05b80330852083404b806d0406051c598420d8482318a0f2c5831062492c48a41478852019c2c587cd0c52141c79a40dd8b7e192438886290c561da43e08538812f10a42b88a3280670e7c1ca80b700da003c0a38033012e1a2c6698b0a812f334c5874033801e02dc669800f016e0e540a380330d16025c23e8b190d7e157427c8d2723e6489c52e4033801e01b405b83950066334c4574033806601b400780b7072a025c2038cd308fe2c72019c00f00da02dc1ca809703ca2c742ae839508fa01b404b8b1d09f2051c87c800f016e0d0438f8377006613842a28b32806711f43118823104a2bfc28f86fd0d4e14746c18033074a083406e84090b5507961208f4106ea03f40f2434199a62d02101d1390e7609b47f784d30f3d051e05b806d001e1cec13691391fde134c9708a51016d025e00780b702ae04c41ca80970d160e7c66988aa812f003c03680b7072a051c0ab8cd3012e2d042bb84e102a6097481f4153939246bc8034147801e02dc098806d02ae051c12083950fd61a2c9084147801e02dc09881570406054c345814706820dbc3d3861d0e2211f459788ab15f61afc8968b250c1a181c0f185d70d4a254c2368b5e8683003c05b815702a61a2c09881470e3e0e64486891d0c1a1afc24c83df0dc1054e036813106820dbc036800f0f4e02dc10186290262055c1d086b50c9206fc203839516822bfc23e8b0f23ee1494594877302a50e86036800f016e080c0ab839508fa29845a090f90c3a1a9c15e8d3715d9080e00787a7016e04c40ab873d0e2e191c2df875b080e0dbc7cf871309ee080c345814707422cbc23e8afb225a2c921d0c51d073223a2101c00f0e2e191c3ad873d0b7e106c38984f7016e311c78d82650f4e3e7c247836f080e01b409881570d9e153c4ab8e2904ba080c1a0ce81189215b4476425d95fe11f423a8b288407147465541578c4e3d3a05fc2430462008205bc00f017e02dc0ab820325fe10a42c188310a0e09365a287cc8407003c03680bf016e055c1018627049a1d6c12e87b30a8e2d5212ec00f00da)))) (q (q (ReplayFast.packedGroup 6 0x178c260408b8ae2128a042c029001e022c13984270d2e1d1c0424427801e008c014808b19a63b72139ccd304e5022e007808b0e82109c3488c70884f008c535808b801e25b40118427155e16440078023084e022c3488067001e1d1c53e87c6884f019c2c889490e72113c213802509b63474420913b008e18443ed4aaf92da16445574ad39bca3da2562c1d90f2d2abe03387470046003c537808b14fb3a142038c9d08d529be1c68b8692db00a4007896d19a629bc139d1e104e60582537c023005225b46698b5d14de1a5c042ccd3001e0214669800f0e823f946164273865609cc538c23706dd06ce12581b294df00a44b68a6d99a6008c535c00f1db925b61cc8691001e431c1cc8691001e1d1c1c690a1172d0e66011800f073225b2045c38d01150e66011800f14d60e341cc4a6b871a42845ce4a61848606ca523caaf186a15ac47d4a418afe46d24b0c9610ace15b445b496b948225ac5b84a418ace15845b64a09973a159c5bc49a99616157458c49a786760e3a4c8c59119c526162df86290f991a1e0078ba50d0e2eaa014c0290f3e0e5423e800f071a4a145264969a3c233ac0b0493d8ace24de2ae8b148f3f003c011879e91bb306c4d48f53157d09762038bd304b91a560078ba50d2a27d23f7c98519de2642336cb9d0ac22e1a213c739089e07244108417084e15060958020881331442ae8c7a8733003c0458567173900ae3918725170d00a60078ab50052003c015881d047a47cc74e846507320d0c8894399a4da0bea014c00f00522ad21c0c44f103a189c0b08eef227d0c2e0718168841b1c2c3888d1c8053008c00580288117003c5bc869116e500ae0118029801e1d041f4869114d1008e011808b0b0a003c01580290116083427183988117022c20441878ae22032045c02b0052003c4ef893c805300ac011802901160dbc119824506163bac9568419251d049e21580450a75022e204802989c600a203dceeb009a046c01084191a2101362c5808b0a6900a601580290702008c00787b9005200ac2788023009a08ec834822d1dd601ea045c58b0a821f0203dc4f106961ac40c388250bd2419c33e908919a101361a586b1134d00a601584f10696008c358804d047200a418185850115013601584dd09e213b4011807b0382013446e8127059a08b4133821c824f36f47758449083237b4202407b80561374278834b00461ac44128127059619b4403823b1dd601ec4708841089210642028221011e1fbc683466d869619b2011c4e300450e1e1a58239126e419c158402392d2008c504838694670eec1dc817d24a602d21c0c6b1069608e4181893712ca419c22f867d06ea427c3748380941300ac8cb8969881200ac00789df09e225a24efc34b0d62002c11e89de92d325a449e49df85623b8c17e496b8aba2dfa4b4c96900561ac41a5800f134e087c4b5499b88be0aa433e496989ba00ac011896911bb0d2c05a86cd04d60b2c46e82b108920efc0c088e092d3003c0158023069605f44b481cf13be4c3415d82f1036e266c2f449df801e277c0338a9e93bf00ac1a582b892d3008c0be83ba8383020c0e0402389e2008a336c6b122650836405820c80471374015802310ca19b21ccc34b0d620e6449b466d804625a4271866c934f35c415843999dc608e41cc466d80560d2c3588547047219b41ba499b8d7629a492e907e931f06246e0496992d200ac01184e300ce473410f800f12d71d0453490e5257e364483f49698056008c1a58f1092cb35c4159418786961ac418182ff045a4402093c017045a48ba011c30b001e00ac0118965156901ee1dc83bb0596061c05a402389da083403d802b0812003c4b480230d7625ac0078741232a30b2011c02306a21ac4271808b05fe085c16682cb0cfa02d422481270041008e66f930d00460dba4b4c96912d7003c3a08c710d2a0e344f6496993361c7c007874120be30b203dc30b081200ac03d89659332091c747407b8056003c204807b04190d461228d6880f7113c09780b500f604ac366913f0cfa18bc10b83b906a1258e119836e84f309e415b48ad9ed62ad244bc6f30e4a1c84937889716c917d685185f4912f46f45d0420d801e22b20ccc6ad0ba248ec21481991b7500ae44b820d0d5a00ac7a18c9b046e263c00e8c9e92c322f42b58b7081b303642ed90f092b73c6c362402b912e083435684e3001e00ac20481bf003a1dcc48f907f120e47dc95f494789f63bea44bc8970056251a44bc20d1ed6225a49cd1af0b6611aa106c4ed0419225e015893c841b24e444b895b0d5a10a410689830a8d256e015893909e2225c49e8a3b128f003c1c6839f1f5124f6007893c9273225c49c923b08521c440078741156a4a3c3a64939801e00ac456c7411271225e44b88ad0056003c4a3891f1a6e41fa4a3cf69061a0dbc02280af068e08bc3c2830f050a062c15b8067023924f65348687123f0e341ca8adc912f22b4015800f0e822ad47b4830d06de02bc68f8285112e1a1c63886ad123d225e1ce8896927331c400786870d2a225a48fc24b046e1e140c5898e91db2e642b38b74915b1d1c476800f005622b448f838d0d5a426c0df800f003a00541ca839f12723594361847d255a230a49cd153078a49fc567491f92720e348508968915b138c015800f0e3e22b434386d10eee) (q (ReplayFast.packedGroup 6 0xe0600583808e4b385400646dd8eaa17046c440d39b86034c7004103822a040c67246998b924c0234bccc11db232ea345c8cd02391a1e1c691a08cdb09043d3466b863a09ea2fdc6ad0bf5184638d8c3880c7018c4cc425fa34a097a2a3ceeb059a3faa2a1c82913163ff2293c6b5084220742a144fd863a351a275c58709f912de317894089530fdc59c44a38b8a1ec20e8c0d503a1128600e877289031d7425b42758c5209d2229c50708a508061008037802a06443ae87570eaa00dc01c8dd887e3159c335416d82da094a144c71b05110b463888f30850f1c641f840718a160a1a016c02d05a1004e03880128887247c92d4441993e0dba1d4ce0114e627fa197d18910be07a44cf425fa122253a106c25f0ace15844c041c58d6207120e4c4170391058634a80670b22112420b846a82431014385867e81eb38046e1834305b1016602c848b016204941d4409986860ac2015d1970055017639c844f0a0615c4553402b99a600ac10680f48057017404c802b09da008c0b0812102c200ac02e83d10e72113c0e4882109c6009416b84dd089e07242bf844119c604bc34c91591ce6472c1974441889e0434737812f1165058602e858502c110e60b9883087331c6c2818db90f360414421405d80ba13b4015405d873200ac442805d0056008c14685590102138c1c691a11b6e3e4410f840706ea046408285471082099c10e90570561017602e828d80463dea02ec55900460e348d084391f22101c275402b89020834240809900ba12042208443051a00ac01187490942157453744438056008c3a4838d0cd91106240805d0046110422781f10886072430e84e1080e18ec55988dc8883128c02e84a922521102254c38d1411128e2408f4712da0582240c48101eb1cec136838303b203d47e344a18fb62de2240c05d0f6511060118e07004618f48b4420d86de3da4117873b04da0e0c0ec8fad02523d047b5871b144e0d6c4208d5d07fa48247f0868281eb103c09b893080bb03d42078d9700ba3f7c07a405d81ea103c02e8f4f0c5e2164098882e83e31124316844081eb03d47b5805d03e20e34011874115d63dea0f8c05d00460e642bb84e1041903d602e80f503e20266569809906dd07c6786836e81eb1204270802301ea019c2408591094211ac27784db08921b8c1988f11056e08bc11f826b004202d40f8830a894303d420380230dc60cc4788821f0c820e3429340f589021384240805d00461d0407a85590942083622787390946252426d86dd041a1aec18c899b06e9128e39c844f004a136c1068aa689430e34575448180ba008c1cc81210afe113c39c84810392135c25084a91a3a44ec0978a4f20c63c0a090c71f02421d22240c0670afe113c2358c0919c21b8c0bb8331086e08fc788439980460e344b08f7a82430e344b540f58e921bc43798725073204840de851f116a03d44ae43998e4a1bcc5b988bf1c06259a02ec58500b907562408d1c80bb01742078f6906de04141ad405d80ba0dbc7b4822f13f60266224830d03aa09ac04c405d80ba0a340b0c1110b16338c06a8a3a80bb01740b088311a761c2c38885090a0e0464010835b073105860b9862f045e099c0b0821c82e710ac20c89fb1dd640a202ec05d0e7609b40b983830ae23f3202ec02300ba18443a487230e4a0e7c45c405d8ab205cc02e439984ce087477c867a82e71cec136838303b23f1c44a87a90945017602e862f045e05ca02ec55900ba0e6420385470a6e0dd411f8eea8a8f041408c8bd313f63bac42084490a8b088420244eb889e1ce4281831910190e661cc861101010e661c68e83173615b4461405d9eee0174139c50713f505ce13382b1056a087418d806506ad058677c9057254e19f2042ccd7229224bc3858d7a805345b409d4023801e0e643458697071a05cc01189f119a6247a011c00f005215142a381730e8202141398abb004600a42a281730a8e02144b4800f03ea262400584ea80530e64345800f00521a1c48f40298d0e003c55a800f0a8e0e3401181730d0e00a42a2816112d6002c018839912ae41fc00783950016293456a8acf1d0a0af420392951db51a1e2a3854507321a2c34b8173071a003c66989f113e6390404280311372278c6ff836e8a8f15140b9860f13061a1c01445458a8e003c6028cd302e70e341cc86970d161a440078ba113de15143e3859102e602140fa81eb14d105ce3e38545071a0e6434b800f0d2227bc5d18173051a2e0401491f5214e053c5b18b8d09ee49323e3c38d0732003c34885450d162e845cb87c7010a3dac53447c794d615141cc800f071a1a445d1868b17421f1c5c089bf0222284c52f8b8d11a22d8a535c545071a0e64348800f0ace15845b981731701151600783990d2215123e3c5030ae246d42eb860682e73d1c7a28028810302040b9479f8d7e46520b0c067131215fc0b0844f23c230242648267039245641858f1a8d0f162c08887691a0513ae27580fb037e13bc69c8f7484e717340fa8109036a09cc69c43998046003c3a083e90f8e3dac3cf87c70d0e3d141cc479f8046003c3a08a6d07d11a56956801b12611a1e3cf838d0f8e008c53686950d0e0a347b5808492db04446dc44eb80ce07d427547db98b62a5c7838bc48f8f008c00787b28c23140c2b88739089e0c647b444278a02) (ReplayFast.packedGroup 6 0x27c21cceeb0871027e1b78239045e14bc7b48105013e27ec20c8bd3123f063c050c0af0619027e1b78239014214bc117823f0f6a247c7b483d1013d25062eb8774923f3da438d89fb1dd6373c20c890d215a0ffc235454584d60c32297cf690ae24b0a050c0a106de08fc117852f1ed1058e05481628a5f04144fd8eeb027e10645e98dcf088e0c643848544814311a47b4852f020a16243c1857106de090411c822f0e3602843ab876b13f61ae418680af016617fc0c784850f4102862b88f690a5e04142c4836f047e090411c822f0e3602844a0803517fe2406633891e81431e0c0fd90ad014224024c0c1e7122525ce1978cad236231f24b5ccb30bba320a4b3c31d06ad0dee62e8d81178d0dc601a8bfe83371d5464540a187a20b8c1b883c306f6066c0504909815e02a41ab418f831e347a3e5cfbb0f960eea467c9251212233c48d88df1b3e22624b0cf230a3d257e9028f37056d257624c891f196e177464349579636317c662906b185125262058c26925f42c424c892e9283128c010493d9b6e190460f8d2908163152497ccaf0ace315225dc4bb0199024e049800c923f21243bc42ad815e09a472440938d9e024c15682c6921b15c420c844708d5241e72a85b88f7f11243db87bf0cfd00a601481768cef0adc33b846a910b248462c8569196520fe41f89268f0f102c62f42d585aa22143c348d192161a1448644bb8976036434291748977036434284ba87ff112496583ff0e7e23443894903959a33345f68f07176523b61b7823310b1237655f8ba519823c1c5ef48d181b600323ddc7bb1761217e42f8bb0919b1ce4420868291871e2452448bfa1063c7c01048b38a661da42d047d58c4e1f52456d06111f9225e1fa885a910b121c05a485f936a2fac4ee8ca2905f189c93b875b0c89205e2e784b28fe71c2c20247db85e20efa3ddc9b517d625cc651411d803a006408e47b987ce1b3c76b47b185da4a5a023c04700920dd2066cee901991ea6316862f10b51e265038475145d033663985e301991cbe0598f968d0f035427a466d8c3e06f2333c57702a516d631186c314b614fc333449b9a46054a23fcbfd0aba2fc217cc5050f620fd42de41eb908234fa0bdc17b0e9100d624d82f9071a00d40f542f9806a0e3424d8ba300460e744f9802b1b522ea20f5c39d19a627ca03ec38d006a01f434381f50046126c7bd839d0ab207ac4f9407d871a00d4343807d20fe0e7439789f280fb0e3401a8b9b0d0e01f45c28f4716ee159c23f8baf1746126c17c929a89d31c8c3a4447f806a0e3423f84e316cd11fe1c6803500461a1c23f8f4716ee2e6c7028ba309361cbc456449b806a41fa23fc035071a2e1403ec723071a00d40118327173500d601a849b00fa008c669847f1db9126e01a80230e820fa423fc71f085f1afc25f8498806b13b401a420789d2022203ec07d071a1d041038c7100562e8431186c30d4e360c15d83c107721b421d8c1710761081e01187a900fb01f43a090e5006a008c10384e1257d0c4e3918c3e840f4b94534407d8d0e3d1401a8687071a008c03e92bf09c200d203eca690b0e3e4420388bb108a2f4c23f84f7249a241a01ac035071a01f41038313085e159c336839d13d910be189803500fa081c1c68023073a1d2437987210a3e03bc680898913e10c4e343803500fa081c1c6842f0046126c1ce83130e91081e03e80230b6a1ea410345b580fa20bc01a407d806a008c3a0807d0f12096c2da90e50e920fc43908407123e189c919478980fa0e3434380230e8229a412d8abb21ca3e4480684070e421c8c48f8dbf08fd08ae2038dbe80fb00d41c6868700461d04115807d04b611fc29bc723064f15843a4422b806a0e343a0825b064e1584115432794d200d41c6868700463e443a484070e460c9c23f422b8fe211fa01ac035071a08ac14685b509371d041ce8cd315bd0c4e1c689e7005649ba115c38d0d0e00d40118f450e824afc115860f085226bc4aa890708ea126c03b890284571d0455d87f300160fa472d891e806b008c01a8313040e36dc10f8a57006a0e34011822b0626081c3c4839d0a6e1ee45ad856716c11ee6972895f16e2264c5334207871a008c3a08c71040e00ac7d28ba08f1300d4011838d06260e7434387411b6e087c1ba80ef0a6e2b7c01587db11da396c5044537871a008c3a4889702f600ac4f343138d0e3d1401a422b806a3dac3434207902e2dca01ac02310be0e343dc868700461d0401a8955072a096c55d92bf14d2079c5268f9100ee101c0d3858b00ce03bc0b4880d0a6e073496e4035871a1ee434380230e820b6c4aa8395073a096c95f8a6903ce36dc7c88035080e26bc2c5890708ea2f447be8ee10626081c56a822b101a1eec07787891ede41da3dcc0230f72217e3a0825b257e29a470290e48f731d043dc8aba885f0444217482f8d0e20a60888a5e904718ec37b852283e707cc98f43278aea140c19347f393be2aea3e8c34b1045001600289c88b6b1d0412d856721c9150e49e8b030ac22c1a229c6210c7616d437e442f885e150c22987f30fa11f6e03391cc8f8f0b343d9c3bf261a0a123bfc01f06962384358877e82e734ec0b9823306e91ec62828dc520351a1e34387b10e822a7c669874c8f630e341cf8023117e2a7c3d4d1291b6d1dce4508567114d))) (q (q (ReplayFast.packedGroup 6 0x5fc6308065019a187c0e4840b225218fa0e4cb6b15163c1c613417f9d6235948104179803a05dc7b5813e81eb0244004807d0b0a2ffc3e987b50ea215647f28b4c81a32f9c066cac719923c1c5d6406598ba1b0c62c400980ca105c02380650122007c07a827501a200240e480cd02f22372066c04700ca02441e8800901a2072403e83e70ea209d40bf85f9019a3afc75786390c6a260a066c0cd216203620e4c27507a23b0c0e4817f097617e4760417f890a14445ab817f16bd072603e83d1088e1d440e440098122161403e8bff0fa61d44004417f82fe49820e4c3e71d72124c29e81c91d7611ec2cc8bc0839312145e041798d7e1a5c5d14121a1fe441207ac23901e903460328047012218b420b844905a2441c0684065a32e0194090845f0a5e30240bc827880132d340048585181e0722004c55f1ed60022186c21f0c7904862248065a32e019409081f188ca0c32090c06507f2024403e8047220e44fc33c8bff232e1c744ae890280cb02442c28065008e0dbc12082d102420d040f88f5c868301948cb804705a211a4186cc09126609e2168c62d0fe619e20f8c70b0e121012090c07d07ce2ffc1e88eb1232e4c6c858890280cb011c2018121220e07c40328221090e13d20f8c4c31aee075660482788243024402387bb01a30fd42c284030cfa44fc33c836f1ed6165c15482a70ced027e06884f4808f02445598091008e027c269801f1a9e075409087b5106e1ccc36b8461068104861e8812083ab011c22486ce8243003438d844708921cfc428409f87f62aca023c3d10122011c04f800d02421abc374868082c32f845d389e3158104ee292851b0a3904868b680911ed60244559801d0275027e02384e301222acc242801d099e1b4c3678d3d22da0cac04f81210e660752090c7830f2a1a0204fc1950ba6129c71c905b1bb1011e35d809102c2027c02387b5106e156438587090e6a3da407781171566101420381f10fa62d3427c8520808f027c66983d102c2003404885850242011c21b802507ee1b3c38d8733202d063e2318f5c82430dbc7b4823f020204841d0870b19d619fc367412190821b3a04fc0911ed6465c0c78465031e0244186809f02c216141b782a90242030c16890c3156504862fd858515660f44090807d17fe3ad47568ebd1cfa196c98d41218c5a04821d0c4051565063e048830d07a2058400685850e3611ac0238007056e0ae4195824104f210dc33987b6813f0c340c78465013d0dee1908356831f0f440b0800d01221c6c235818f0a9619cc3db8ab2813f132404f430da32e156435d80910b0a3da403e80ef17fe1ddc37986f50a3e0dea0f8c71d0eed063e0c7832b0681063e36a83a104f105860488ab30b0a133c7d5871b1ed203bc050818f03e205843da864b18121b520f8c71d0d7615643bb81c98fa647045a6418f8e363eac26780911566028438387390d9e1ba40c786e51fe5063e267848c82c31c7435d807d17dd028600c801f1922123204fc4f500ca11aa048c09109c205843ab871b013e2b4c050885107fa07c4048801d232e0c34057818f07fe17142a885b68143024427081f10122058404f8ad3232e072405083ff803a063c2e285110b6e17fc059830c814305848cb80a08393024404f81c915a507c60488161013e2b4c00e9197090a247a048c09f15a6465c7a0871b012207c4033877107fe027c0f8816106de465c7a085451a721e122a5c67d000e0ada2a2c59100ce2b4c00e801f025e063c4e4917308d507c604f91970a96027c8cb8f4101222b4c38d806703e20ffe22383fd07fd07c60f8809f00ce0584569801f232e151418782b7068e0c322a2c16103e2465c34a85450cf91b3659f8e608d2b1b3418641f182c2465c604830c82c3465c0b040c981920bf20b0c16109da07c20b0c1f10f9e027c34a81f11e82058234accd30d291b465f08cc5161232fa34ac1f1013e34ac34a86d1006a26fa34ac1f10d2a1f3e3b887bb806a0f9c5ff8d6513e51a563dd809f1e8207c41e8871b0c9600d435c8bff00ce0b8c27789390c2a1f3c185821f10821a543df84490e1611ac22d84071aa6217a3e9c3c5078e2d2a3e7c0671e22259c15a47bb813e16440f8c09f0a9607c20eac62d1e5607522a5c06723fa16543a887b50a5e1e5c06a854a8cd70ae433582b483e3027c1b7821f045e090411f806703e200d45ff89bf13ce1eec4808d530afe101c23584470d2907c64cf836f048208fc117809f0f9e4ab401a8bff137e019c10f81f1141224044c588490d761de43e9896b0c3e1b0c31f894918b91f4e288801d089219f449c82a70bd21f4a504c44708d6101c6a98acb136a3d4c61341f1806a2ffc481904b13e607c4424895c93e700d41f3915d17591f3e1b78241133e00d45ff89bf047e087c04f85590afe24044c589b90d7e354c361890320421f3c34a49b998ba309c8df8c868f9f1124117823f18f2262c42486bb0ef219f42eb82a71ed217a407785b902d626e437d851f18962dec5e387cf186d26fe5f08ba719860d844df49efa09640824f3c4a32559278e7838cc2937f2f846c08ac086f70dec54c49b9875e2f6c8378976933f3d1404f499b924e42c4490474f8e9e04fa4c5c8490eed260e31e84bb0ef23d443948727170522b645689128a5f02bc4848278813f28f41b7822f047e) (ReplayFast.packedGroup 6 0xdbc7b49197047e0024038878508060ffa038c00900a23da4077836f0482465c015878502d6100c0bc8071107a0fec69b820b0a5d01c6201817900a20dbc8cb8785047e3da4767800901de090410f802b25620f9c0388a8d23cd05e6028836f080600248cb8785047e3da4767817917c608bc033895f088b0ee4204c3cd1de1100e028836f02f2465c3c2818b00122f8c7a2848708062f3402881790b860dbc8cb8009048208bc7b487570d7238dc3c187370b1203d2201c36f047e08bc21c417980a20dbc1179197050a3da2038c07112ae4c6c825852e80e3147460e89ab23ca2b02028c403010201442fa80710b8628f2038c009080602040288f690e36142c39e875500e23f0c0bc408180121cdc7ac92af0b1228f2028c403001200ac7b480ef00a2170c2e08cd306de087c11784cd0a5e1474203808100ce0eac204815d08d510260338e7b09e2111409680b4810300ac669852f06de087c03e80c303c21182028cf6908061c6c028836f045e090411f846880a300ac8cb8f6901de100c385870900a211b40bc83f506de4a8410f80810812024e27684cc81030dbc10f87091ed2100c385805102f20fd49508019003e4b2c236871d0056465c0778a1308722f4c04981fb010215640f0855112e639443bb877912d6194c69444098812082c81f8c5d136a309c8ef8aca82f301442459215016204942dc409381263d9405781788aa343642a883c518c23df22fdc5b903b6241a234cc7908d23242204ccc3197e024440a4403880610242fac1310011102651e80090806140c2b88f690232102445d836f045e1516781819288133da40828408886f10a448a440380121c6c7b4840319a61cdc21b90a9255e1d643458015263910de004909d08073da4077802b08060dbc10f8241099a151498d84ed18ce2a3452d85510ef1100e01591971ed23914088811906de08bc12088cf0872319c2fc81fb03c210dc70d840300ee2a345dd87788aa30f145f5454ba1aa321a2a2c45b07f9146e28d86d0899b1b44266851c8417320c62c8c23041632ca297cc7d18a6349465645218f0e30a228ec63f0dee187c2918c588a37116c266d31b209633346148d9118bd129e23a8bd881230244661447f990631642ad8cb288f7293c2dc44618c1a305463a91bf1895116e31f8d530c3e332221bc1e1132a268c4ce8563225d100e5528ab11572490489740819132237c4338993122500ae8cb8cd3005602021ffc1311d9d069693085b6810302042718009034a16140408f4509da10147b48e45001e0ffc2014409883224c2201c1fb065e38741cf888887ff003c1b7821f1b6e34a448e856d195d0dce7d6800c834b00241ff836f043e003c040813109da0dcc0d288d887ff0024007836f043e0ffc276808087ff1c7c3a485f51b6e34a463f8537195d0dce3a486f10e4218f4619435b8e921bcc3908402860f030c3a4420d8ab21d2206cc3c51781024e1b991510b710206015800901b2020421b836f1ed208bc082873d001e1c6c4fd820d112e024c6a4420d8a061cf42ac871b17a622ec299875d1f462144781913a81030dbc11f822f043e10dc106800901b2003c7758f690472156442280810c7a187c1a78ef481eb041408c871b00421edc07a420d8012036421b85590999036601580d883430dbc207835a81b310dc004871b01b2068439e820d0eae0dbc7b48785235208fc345817d079a3bc4018420d8012003c06c836f043e11ec0d2cdb70c7a187c1cf891c834344a418340d9801204c400480d906de08bc1698f411ed63da41428c790f0a05ac077821f15a610dc007820d09c21c7c49e840908fe1fbc0d081a507ba01dc24c8abc841b1c7c1b7821f1dda083449784850b8a0f042db8f4d1459036600481310012003c21b845b07fe03641b7821f09c224f21ffc40908c20ffc2ae8c7688b70dbc117821f001204c47b58f41086e156463c812906b6128c106845b24c646bc46a43078e822244523904b005908362fa820d1dda1b1c19d904b071e245c5f940d98e3e0c1c77683c5216203643bc448786de08bc1698a2d04d21eaa23dcc3308c22462234d12500a1118658486c1249e29ea21bc4050011105e360924e880b003c7bd44038a3e261c61d8bc3261231121ffc121249e29dc5848a92860f0c1c2ae8567179507a6021802883c307840f489a287fb330c60e8cbf23ee32621fdc9b520de32da1fccdab0a4a102c605421b8f66086c142d209050a0b4e05782d326190e867dd87d91a3d0e1e663834187724c341eb4239883227ea0e4c0d711924a741ab417f86920aca0bcc125203505464c088668297052c6ee81511c4d052e0a581491bbd058608c843881eb046493840d19aee0ae2066c1db0f2d02465f082bd158101f649288df12363644477404798ba360c62c4029808e3762004c00909da00a40488f691ed61f2a014c0090ee200a43dd4047811a02a40ca402981220dbc8cb802919a63dac3a7402981223dac7b4810100522aca004c091166e02445598009070e002403e80470f6a1d442ca801d027d01f620d85fa808f02441e880470012007c16b80f502f201f4278816102fe101c1fa83f3082e35140688c61019a187c31d863f0ca63acc74a8e210d420b8456540d187a23b0c75c80d10cae1dda0bfc091008e002403e858501ea05e427183d102c2)) (q (ReplayFast.packedGroup 6 0xe541c6453f8d761b7a1c6c38d15a914e630f91471a51126e13686a2892b445c29f8ff8891f18747a744798e321d546868bd30b96101c2a48b6e85f315bc24d42d78b860be2100c01708f100f62838dce80732a74427403780d20804330803b002e41c401c83750eba1c3c01e85391a1621543ab82d71a9635443aa80190eb6368c2478d5519e6125401b8d19033a25f415e89708a2b113c28a40858b1602122afc55f1fed118623087d68c63202485c45f58ab238d22dfca1f19de28422a8c2830bfd0fc6080837485ef2bec2058b0a80f301e4318802380f2389403c803506de1d0401180cf150d008e03c929300f20dbc01a8023080e033c67c813107ea0bda067d28b1d9209b489c82b5019e0dea03cc3f100f2154408185be8aeb0e54923455188520fc61b7874107e215d42a891f3150d15d614683f100f200d41b785510ede3c94915856b0aea0e5423e88830fd60a6444e457582f615d40184551851a15641f880350aa2019c09889848aa30dbc32b43f1880e00d41b78023083610b42a8828d07e217d431c876e87e31d0467c83f121dd195e09883f48beb019c0948e1105691546146803506de15440bd85758e82227c333876f0ad6195a2a8c36f02523c6c09887f507e90b661ca8b0a80f301e42a8828c807f00fc16c43398b86062c17c41538a0615d464b407980f20dbc19c802302a63dec1fa8e3d0c3a47cc21686b501920aec1ca847d21f21a9a0a9c36f00f2219419c85f502a50ce61b7803500f21ad4591874105550bde93d8748855704c4543415387ea0ce203cc15300f20dbc146817b872a0bda0a9c07906de008c3b781530c721d240bd87210555054e03c836f006a1dbc3a0889f051a15642b581530caf0e5423e88ab23ee229231cc5670ad6391a18ec7230e4235ca03cc36f006a008c18e8079051a04c43638eed072a0cec31c847c80f300d4840922b21a618a42168078863b0dbc2c884ed051a195c1fa8067063a05a418589c5262a1f3232bc13100690c760338f11056a0c747854653873a27f21faccf90aba31a219cccf91d0a31a2081c71102060ce202cc7c91a1a2f4c1fa80588c731afc36f4635a0ce3ffc1c146318d6a3a42264c42d08364312107c4c9041d17d6203922a8afb162c64b45658d6a0c0a2a8c559086d14760b4851b839a050a16cc0c904c202ac16c44e78ed606ec0fa8782899b04b47e244c38f02066a25dc39d10f112ce12581e8890f350c5a3446998f20a22230c0090e361f7a204c0b10915015e330805705fd0ffe0e183fe8807100c3468c2900ee2b32201cc2300ee2b1a1ffc8811446158c51c43fd926a281c03b89ca87f3307464c847519850b5607e810d00410b265ed8bc70ab62f3a020c04125010ab652486931999036606c8cc2848326ec61f89bc847f0e245d6423997a608e46864173844a18f20b0c17302c2007c117411d823a30520d7c1af10e508be1b7823310b5082e6438cb70ab631720f4c23702b1070e0e1856d0ac221ca0e1ca190aca21da0d7c55d10e10686277806882f327f451c8a230ab628520accce512b504762ad8c0281c33bac8cd409f88d6130c04f40d999921a24524402b8d1a26c2004c02b00123da407181a08173312c2058c148103174c56140519bb207a446d4047865a19ea015c02b008e1cd47ae802b0afa011e0158cd3008e1c6c02885d30012161441e87371ed63da41b780ef0226040410f822f0bc23d8c1538ab321523d7436787610eb2156412080271f7e12cc0d780810242470428f84fb13aa070c8258c64810317e436684bb1d520f8472f4051810200ae0238051232e1ff4028800906de08fc117871b0eae00ac5448f6919a6011c31881310fe20472015c15900a2465c02387fd00560144669919706de087c7b480ef0f0a05ac06c8f45041602e206cc04700a20dbc1178f69232e0a142e2823f18f21e140728931090a16dc169811d0872498205cc52f017241bc65c904b1965014602384e300a20dbc117821f19a605e4023802b0416216406c8485190a175c1f3879081b30f9c06c80e084171384023417982f2011c028802b232e3dac7b48cd306de03bc089821f045e082c27380c315660ffc120c5d318f212145af8bd724c1082e1f3820b17da2b346628e871999082e1f3820b0482412c92e8cc8848303841e28af921620af4664420b97c22b046fe8cc282f31614028c159001200ac38d86cf07ce05e439e80511ed20dbc10f8241047e03842fa83c51aea1a2a028c05102f300ac1b7821f04820f9c0708a8d25f50566271804681c32f9c5f0904b17d902e64c689951a4a268a049cc6b1a4a324a03ecc37188248fc62540719e46148a028c7f1008f01440238f6902020dbc1178f6b232e002401882d30812121a023c009008e1cdc7ae80510012465c7b58f690226011c2be90a90ec6345c8198159036d011e004805106de08bc10f8f690202044c0778cd30b0a3dac015871b00fa01c404984cd09e202e455980e70326175c4028f0305aa0ab41e08a03008d02e639e855902f202e43aa85c721e63e7c7e192790592321205cc3f907f9024e10f809280e301442c28cd300560dbc10f8f6b00fa08bc7b4811301de01c407083ff18f2171c297820b137202e452d407189da01c21ffc96102f3339c023407180a200ac2c2836f043e334c28d405180a2) (ReplayFast.packedGroup 6 0x87c7388d3a80533d143368028810705a409680828053012c0144209849e027603392f909fa24ca042c8c9056d020e06a81fc8053004c08585d12292053c2c788db0856142401880288097012c27080848097021410484ed00960dbc0418085043e002404e839d1902412c56442098106012c00482090096020c38f820d06de087c004800f0e9223ac1cf839d1b2221c2041c08509c2003c0258f6906de1e3407e820d010a087c022871b0b2224f439d884108921efc041914a841b02140b0804a81eb1cec3df4085810a012c00482630d6e1da43ad836f0466087c7b4820d0d2e15640e1873d01e9098e02580850e3e0dbc119874100121c6c00783070b0a08342e982630e7a138c3c18e7f0972015e163863500ad083602580850e3e0dbc10f8009001e0ddc3a4820d0ca50c1e0258085147a0214025800906de08cc10f8f690d2e08e40e142638e820c1a11dc75508d1021602580091ed20444007813104c5020e15482c680db1fc4009404b8e8202145438083009601b4276809b8aee1052036c0851e4a012c2768a951661012e0418741010a2a1c025826d081e3d3c09b884111c201b2025c0850aea012c3b785670809012e0428f2501061d0454385710fe208ec04d804b069619e4186c265201d08ee04187f10c3e003c11d4083810a020c0bd840481071d040428a8701061cec33e837d0b060c340258678861b0df46fd86210619020e042800f010605ec7bd4083810a3c941f2837d0b061d040428a87009619e4132822d0cfa37ec361808287cb0df430f830c86fb0214189c6770809021609883e509c20212050c3f51ef502161f2859108de31a4050800f0c660c4c67c85c90d5e13bc0b680132292042c275842b0f320384042837d25d505b6482873b0b6a049c0b684b704de0e0c8a5832d25750f961f2846f814210fe094840f11c2126a218c4e10025028609880a0861b003c270823b861a004a050c43118d208ec050800f062633e48a4846509d510c60508067025a0fb6778834384d20d0c15b424d872a0e744ed423b84760284270859118d2003c3198013062616d467c824d080e004c10f8640849b093469d423b84761384050423b802608ec11680a105ee01362e4804c813309a404c40a1826202841f2c74107a743bc634856108090b06009821f25310a2608a84048143028418e800f0d0102860508193a3ea18e2050c4310ce502762bb844f200e0dbc119871b048a1cf47b480e70872064c51e81370be2216415f84e1051202841608f9b01390dde104839d097508e62b882390a060dbc022854483870e740e142638e3e194c3a4420d86de08cc1228f6901ce1b3438d844f0a7a1cec327800f06ee1c7c51e810110b20afc14483e523763e7c3ad863500ae0fb4237843f0fca3e8413183d3041a0b06073819305821c92366c571011608e478146c7878202ea357c755091d1a5e00792988d2b1cec1c18683025a3f820f9c5d1021607ca345c4bf152a26a225fc395097d1a0608a874885ef0024009821f001e18f4320861f072a0bda08ac3950a85026e31c800916623c940048dfb0d7a026a041c709043a018615d925c8097020c11d806108560454025467d803609947b14679912638c231cc0672292162c0a7842b08321c442848c3d11c2099410e82af0a8e359c31c4431884626bc218404d9dd60132218c6b70b9e108c033858b14be14cc01e80ff0e2210c44708265055e4b3c6d14677872a45da339c0130cdb087c00786619b6e37ea32dc657106234ec385870f0e22142428381151c22396232bc06709d518e62c5810b1c75172e910863c8adb1c1c66d439793fa0e5c2a1456b8ee615ac2b68b068b6b007c8b5404f809e3c122aecdb706ce114a20ec5cf0b1610722a4c22905c912b627b84ac897f2c3c2ae8b1c897718f4320861f0816283a146c01d1e3d097603380cc80270a34004825d002601e41cf839d06ea12ec50d80ef257a11e66778a0c851b0974009807908f20a341ca800f162e14dc596447980f2004c1468395073a276480c800f093613b47978b3b084f1b0425f90b084bb0dbc12e4363873e12ea146c079002629a212ec035002601e40989018807f00fc7ee401386de004a104c39f073a21ba009c0130e82227c40480350412097424d839515ee2bcc57d8561233d097601a80130e8204c444f420980261d0444f8809006a003c24d84ed02df0e5457d8aff0d8212fc7c1404f86ce18f2009c36f04ba013c01a800f072a11e414685b500261584634894d0936079c58c8e97080e26bc893860a80271d141ca800f06ee1d04877894f09362cbc58a881b0a2e187c74b8d29080e26bc2a48afd084e14042d185a50dfa05bc1048363002516d62da8e050ac22c0a2dac937160d11e601a813104bb0dbc0278035001e3dec2ac825d073e0e542ba917704be1cf423c8f13114909763a081bd150d013e1b7804f0b921c7c01a800f0e823dec2ac825d17ea36dc2298ecd06ce13b4859425d806a003c02785b50936003c7bd85590e3e13b41ca847d21f23e44217825d1ef916d66fd8ecd09da2cc2027c71f006a003c7bd85cb0c72126c098839508fa013c58185b5161518e63a08cf925ca2fd22e5c76f25ca37ea247c7190a0a486404741bd801e3dec0bd876f0cda06f42478f24809f19b40278b188a932c1c4d78b20871b))))) (q (q (q (ReplayFast.packedGroup 6 0x13b40148009000e065c0148009000e06f4136873b164e1afc0148009000e082c394877707820e0a008c029000e00441448009017634dc0de408381762c9c0418e5a851300a4004800710ea004405d8727037a1b0c97d421d89f6176c393918f25060e9c782420b963e0e4c47e419781062c9c21380bb92420e4c5a14083964e020c34283931241004605d81970176004452883cd19c22252008c0bb04da3d3c44a8011065a04e41ea41bda2ca11f205dc007001200a452883c1115a0e4c8f5406586920ada027c8990726298a020c8d311dd001e02080070012019c0328131025a13b41f685930b2200a4105804f01062a3405d840b09c23c9a05dd161017603bc28c836901f205a478281f51361013e270820b009e06f42058521082e2a2a105cc5918be2c441448a988177148c8ee84f90b19013e810804e81072d243428b4280cb10fc131404f9d2e2d0c026c64106d6208a020c131008220f40038029009a0d2c21f8f11043e013c03280830ff632ca032c21d06963c4410f813b0ff611fa027cc3718961ca42ee80650ee90136020883d000e0024014804f009a2cd455c822901750476271811c8177082c041c4e30171013601480070082002441e804f055e020c026809d19fe2c7a041c83d0816138c0148082809b0024026861f017618fa157c029000e0104004883d009e126c10f820b043b102c2718083823a020a105cd53041604ea027c029186e2c446258a990bba1ca411487790782339c1ed8d3305c901069588131000e01040048029043a0abc1898b35196631d434284f90e5a187c0274313843a0d540148264855f00a46258c37236e3162144c229209502ee114836b01750996641822d88fe33fa10ec02919723224106cb1b19fd038627c897b2381021661a8c4921aa2f12020c04100ce10fc97c890909fa4012026c9f908fe04ea020c0072562013421f8029010a40842908131005202e4070840b023a0102070c029236e30da042d2b1000e013421f800901c204c4042416591ae1a1a042c355005211fc04240e180524ac4004808502622c6a04ecb3520a62c42042c09d1b0e021204ecb4922c2317a026c02900124ac4003809d009a148481080b902620104342861f0c7a0a24114836b01af2a6405dcd2515490136003809d005200249588131009a11fc1aa8b1a809b06f402688e30d0a021662c916116850106041840b0081020e67f8c02809b04ec625804199fe30da003c00709da001c02080670106043c116804c8107161c2e4919b0a761424283842b11c20abc0b24041800e01040878067009a099415b800700520104087804d04ca08342c980d711920d5c05d8011063620c410e8407043e116a020c5870b9214ec8cd806709de10ac0708265010a02ea003c00700ce01041a185a680830104003858b1eb200a40418131087e0f9c1898c6706ee1d4c15d925d199a445c664437787ce319c3c8431380ce023c116c22d14f10bde6bf80c88107010404142dd8efe0082157c2650a8e0b720b7c3ef102d001e8668d5f0052010400486330106001c08780670b1605bc10f8255003e04c43e6840708b505be004816f1e2209a4499400781fe043c003408380ce162c04141bd855e3a5c5634193966a2c7c86a8aee8083064c8fa90cd0052042c7a381bd05ee087c2c78c671e7a010463a8c9322fa16941e083c502d60eec5ed40418012053c2848029219a163c7a38c6702161744096804102d616945958c6b20c20f041ed8d63057615220decf470b1e06f217bc031029e0b74775842b22910b761328feb099a02ea16cc54b17d50abe8748eb6837b2ac455c8aa522fa0f041e28a7f224641e208dc22924c901b622788cc809708a42e540298052012c004836f043e003c1cf839d1b6e21f2025c0290c66012c15781bd05b201b400784e10ede1d04009889f043e102c320406d8f3636e408d801b04aa01b216cc029080a05ec01482af037a10142ac85c908621d04543804b001e18cc10f812704aa34a433e873b1e490b060718f62837b00a415782c10e822a1c0de84e1113d0b06157800f05b20b0445d42d980520abc3a08a87001e10142ac865b0832101c2158c3d0cfa1cec74b8f24855f00a416c81fb00960abc39e800f072a097c16e8395073e220c3a0881f0c661c6428187f10026227c856807719e2069c23080ef0856061a16cc029001e0e5416e82d9055d0b762b58f7a85b3003c8bf82c1880e3e446fd42af80520c4a104c00905b900a60988209055e00a4270871f0012194c0078748855f0824414802885131b0424a924f14a909061ca82d914a6105c49d4209841200a400784e1022a3dea104c02909c600a40078741041231a439187490ac213848774209809600a4007858b00ce265c7bb82650176139446482af043e19820b7c7af056900a6025800f005205bc1048f6b09da002438f82c1073a0904773868e8413012c014816f001e028410482f704c713b4106c06725f213bc27e83568413003c01480a102de012c0fa859100ce05a40948107000e13b47bd83950d15001e033873b04da210497c80070cf505be007828900123dac32982c080533d1401484ed005218cc02582630026003c104820d01de05ba183d0f908f905be009821f02de18f437c861f06da29744a989a71681098e2e481f502160e94275420d8026) (q (ReplayFast.packedGroup 6 0x17e00880f1009a001c0148f6901de024c026805f06de08cc7b4800701e218cc0088a43005228f40f9c36f05820aa439d871b0f522ee44fd85f918ce000c52c405f802203c402680070052017c1fb80ef012704442348693147205e467f8a2280bf001c07880110c66290c0268f69058222341d44011809a03c4003802900be3dac2c2836f1ed204042cb80c3008a024c11981f304760042049c48706a63a9202fc0f1009a1e0c01484131ed203bc1b7821f048a08cc149822f01fa044411d80930eae04b43d982f30596017c80285d48127037c63382c91b6e26d403e80931efe116a117c293009a104c7b482c106de0aa47b4871b058e29641178a3c852701341b7821f1ed203c40148461022203bc14943438d9e0d0a234ccb918be34946444461800e01341b7802901e2087c6db8460855b07ec1568e4d03c2266a230c92507362922209c0f1000e00a431983a9043e0fdc0778045203a36dc20983bf07f705ac1fd44139b6e0b6616c841287ef3da402643a986de0132160c73b05810d0e1f38eaa85932f6c1648cff179d0ab60fd8d5880fb263403e8bc6852718f437b861f18b211fc28f422788e61efa0f9c5850186165c3dc416d9c8a05a2026c04d09da03c4014816d000e18cc697846883271afc23e416d809a0fdc07880070052064c27681f3026233f411384e1180218c427c816d1b220ab2113c1f523ea3d1c32f90a70c6233f40b5897917ea178c0514193809a13b41fb804d0052001c0789191026233f41138c0101f213e41488192844f001c07883f7009a07cc3198a43026233f401484e10d5e18c44bc85e30a023bec15641f3809a00a400380f103e630041a1819283e701342e483f70b22001c078813119fa1ca42ae8bf483271384318416d844e0dac50a8291140d0136078829300520fdc0988b1f166a11bc00380f100520fdc026829313c20a6c3448b430262064c31983a900622fd43ab8b1f166a17742e881f323ea45242c5848f02da18c48e48b2b0bf211d473543a9805203c41fb804d0526001c4f08689168604c40c98757163e2cd42ee872919fe1de404e83c1091e1342149c3f70262001c078846121de33f41d4829288c30fdc098800701e200a48c890ef19fa1774885429387ee04c425c404d81e2013400390ef07ee00a41498131163e2fd4230846f9a2a2c42230c10b0c4233fc2fa863a8527001c0788029009a0fdc149813121de2c7c39485dd17ea3e4467f8779080e156404e83c117a60eec8e18b2a8527001c07890ef005201344ac81e713c22bbc1e28bf51b6e0a4c1f1404d88de001c07890ef07ee118402683a9026233f21d4c0f1000e00a483083c10776211c0b5907912f1013600380f117ea1884014849519fa3d1c600804d068636dc2038631043e0ea224ac02901e2001c24a90ee8973001c07890ef005233f424ac391096d118600380f108c211bc35890ef0052464424a8bf51b6e087c1b5906f223a079c0b580730776474c1814495800e03c487780292322118423786b117ea36dc10f822706d60d9c500911d1296436a237c00701e200a424a89e114c6089423744b7a1aa280224ac029000e03c42798db717e911be6db847c88c31184003802901e211a655b86e31691118600380f1005245bc7668bf488b72f6c2608c9287ef03c40038a868237219c1c784e311bd03c639b80f102350f961f28f6912c602921bbc37710a60e4c49443ed82ba3d7208dd2b102350d0e205804c82371cdc003834302363da41b78233213a1d440528a3d05a31cdc2ce87590ea220dc7b48715057e23b43898f7108020fdc224827119c20b421a1d09d0e6e001c1be83ed06863d743a8855919fe0fba0a4d1b102924702218c6930e4e1b0429c4343a13a0fb400389d106fa21ac2b4875106850fb61c8800706fa1cdc2188f5d0ea215641f68da5074910c61c98870882b0e6c45543f587da274a1f7c39b11450fb61c98872849f21ec1c989da82374ac439b80070c66046c84e8837049e1d441d389ce87cb0e9c162837503f204f67b18f87015e04f21d3c36f1ed2044c08080a71ec5093e003837d0c66093c39b8353101e3d743a88559074e0e941c98342874f0e9c34983371ccd0e9e1cd839111050e9667f887286fb0df41cd8391114d0df643b839313ad0dde1cd839110ad046e10f80070c660dbc08d89c107260e6c10f836f0e6e001c7ae87510ab20d0e67f89d2858b0b14052c0a51d3e0b02052c383014a373218dc7270e5230c208dc11b10d2089c44142e582e22caa144c17117b9078e45889590abe2c7a0d4c1a905fd038655c889903c62512008c5f918ce3b52003c0110ea200443b88011107a001c004863301c23d642ac828911fe0c6c0cb82e501062344213431b800e23fc0cb82e5121e2edc95542e585ca18241ee92aa85130e4c23e8afd1f4e026c9438b1481c3004441e8007001203847ac90a90ab21d8c144875504da40cc2fd87370e2a1c447b843138d861dd2070c011107a001c0048f59215216242ac8763032e0c4c47288a711e6243c310872901c10c4e2ac800705ca40cc35f8f7d08da16ec2de851321190b9667f88f8855f0e4c58e428985120d5404d839319fe2c72144c083072633fc58c4197922233fc47d409b87262cca041c5b1165d0046008819709da001c0048029037a026c04141978022) (ReplayFast.packedGroup 6 0x175c57a8afc80fb18242eb8af500f901363a88027800600a47ac855919fe007e58b839311e9001e39b8715003e001c3138f5d0b3a1d843ac8e911ee601345da80270a9a3dc2026c7370b3a1d847b98e910eb2189c38a826d1fde333c1f980be800f1d44026809b01061b04393837d003e42a43b081fb213a06fc00383dd0eed001e8548763000e144c3bb87750782175c42e847a800f047c2fc86cf000e38ac72f80f711fd026e04d8910809b1d44026837703ce013439b8f5d0ab246c406dc3f507220fba053cbb5004e3dc2026c751009a007a03ec39311fd01367ac855921521d843b181bf009a33fc962404d8c12175c0268513206616e2026c8ff07262bf200fc003003e00a659683931215007e001832f21163d62003c31b0242304c3ba4003809a000c03e8029000e3dac7b480fd021a1e3400f823b014e1ecc09682cb1de1029e3c6862d08921a54023c271025a3bc2003c02900fa000c0268007075218cc337873b04120eac1c18215042604b4222804707a900a600184ed01e200a40268007000601f41d48f690222087c27086331486190431e861f204101f6001804d000e18cc03e873b01c2036c7b482bf014e23b422881391de209c41c1832d0d05029e7b482bf022604041b7873b0e3619bc12880a7070604e4073875707aa0cb455540e782721cec33a854f20820cb477840db8006013406d81611479036e070807d000601340038633139e1cec1cc85030f3615bc17c81a106de19bc05392670706036c10390ac81c301f439d8003009a03c400380290c66039c2c2836f1ed2040408983a7043e08cc077823b01be03d427080e101b103d65248a151b22138450340e7809a28f402680e706de091403e8f69058209bc21c800281cf0134003863301ce273a01bc881006e24d2073c07d009a001c3198f6906de0b0408c80a681c30a4402a40d9873623ba03ec00301e2001c3198d990235015e2438353068500de511855f1429000e02b8131009a00dc1b78233048a3da402b80e7000603c438d80070052036403e846101c20404647823b108605dc3d682a901ea0a84376841081eb220451c8a15257228ba070c07d147a013206cc04d06de087c00180f1000e00a4319807d01c2089c06c8a151b22138c50340e181c236dc156407d809a00dc1b782331ed208e402bc04d006e0dbc1198245043e3da4077800301e21c6c0038029043a1cec07a8f6b0f1a03f4088862d0476015c0eb85f918ce36dc15282a100fa1d5c3d988510f62452c1548dee80fb037c03e851f1b22047207ac21d009a00dc1b782331ed203c438d802905820aa40f98597018611cc51e8c8f057e03d20f9c58503e508760268f6901de03c400380290526087408880570d1239946598d2518b1087607880070052089c51183ff19fe28e210dc2651965069628885c50349075e62e8c871a4a32da08dc007009a0dbc0788029043e046c6db8a488237087c11740558736237a01bc0370262013401b82f3000603c438d8007005218cc08d873b0752087c0fc866f043601543ab8f690cea08241d580ef021a3c5c21a8f3300ae2d142d781d7171d01560788029000e0b6417482c9216e0a8402a421b806e3d14026411b81e200a4026803705e6001c31983a90cde3d1408d8f69075603bc109805707721a241e08e6520c232ca08dc0550d1239941168cb280ab28e425b8a22806f0bcc001804d01e21c6c00380290c660ea433780370e7a046c2c28f69191e08541098211070604e402a82df00620f5202ac73d02720e0c7cf805522561e2a02ac21d1f0a271c02a8b8e8237000c17983a9000e013431989cf01e200a401b873d043e001c008804d0c660a1c08d8f69043648a208dc3b105420e6c08d43b1926a280452483b1145d089e3448226806f00a400380f1009a18cc01b85851ed20e9c06180ef0e76015c3448e6519fe32ca01bc0070c6607e401480f1009a00dc34483fb0e763d8c05380451ed10fee7328cb312420fde2b18cfe802300444e542f388c204c43198007075219bc10f80f1005201342308f6b1b6e0b647b483ab01de0fec79942d981e200a400382d885d32ae455290d514fd087651c8a15148a28bc10e8a0081af035c55c42ad87362492117c63d0c3e089e1cd892081c334a4522405f948a280465a8a4880af28e450a8d25144500de4968a3907fe46c4511401187362262001c04d01e21c6c00380290c661e0c0088131006e16141b78f6902020114049805f11da08cc02b8a430d2605dc3d682e9047628e4517916d20720aa42ed800280af1c6c1b7873d11da1434119821f0b0a038417491bb0eb6015a070c6cf07ce375c77e87b713de3b1a02fc21f0c66029c128821500be4a34521405f86a6121c02f853f1555024e525839b124d017e6c7854d1d4a20fc8258884806f0044078804d000e18cc01b8a4300be0dbc11986cd1479017e00380f10c6600dc5218011089e01347b483a903f201140538ff4806f004402680371ed20dbc1198239147900de008804d01e2001c0148633090e0d4c1fb805f0126087c0fc8045263a029c4208643155634f401b8410812700a400380f106a6121c0fd8e4d1cce24b411280e080bf0d4c24382ac8023013438d80f1000e18cc0088a430e76017c7b5858506de3da408082bf074e0b042cb80c3008a08cc01082a9044d))) (q (ReplayFast.packedGroup 6 0x31f43ee808f1a2a0262047c34b061a000c41e8cbf09c6023c60e8c9923ee330a020c7a700f1007e00380410d6a1d2c00f404f87ce1dda020c01f000e013c21f80030b261fa402086c100521ca407840999366314a027c04f003e001c001843f0fd200a401391b70081013e958801e80833cbc65f4029934a31f2013ca831959007e003801f0ee2009c11e86b503ca10f48f98079037e101c44f820b037a010427c80290942409c0d64029808203cc2914027803e1dc400187dc80473c9405d401f800e007c011823d0d6a009c014807923e606fc21484a101be227c1058863037a48d40d64029800e10f40114027800e008c39b818f23e5008e00180270fb9007e0038023003e08f435a807923e606fc20384290052030c02080f30a4900a671f87090e1a1c4411e809923e610b435a87171eb2119c064910906221f12011c007087a007e00190190052007c19780230ab2158c7ac891a8047000c00f91b10051001e0038131014d001e02780bf0206029c0038c69001e0284001884b004616442e485f7244610a483e8113108a1b1c8be4113872a25d205fc00709da013c0038113017e0c740f2800f0e9212fc7668dfa8227040c0538007009e003c00189a50e46044c32b8c3f1365044e02780030ffe004c10f8003009e3cfc7af89a71f11029e00384ed009e1d045438003203204540538f250226003c20b8b30822b013c38f80032032003c00387490e822a1c0f2817a82270e543c7404f809e001c089859309da121c41a86e10d7e2fd2089c04f01ea001a081c4e1000d03d62f08a8681d7093c1c8841481cf2b344db838f1851033e5118a07145e409c5244083a38223d2027c083009e039c053c0a7019d039e02780070bc204c40de80bb09c2227c33391f7035903766658ca5185247dc666404f809e13b4003404f81061c5c075804f000e1784089404f809e037400380830bc2164403384e101ea322439480e70b9a07d418581bf0ec2186c1f3894081cf30a462f8c8909f22b344db90b5018e039a07ac007009e1784033812d1de20f9c13482b706621b82078c77707b61b82073c0770002148c4e284070f9903861ee9302809f001c2f08b27009e001c2f0820b01761cb406e80410d82078c87181ad0eee0f041e2884710e9013e00385e1041602ec396804f164e037402086c121c606b4270889f0eee0f041e283dd10ea4c0c423881e81bb020c0f280068107000c0038771167a45ec56084ed198a098c9168cbe800f03840418007150e04c41e94083800e038415580e1000e000c54390ef0106204c06e83df1802138c31880e723da03c44f08b1f013a3a1419a84072456087c5fa8031216e2bba078c6ad19fa156c7429181094a101c396882f07222912073c00310262a1c1ef8c0121de01dc07389e1163e02747428335080e0bac10f922a81cf434467e40dd800e038487780dd1802039c68a8cfc81cf345458f40dd800e038404184870006204c54384290c1e039c8f6863101ba0e3a063d035018e05b2073c58b0c1e10a43598a910b9e049c8c6816e81c3038407880f501c203c40018a830aea039c08a8e9b001e13a207ac1310ae903c607880f50d5a2c8c07080f101ea046435681bf02361c7c0078681073e051c214923b0cee4b44081825f0c11046e00e87170e7613744c486270916333c099837281eb038438f80f501e2003c05f900d04824c043b48b2281eb038407880bf0e3e003c07a80e70d0103d65988f250d82268407a4119872a038205fc7170e76103c4c4826d0c4e44e405f802281eb1c7c7bd900d152a30c40a3834e81e3038400190190262000c38f800f072a0c9c58b40e1800e000c0708cad01e21ab40df812910c503c600380e101e204c443140f181c2001c0018cad10c6039c65c8c75196e1afc3948003195a1ddc10183c5043634dc5ed40e181e203845df80f1000e000c07a8b3c81e3001c00180f1167a038435681bf02522c7c2ee8003167a046470b8b4314b611f208cc8b10ac610a40a4804081e3038400380f10d5a06fc09486ad04161ca42ee81191c2e02ec18981bc8233082c21480c323020102078c003000e31f42ee87290ef20f7430540e181e2001c0708003167a055c089cb43169248b453140f181c2001c078815701c204c40038b27009e02ec0de82991a6e21d207ac13122f503c6098800322f503ae39d840f04da033c3139139017f0e0c05f879501d60dfa070c0e101ea03c4003811319122a949168c828227038407a80e7000e33fc23f80f7a36e083207ac0e1000e1c5c1058b27236e02ec39d826d0c4e44e43ca8f7081e3126c2078129017d039e2c58147086e3de4530862704622d52070c0070006331463e80030bba1ca48db8779176e32fa053c26d0f5a04dc05f409b8c461a9a048cc83179e32d464340858122330c31186c30d4d020e1848a6280fb12140d2404d8d1a1b0494f4007a5621cdc38a8003009a1f9c3a8859d0ec21d6400386271ee6029c7484007800601343f387510e6e16743ac87610ec63d742ac884f107a0df4003871500fa3d8c09e8a8f189901363a8883d000e01348548761037e1d8c70981331b9901f603e81df1de61c4c30e8031010a020c183847d0eea1a9c3938ae8810b026c0cb808502920aba04dc393013646dc36092271115026e4748d1511ed01f603e86090107) (q (ReplayFast.packedGroup 6 0xc45ac807d857a2ffc3f14069801228144fb405f8c0615a446380670ab62e2436c84930dc20cc415c81d5046236fc0958f1a80af00247b5874c80ab06445ca81711a410126114822515c600244fb400d87a20032023c2290ff5010e23692f2806f2e9c91592931766490c5d6402d889e1ce418c402b9ed23ccc1294023815e02a41ac40158012085c1a08329077100461a0800f863e0ee2003c01b002a0952001c00f0262001c00780031ed2202c39e800900221c341b78045046e00ac01180990d89008e1a98022805701a41548faf0705008e20883db07c20b8c1e18d6d04ad00460038003001e0dbc7b48045046e010c3b64003801e04c400780070012000c3a88022801f001c0048011001e00ac4058e17005a1d5c7e58e2d138e1ef4473402d80221cec0158627000e1c6c007928b1c2e012411b8c9124ee12a47b4402b800e000c0048011001e2a0401180db01de044427680f0801f036c0038009005a202c1a980110e7600dc7b5802b0eb216741b7804705521044243800f058d011e3ab873b00120e0c5a28f851f26095a015c03701b600b4008873b000e1c6c53882d510a200ac7f7403781b6001c004802d10160d4c008873b05820dbc154802b0eb20b1c208859d006d00ae39d86270e3609bc0d98c9104e249dc5b782730a2a00aa01bc00f090d00b6016800701b603f4008810d10821cec02a878d006e0e0c22486950d060f346704037800e002401680db022203bc01b80f1008e004202ac007005a036c08880ef0012000c1a98037017e01541048006806f00b48fe8010805b001c01680110e7600241d3800305a2008a016c003000e002401180110e76036c077803721be17840758f5d0ab200b201bc011000e0b0413780030012008c38d89fb14b21d6432e402d8736020a015cce12049009e1fc8cec80230044003800900563dac2c28027073a0e7c0d7402786de3dac0048f69020204f4007871d0e910046003802b1ed60dbc7b48101008a009c0f48007001200ac7b5836f1ed2040409e8737004e202c11b84410b0a0d4c243809304ea00dc01686cf07ce0044346807d00bd00461f38011249e024a01bc007001200ac7b5836f1ed2040409e8737004e1104405823704ea121c1a980ef0b0a015c36783e7006e01f60048f6b06de3da4080813d0e6e0c5460680cf051e39da01bc05f0122470406c402b800e002404280db01e6092c015800f006e07a407e8f7b09da070a02acb45171d00de00380db005600dc004871f001e03bc3a4839d0d1e10bc2df4037800e00ac38f800f010a03cc06d824b046e0024088843903861d22015c07d000e0214079824b043e036c050880b001200ac0f4810501fa00da015c007010a202c079807d215a087c050800906a6121c36783e70686387c07383fd080600aa01bc011006e01541cd80a680fb036c00380f3010a08dc077880b0012029406b800f0186138416a8653017604b403e828481af029404280db000e03cc1258237043e03bc050880b0012030c07e84e105aa07a41a9848701ae03d4096807d0a1e1d4a07ac4a30d9e0f9c2fc8c671d51030e21286b300121f5432240a5810a1acc06d800701e6092c11b80a10012044421c81050b9e02940f487830ad902ee251835a814f219c19a838e8143021400380db00121cdc01c92b10589021600380090006028406180a7010a3da407780f1017e0e7436e8c7d01be32642f180bb1196307477d8cc2817743648be4085814e001c05080090006036c07780bf073a000c00380090142029c06d80ef017e030c07880bb135632fc19a80f3043e0e3c60e88cb010903ce1b7800681e3000c075839d0a5d03ae50d8a311a4a283206dcf69000d030e00380a1004e00240018f6901de044405f839d000e00245218003197e109c66240bf943611e451f40bb93860e7456040a7800e3d1401340a1800e009c39b83ed1ed1009e0048003003e008e1b18a3f0736246a00fc0090e6e0f947b48105027a0dba003c01f004602842c980070006029c013801f004602842c98003014e001c40e8b0c814f212c40940a18046007c07a4099826e3c6a013c6b506461922011c01f0046009c41e8a87000e04a44cc4027800e008c40e800700460264013862702522182013c0990262007c04c92b1004e028487783972632344a050c01f01324ac401380a1080a43bc07b8d12804f026401180070d6a009c21484210af902861268f548133001c01186b5003e2a1c1be873701323dcc7ae875108b2036c89086bb2329026600f837d101e2a1c0758751236e036a021c6290085023e40e8021049200ca021c137004100a635a862b046a1682013c711217a3baa011c01f0006212c011801f0006204a011c01f00064ac43f3401f800e008c00f80290382009c71f8041826e3392014c007004621940134023800e008c014801f0262008c00190188047007c0988007003e009c35a800b047a01043a891f3037e2c9c011889f037a101c21686230d7a010c25084970359010e54280c88083001c21e80278006009c00f81310fb9009e3a8801f803e13b40218007004e00a611e8040804f010c001801f107a00a40078537004d010e00f84ed011e007c0038e3f0c5647cc358834b047a0c0c021862900420ac4373831120cd023e00f883d0006001c3ee843f003e20f40018007195a) (ReplayFast.packedGroup 6 0x4b441e0911711560f1c44d8a5100f1030e06188a50af2229c2ed9117115615cc32540c38c6615cc38a86d90a061d542e186cb018622ac24f813703d5053683088a282931a8423e4147954600d20a0d0150c8d04fe361847c81b7036c571413d8c52168209cc0030ff104d61c480368267044403e41318efa0262096c7170c4904862ce8098809301245d3410d8e2a1c6c04c408984ce1a8a02ac23d0016000c3e84037800604844638ae300aa2e9c40589f7006e000c5718121118e3dac1b7824b1ed208dc956828512de087c53a8387066a02ac1c7808907922daa01bc003101629d45ac8f6906de043407e8237006e05645d9405580062b8c38d89f70242231c0968a7500aa2d643ab836f1e8a1e341a8821f16f62ec43108d910c7a2dac344869301e62ecc14688cb171234545cf40558006015484a8bb280ab000c02a8b6b0262000c20580eb053636445d840558746000c1e88bff1ed625bc38d8133173e1b7402a81c68267000c0f38bb107c60a84182412d800627dc0968bb3081a2ec2096c00313ee231c09682a102663dac4b74133800601241c784e316d504c67a28b7a825b000c0248db7176104860a2807c81a7034c0018827024203ec0698922824303ec069800902420e2443b4121871603ee069800301f604844138ad9073600244f6412980060e4c1cd8ad100122792093c75100f9048603e80fb000604841c9839b0ea22b5400489e882430fdc07d411f807201f207dc07d01f6162400180fb023a22e406988bd0f6a192c46291b7118104762b9919c81f701f400188b701a622f43a88d15117103ae320863b043e374a074c74100f9034e3b8807c80f3000c03c407d81d601f205bc741014f000c1f4409f80fa1dc403e8003113620dc39a88a3244a229a042c9db070a27c203cd2a5014d01060018b71070a0e245838009141500ee04f922b210210b40208079013e4204315928b007609dc10240798ea201e42bf808480f31d443d38079013e48ac216841b09da02dc4e5908119ca18ac38684570b6613c426e913b026a03a47818cdf029a43cc2588564816f1e9c03c8751013e48ac216908119ca292494580f30c3a1b0c3938a0723ee1dd43538a2f0bae0af441992f10316280204fc7a700f21d4405b8a49149625a407986bd013e489c4e540b792d202dc3a887a700f20f9a05bc03b01a609fc05b80032581034e04f8352816f02dc0698df7052a39b2069c2a3052e379a05bceab1be60a74734409f8ea21e9c03c803b103a3fc471e86b5085a3c6c30e862701e602dc069809f019212841028a4914961e2435e86a4813f0aec177827f013d034e35a881d1c7a189c05b807901e60c0415d8205013f29249218a4a807700ec3a8836f013100ee04f80fb00761d440f48098817f33346148efb1949027e04f841b01f63bfc3a88098813f034c2bf80fb00761d4467280bf0c8a1d843b4845f013204c477f90c3013e08842f581670c3503ee3a880d30076026400e801b255903d64fb80f51401034e3a88084813b02ac1908ed2811f3bfc09140818a86027202dc67b0cfe134c82a4057878a015a019c0031f15003e35a8717010e02040078efd0e1a1204322400f801e1d640408d311d12039438b8033014a107c7df89fe806702047448d3101ca00ca007c709001e109402d400f89c6003c0408d311d12039404380a5083e0f244ff808f22860652047c0811d12138c00782cb02fa4012007c0811a623a2407280871c023c7411e80a500460f24887800f0329020613a80d30ba6021c04780fb0372060c212808081a7021c2e986b50e2e138c08e80d3023e007400c841f079227fc30a861708021d5c7ed8dd8823f047404386b50e2e136430a90131f69034e004824701a5047608e8275011e2da424881d115e9047621289fe8237174408b86188233060483d87db07e1045616687fc822711d42d641038de6463a079c003088603cc0048a448203000c8bc40f785960bfa07ac72b0796013a079c003047d03c60018c7081d7002404240e78006439206dc96f01f22dea06cc00314d1035e00180cf871a43ac58f40c391520d5445740bf99ca48ca05dc5990bf1029e44d838910d502961248235004102860018ab48133000c55d409393a60e144f44091878a2802042c0030e99020e0a0813f01522002028c5d11a1a160467d850900a101f6001865880d3000c01a405f8006110a02bc6bf0b5a1dec2cf87e0806f2ec435f82bd00be2dac01b805680bf2ec415e86bf0d4e49743118ba713122eb202bd25d174d00de01b8b9f0d7e0af467482bd08da11d45ca85c11392212435387750df2175c70483b2806f01f453a805712de01dc40c8083006e0cdc4fb403780fa015c4b78a75103211d45ca8f53080e11b43198603006e0af45ac805f0c0e01a42eb86450c9208c41218c790912062c672405f80fa015c4b78a75103218cc7a98407006e1a8423a8b950ab2017c5e98b7a806f479410f803681070b9c35086e080fb020c03e896f214215641c889f7001608f45d684370d7a017c5bd408390162b8a03ec6b5092601f45ca84a1037e27dc19e86e30d1a21843138bac80fb11d424b8f2d080e3dcc5d6405780fa015c571407d8c0600c45ac807d14e901a63b48b9f00d22b8c30385d7010625bc40c846d08ea2e543d085b716f613dc295408385b6)))) (q (q (ReplayFast.packedGroup 6 0x1a407981470d0a029a0a9c7170e2a1c6c02741478e2a051c03e4149870600d20a3c7150e3602641a38141825e1e2a098c71500f9047e1e285db0b46463c08f86f502920eb2090c80b007504060db9059037503de033830a81db1df4356882b0efa118c78740ab839e250a02ac527006700cc14180550eae1ad40c784c719be0a2c2f48d1b0075015627680330506498201dc055013100ce00189df006600ec35a80ed015602bc16580f7020200744cc4101814a0ee4572818109c641a2076c033031e1ad4098834080671ad408086471c7e1d5c090803307760ee44cc80ed1b1a49dc10b412182024b4c09081410efa1ccc8fc84bc828338fc04c412182024b4c35a8647103a04844cc84c903020efc165817705e21d8c0db81cf0f15048608092d3083648ec1bc86b502821aa440e84ed0242000c8bc8a2b08aa423c07b83d7131e07840a34121a5a6106c35a8141103a497a080c6b50c4e04041dc812110ca054c098c13102ed054e080812110ca0eec4cc818b260a1e9c0f08098824304043d183ba8203040431387090e221aa43ab881d09da1c5c1458bf702421d8c3be85b7028e2f3401a8152828f0a2c05483cf028e054e18781528243189c14587090d6a1bbc1a5812083cb395c46b90af22aa07f20f1c1e50012078c58c41e5811e28720f1c003070a2e0a0f0c75725de13b42ea41d788421f0431586450a5a191a094c7391b7e113c41092b281d7002407340a186ca035a047c389072209f4047839d006d023e07d808f01423d1400187510b2a34ac3da8b9d16f234545c3408f8142000c04780eb025222d48fe8b6508621a343608b63249e202c53240eb83ae03ac2ca80fa83af03ec8fe8003067a075c37140eb884a48cc3848f5c811f03ec00180a1011e3d148fe81d703c2109c5d0840b01d50786001842716e9075e349868d1741023e050803901f616541b78f0f1eba092c3b087091ed23dac32280fd0836023a050c3910006016403c80a115c647f42ca8add0f6a2b843a88d2b15aa46dc06940a184fa02820dec077223d06c6327869c820b06f408281b10a0e411a0dec42906ea092c11b809f1fad06c62148187a51e01f20bfc9b70d7e26d20adcb0112b201dc531415398ce37c407941198b8e1d5438d81851a12055408c82cd18f2076454d893f24d105161c280d281eb004c02040dd8012069206ccf6b00f901be8fa807c80b30e2c0a280fa801b1d5c006404f81b206f459e403f9e8e01f2015c2e515dd004e08e807d0fe2140c2ab80132012061c4d7928f0ed20884015803f00b2054c014804f03621b2202cc769088e078c2da804f83620c0a01fc067121a004c8048f4700ce1da4015818701fe26bc0a988e10f8e2592015c02b0896004c80487630a064a3c45d87f11aee1944987402b8ae2004c0c3815b08d5004e0f9802b00de4af49758f470ae201643f8803f00de07cc21485030aae07940018719002635fc10c80c90ec21da4241815b0ca20ad404c401380261cd439c855501e607a404c835500ce0374750834b03ad00fe03781f31e8e00fc39c804e807f36e42bc8f470ae21fc40f980130a06155c276815b025e172400d81e500061c6401f8d7f04321d84161828109b6154c17d817f040a00bc46680f4809f1fc400980030e3a1cd45ff84ed009d01be20c806f083214c409581e083e7079420c85030aae1c640f98f210a8107ce09587350832140c2ab802111c208cc04c41e9974e32b464c8e9317c10766727802080573d1c3f8800303b200ac0f9872f03d107ce20c81d9005607cc0ec84191e8e1fc400187c1059a28ac4a187ec83e7140c2ab8f470fe2000c241876901920c941ec82cd0a8107ae51588248057076420c84290a06155c7a387f1000607ac2418df90ed204ac89b88e11ed2094c01582131f1a34b441241eb8ae2467420c80ff0222238404c41e99f1a34b48478d4d05f507963f880030eae1d543ae9009239200320f0c1870856008201fc03f002e0bda0a8c1e102a1078e31490c282e7187c344817283af0bec83382b283a300240e141978d2203ca093c38501f501662828f7700b1047e2ed877a81d3074400fc127003e4194074401f81d2049c08f926b10e6007c43684ed078e418443b4127832a000c436914510f903a60748880823f01f43b88877023e156409383a4823f047c438807d10ee065c0ca91f11a2a21ca0cbc07d024e21cc325887b236e21da0cac00313ea065c5258195146e1d449128a2083ab000c4aa41d1800627320e1c00318590706001892a837f000c60c41bd800643220d9c62f1ec106be00d8200835b000c91841a5816e2d220d0c0030d35025e04b9292832b068443f838b032906866958a4b032f000c76e4195800627d20c8c407030d063e3ab86270e2e1ad440e8141117d05ee15d8eda82ef0bb410786ee82db188c6da40d382da2cd40bb91fd01a505de0bb8b33165e000c76c8ad882ef05b459a87b50b2a034a0b6c74102cf000c12d416182c2000c4f6838513ad0586001838907222b6207bc34501ed04d60538365001204d452541578b2201f20a6c067013104de0fa807c81870c5c0018b588093012453a409f8b12162c03e4079826e030c04f88af007222a43b88078818704dc3b880c2826f03a445840c381d222c43a888a111463454453407981d222c445380c3029a) (q (ReplayFast.packedGroup 6 0x65202fcecb12b1010e5d98bb1225a2daa002c36500fa06b4002865701cd001603e8591000a010c0d6807d03ea017c744817d09b201ac1a4905080bf013c1b281390816000c03e8005035a010c2e681f500be05f40338c8d053e04bc06680ef076a01c202fc043035a0d9402781390816000c03e806703ea05a43cb80ef11e2446400f404386ca01f405080e700062ffc002807d009e0e145ac81f50b9a0d945ee816b191a06dc74480ef00e604e420582912232127427b8043003d003600191a6800b001403e804f0b220d940d6800d03ea2aa40b487fd01890036001800d003e23c4046400d8216039c07784fb0522138409c400586ca01f400181ad001a1d843ac878117fe029c05080e7000a03bc06080bd003e42c488c822b00bd0306001807d011a06b205ec0e7009e272423684e1235a04e2002c1f50b9a065c3cc81b50dd6060c00281428143429c060408d83ea17344c8810709de34e427080bc801b0034001807d035a07d42e681570c3617cc12e400d80fa06b42c8800300fa07d42e6861b011a05dc01a80a10f3210ec006408d80fa07d42e681190bd604043cc80cb095e041c046411980fa000c033879681e3171c0c28d09108e07746f182cb023217b40fb8b051545013e0788009009d066e0e880d6804f009c2614197804e139a0c7c0271f7d05de013819a82df009c2ef4153804e420a0a6c02708e105260138664828f009c3314145804e071a0a0c027108504ee01390408263009c77e4127804e473a087c02723b1043601390aa8143009c81d4089804e30e2037c0271af9012e013884c807b009c8c54035804e1daa015c08f086603a2014c0290b124a247ca402980fa13840378035021a007c00184230b9e1fc42c58a5f022214cc07784f700521acc35b80690056022401e804b06da0d74061404b809208a431b8669154900f62e5804b007a01243988aa48113034c4ac8aef247e2c7a01ec5cb00960124565835d08a500ae6618b3d13562f842d58ac0805301a401a8a5f022201bc08680030056173c211858b0a6600a452f811100de0434270810f02de11b427b801f0fe2059c2d185d9014100a652f80ef022213840378035021a007c00187f100d200ac0148089007a2d643988bce811325bc3988994807b05c41c2906f173d00ae4ac8aef15c600ac7e94029806a000c0348c2b14be044420e8423005201a402785cf0b1614cc27b803d01fe0d7c04c88e101123c14079403589c2000c01a807d021a1fc463380031092007c21185cf0b1614cc27b8aa10b49043604f8d2281f7171400f40df811e356a03cc12700f103060858798803f030400f87710341030602c80fb003e030406f860100f103ee00192570182180406fc01f01be0514060801f01f62ca402c8079003e1d448fe8b13236e2c9207dc38501bf03040018b8b17222e4c3cf875116f9030600f81a0817f03e41b6821f00ce4a4c0d7866a816f102c4a88290803f02dc001801f105a0024060872b011e28941e387790ea2285a00fc0b7003e023c00180be803f180400f40bf801206544f58ed9145102de00480bf016d007e004808f01f60e2c00f40c1811e27aa05fc0030012023c0d140b7811e28ba04ac009005e000c35883bf02d60ee43ab801114560bfc27190690c22342451c8a2f118633d2017c6b1077e0dd417e8301069a06ac2718260804f04c401387150e360532013c003026200bc013875f0e2a1d9438d809909e213b426e81670dde0adc19580950282063c0f440b3816e238a04ec685032d00be01780270e2a1c6c0988f11013100be017809d043e02cc38d87170e2a1c642358559009e04ec07340b380b2023c017809d19ba009c6c280c120da1e74380810d000611746d682b71b4e08446a787471b621b6c0d880b2813b1c5c38a871b013a029c027805f00d21a140a9409d821a009c15b845704d63384302402f821a101c38a871b005e0274270816700d21c5438d871901ce1c5c02780a7026202fc6ea868501e636fc30280d708ba156c6e540bf8e2a1c6c38c80e7014e04c401380b31b7e181406b845d0ab6362c36d8dc681671c541f340ad80d20f9a017c027056e0cac108802f0d76101c38a871b000604c413d846b0b2236fc0b3919501ad027638b87150e321c6c02780e7081604e2017c027056e08440018d4e804f1c5403e810d028e027426d80b1015a02cc3b387170e2a1c6438284dd098e0524802802f1fce18142db8069004e03cc06f8c6702a61a1405f41498ece1c54382844d0996134c2db806918ce0f9c6e8409d8dfe072427784ed013a05dc48488c9212e05220bbc1c90b221d9c3af8176813b07242c884ed09de1d9c3af809d02ef0d240ed930a813b1c0c37f871512120d5c464837b212e437404e8176839307240a381e0839301a40f991cb06921c540a385ff0006250c6cd81c917fd07ce00180a9015e051c3b387150e0a07cc0e78d61215e0eec2dc81bb0e2a0dc46cd41f3828e07840f4c7150e3607a406b806920c22ffc2a883dd1a8107a638a871b02cd078638a871b031e059a0ddc06918cd063e38a871b0bba035a0a3c71500fa051c0c781470e064a44199812f09aa3f3a0c7c71500fa1c14520417787060ee45ff83e71b41054e38a86cf07ce37520a3c15302ee1c5438d806901e6051c05386c10d9e37520bbc7150e36) (ReplayFast.packedGroup 6 0xbc41b78005004d00f6034804f015a4972010c07f0086048405a8043020604843c1803d0776010c08181210eae029416682f5036e06e485f81cf017a0954124803b023e041401040bd80d211b481f80f30e76063c90a848b017a00865b481070041029609083be8087010c05280b580220eea052c063009e01a4310807f014a010c104847523fe0efa052c04300d21afc031804f00c20efa021c043016a1e0c0a3820702d60292021c003016a094c90d8042816b05ac27180a5040e08f41e3927522fa0762052c06908ea33d4865927d01ea086203fd2590291018e405806300d2009c0b680630eae048408180a5096a1e0c0c5822f0c2606dc03f80b505960efa0b6c00f035a029c09c800b01e61af40b641d98416004c10a40a58206048412a80bd003e1c4420086b503b202943fb85a084ab0484081824c84a7135c2728a3304a602d46a6831f1e39094e0be930d1f1e3a22125c6c1032908c60d1840d0439067610f8d6b009106460e38077042102de05b804e827f04bc14481c8818b1afc104404b827e012a017c0690c4218fc24b802e811b0284076853480e701cc1254081840203148ae407389da064c06981e70462080c039808120de03bc047819100e202342ed8d0f24ea16942ac84ad03f5023606980fb0d520234129860c8323034c0c9802703ce09540d040818326034c01381a117aa0832039c16b0462080c0c980d303ce009c0d08081032201cc07d81fb049a007c27b82530d52147c0d2819d233226b466a41918322034a12ad199000609061e382008323176c0adccd904810206013819301a6079c0b5820d02b606440398081012a4174122408181a6085c04091b08323064c06981e7032238cc10b41918326034c0f3802702b6069c077820d032207ec87b819304aa034a0c8c193032209562cf910a8323064424e4231804e0e8c001820104623b92129c09501420202128c5990bf9093e2cc848c803f16e400f424d8b76007a124c5bd003d0916244801e8313062400f422f8bda007a0c5c5ef003d06162f5801e827f062c00f4121830a007a08fc511003d0416289801e8207171c00f40ed8b86007a04ac50b003d01e63aa801e80b3016403c408981da048201cc039020900ee2ff8d930bf900ce04f8532804f09340d28033049a069410182490d6201a409f80f30112007c0138089003e00ec0278621012a091437e83610481025612681a5078a034c830821704921ac401d804f0de61bec3bc83af21b6175c0b582bb0d4235bc80d820d045e474404a4089878a45f410b808901a6040c08f408984921aec12681a50d62004c0fd84fb0f2602240a28193197a0832126c6d904970314124c00322ba0802123d0e3042d0916395824080ab1ca411f403b8076002c02a403b807608ce0348d3701e500ee101803b09da06941e290b101e6002c04c403b8406034c01d81a521aa085c58480030465090e01d804e84670e04079403380d21d5c019804f0c42090c0c98245057608cc00f8d9d041a051488680d28467090c019804f00d21ac427180270466017c0fd8d91043e471404c424580220ee2121c011108e007c3ab86b10112017c0fd80d31e120eea120c003040108fe4018d35093108f60018210846708cc11dc221041908ce1b281388443002411c420f832600240e041f7870a07520f5c0ed0075046e00681a081e30d7c1ae81c880ab023c0c1402f841a08a41074011805e00a4001802f09da017c0178055009e01a40fb86b106de004408d821f23c500be0fb86b1005e03c498782fc81e3138c017821f00d200cc04ac04f02723644073402f89c607dc3ab83c1012a00bc1df821f048e0914119804f03d603c40c0801f004201a48be823b01e605bc1058d91044108ee3448d2883d707dc27186b10006004600881ea8473023c0d54237811e07a20fbc32509e2137440341bb870a05da031c0630065033e047811880bf059c01d804f019e00a4009809f0376170c28280691a1a2f4c36580ef080e106419c82d71aa60b740b5906f00bd06ee0dd819b003e07dc03440cf89c6033a11ac3850391033e09c80030026033c11a8069003e06ec0ba42358b1e01f20fbc5011df616a41034069800601a40fb4157801603ca034c08f070a055c004847c80bf01a402f404380d2010a002c06900090036034800c812b01a404a415b80d2056a06dc06901b505fe034817e809301a402440c380d2030a0a8c06902a104d60348134806f01a401b40f380d203ca048c069012108c60348ca0845f01a47fd40b980d202e2116c069090d089e0349212844301a461b421d80d2322210dc069171108660348c74842f01a458f421580d22fe2108c06916d5083e0348a8a841b01a4580420b80d2300a104c0691851081e0348c14840b01a44bf420380d22bba100c06915c507ee0348b1083ef01a45d841f380d22dea0f4c069147107860348acc83bb01a45cf41c980d22d620e3c06914e906d60348bb2836301a44bb41af80d228020d5c069140d068e0348a22834301a4531419780d2272a0c9c06912b1060e03489e082ef01a44fb415780d22922097c06912dd04660348a14821701a441c41019ea6101c05f40dd80d22ec435f8bb2819701a456686bf159503160c981a481830edc8b840bd95ea007a050c505003d02362db801e80e7406c00f407181ba))) (q (q (ReplayFast.packedGroup 6 0x71402f405d816a008201ac6bb00d200840088031009e01841dc4021800601a409a8021002600c40278621109208fa010c003026a00c402780690c42008435f8803057600d401391db1b66468c07c81bb00fa01341e083bd02d60f741f5404d9aca1ddc07986f3109208ac2914035801208fc3958034806300c4405802680630d9403480991a6e055a016c095003d00060008031015a1da4016804d002e02b435680690d6601c402e8075800602f202ec4fb1dee05ac02e4071802e02b4356813480bb11d408989ad19d10136026801303f60024067404d80260d940738001002e02b4356805b00621da401680690d661d8403e857b03ea186c2eb894704120314913402d812a0614090801e80030004276802c808b1be431f402d802600b41b280030002011406d812f03ba079c0d384e30321012e0348d8301e501161c2802c80030004075802c8003000c016800d002600b41b2804502ce476c1c280db03e60cec02584e103220bac03e857b06ce0002025c107013900061b2836d0452013c09c80c700ee4c0c05f800103be03dc98a4045a3b6180c025835d06ca039c03e809901f20112025c6d906ca036c19d81e720de0f8c0b583c101624474025836d05c2067404d404b86ce05ec1de404586da087c114804f02021e9c09c402d846600ec3ab802d1e0204b2016c757007605bc0168009009e01a40228047081a4514227817703660eac03e4047832e032c95b4045811e01c201fc5d7049900b6276803b06de01a43ab803b046600fc0278621002605bc39c8009043e07e431f8407005a0254087844f08d6138c2ac857f01720544306402d8f0a00b416992de807f05bc945862702a63bfa01dc0730bae056a01ccd5300d100be072818d08120492016c01b1e66084c98692de802700e400987a524764c14315804501c60562009c0390ae200fc04581db002636e441d80ed09ba0942009c047007e022c281857103b600e42278739000601d408e804f0052004c01680e30f5e155c276846b09ba16cc2038531005e00ec025818c808f00fc02385710006140c088802c808f00fc0018009002603d41ba81f900b900fe01f8047043e04740998374808f00fc08e804f01e6187c281863f080e061a01fc04d023a03cc01f803900060474004872700a613b460c804701da176c52d8068808f0474009804f2012101c023800c80a709042948072807f047401f40398026047401c88bb0d32101c027805301e601ec004810a80f7047401c869900a603cc02788bb080e040a029c039020a15c408e80030a0600b44b680990a0615c40018105005a03fc03a803912da1e6c22787390b92208403d40398ae200e439c844f00a610a404b4053820a15c40018503007200b408880750f5e022c009802900a604a426380d080a7140c0018039020a15c40168111009b047404c4039823a004c2b880030a0603cc029803914861c9c027861f1d2e18f420380490a6603b4026824b0d8205cc0f0404d84b21dd42ed81e88073014c08e80f3020a03bc2b880130006140c01c842926021da4026809d043e22cc09e862b0165041e0e3822302ed02761b6808f06ba05da026c1a5030601340d04053820a15c408e809d26023de43b4805303ae01f2059c7c100f90276004811d0026013c08280ef0006027405981a5208606d204ec0f3009e02742134105823a004c2b887a5101a013c20381050012041c079810b8c3e18fc1aa80b2820f15c441d80ed1b72022c0ed84c704a1041608e807d0ae2047440684070f4a03d402780f30207290c74b40f58ae220ec3ae880d0856140c0958140813703cc04d806881d70d9405340c182d604847e98202816304bc0ee80db0322447203fc07f0ed202b408180c100060dc405840c181b2174c09c40b18ef21bcc058407f8b9a040c2ed807f001208da03fc5cd00fe040a058cefb00d102b6051800300d2016c94281b507120e1403840a38042049a04dc0ad0135005e0108017006101fe2ed816680db482c10d4035811e05da00bc06d004201fc01a86b9024217341dd83bf24120c9400b8d17036e07bc26f407f80fe001411d407f800a01bc0348475009e016c03f84ed0146354c11280710d7e3df2051c407081622ec01e407f83a2085a037d02700d1016e010805b0012046a036c0210ff9016e010808f032d00f607580ce806b048401080350e221c24037403580d6040c010803504920efc3c280211e6e0aec385810d0c8e016c01e403580d601b43ab8103006a008403f801f110e184c0db83bf20923ce46a683ba80ff01ac0368021023e0efc9048115091501b63ab810d02060084058822f003e095438884cb099e0efc68f878524120aec09d8647007901ae010803080c7053c03e40438422223c105402180d2010c010806301820f04090817d02d61d5c0a6800322f20f5c4a192e106523c74127806b00da004c424849880db0b6c1d180bd0d7e11d40518bc91d463a6474585e70bca042c19f819e80d7010c0108063018205f400189431e3a0f5c1948757029a45e497083c1030204840da820900d611d41c2903f004e03cc0aa806c80d745f410e406387720084021812102fa1d5c0a68063009e0aec034862100fe0b2c03540bd818a457410840a5859e0842021c021026e010a03fc6a71b3a0312021c0210b9a06dc0318021077e) (ReplayFast.packedGroup 6 0x7c000800700ce002400592cb08ae13143e68687003a00644ff81230a39002e000801f0042008c015806708d6002c0b180250285002e003800b00ce11ac06a84d70956073400b876125da01941538c948017007c01080170ec2001c005800507760ee40e58ee32212019c0ff400b87a228ac8bc8f8f015642fc0d481e4800f0084000801f005600140118007121200240af800b0285001e01080010056002401680070a3500b6788800c8057008400a80170046001400f87090ec2191471f87c303e1009e1c28b1c8003467400040238f6a0002010cf590001007e32680008037165400040179e1e000200acf5d0001004e0478003012500463a88000801b002402c400b8036001c3354009800600043a880010016003c0068a2b22f2004c3da84f500523d740478009032a1c7424c801080270004007808f001600242ca80e900560e2c0094011811e287c51a8d151421003600080110b2a180469c808f001e002400b80150f2e03347ae8f0f00461c2c3b1801f001a304200bc0090ce23da200ac011001e073406a8f6b03f90046047800b001203a49618010802741844f4400b8006002406f8f69001600041e083bb233a34e2008c0831c96052a007c7710001003600485e30bb62862005c15d074100163258001801a000400280a101da00cc0084005802200040098005001e13b40cc80bb00e6002c000801309da089c87180151dbd003e00280010026005c0108247000a005c010800100260e14871800e80431afc03440178002004c10e806f04110056000801300d205d434f80030085004600a80270022008400b8811006900460088021002e00140008117013e0142010c01500420f0401385010bc616940b5802d00120eec0478090805b00841e38011000a000c08d81d502720f6c024838e804f00841e380010026003a010c0150002004c8be819a8023009c0018021070a0044017801480430004001807d01b21d0c04c4015806e00840088001000a005403e4021800200c400080a1005a013c00280010026000c006811b0042059c06b8139045207dc83083db071d00b60278001000601f4006811b004208a40164037800200c60508062804f0034013402f86e204fa016c587233621140778407008a0db2010c00100262124029400d80023d1403e400b8002004c06b4005805200060168135007a002c002802d00020034107802d000a002c01e8001001a01a435f915d00ba00141e285ad0eee1dec23686f50bae41d4039816b02e2088407d824c801b01a400686bf00c203e41b2800300fa013404c400d80d206c40bf8205078a1f8402b85ad0ef605ac07d846d007d0006034802d001601d40068009000a00f4016802100021384035803a801f000c10d400d805a003c005800d0471003e010800100d2013c023862100aa08c2006c9890465002e01e80690d7e002c006915d00b90036016806900420004006849900062122006c069005a1afc010800d001208b4370400d800a00ec0168021000a003407081f6801701a435f83c5011e12642d681130ef61bd4394846d0bae41d40b58245012a068c00480d6800b000c016802f06ca029c0028069250a016a002c02f06ca039c01780f100620dc4002838500be071a002c371005a00c401780eb070a002c108800f000a1e0c098807900ae01a2005c0eb011e05dc03e8b0901e6002c027840b01ba00e41b5804c806308d4017c02d01b20202016c02f09da00c4069803b00fe00dc10190d5042e000c1008e9319b203040164031805e00c41af83a30096000c1b8805f023500c602584ed005e00c400080e700d706fc68a80d680970044018802f00960d7c86d82bb013207ac746804f043e00e2030c00306e1012e01780e700c201fc01b802f080e01ac10183c500da102c0278e17009501b601784e3041901ae017806b09c604e4205824280d700bc030806b005e13b40b3406b8236180c035840700da087c114922b009d01b61c280c300060da41b8805f03910186030806d09da01c4017811a80e300bc038807709c601ec0de813880f700bc0fb4077832601cc0f385d70c1501c6017816680db00bc0734061805e039c008802f004e00c401780270d620d7c03083170132087c86d834b24710186017802701f207da016c5d7005900de3ab80a3002e1d8432a402f8012023c03e8119005e06ac1b78f69043e03bc07e84b3016d00be004808f005e065c1b28037078e01840d780011196070c0bc8cff03d101861b0805f9b0201a2017c009011e04641b28037078e1cac03e80110d6202243c681af009e00bc02f81c10ef24b644ee85d702d603ec08f801e80bf174c0438109037205ac96c402f80120d440d5840b1dca0aec01c821f184a032200ac0a101da162c0468533083200bc00a4033885200ca02ec003039100d61018031800608d200ac249242a007a008c021002a00441dd818907720b2c3c54015800601740b5803500d20084018805f002a018400883b90576013c253925d0d8613fc0798477041501860108757028a00c4027805d02d601a4008805f07720aec31086ab00c216941138015006a34dc23b80f280c31bcc28084fb0b3601b400981f32436010202fc05d02d600c4027806900421d5c013805f00c2051460c85db2506039a030c62100c213ec07340619dee029202fc0210eae)) (q (ReplayFast.packedGroup 3 0x24001808f0026002c0b091b70329002e0478084800f00340058517002e1d8c010800f0022001c011800900ce1e5c0b481d30616058c00a84ab036e4c5200ac023001e058c05480af0016145c0108011000e0014004806702d2074c3e68279138a3a241ab400b802a1c2c00b87630042004401580050046002400c8aad0a66101c0054019802a1c2c00b87630042003c008800700460064014853302c611943cb4019802a1c7400780210022001c004804100b21774033879703a62b141dd87d30ef1002e0f1800b1b0e2e041c28b168017009c5c34007801a008400f802300ce001c0f6802902c9001e0108023000a) (ReplayFast.packedGroup 0 0x10012006c02c4001803e008c0028001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44553 : (runProg 6 (evenMask 217) (s44553,get4 s44553 0) p44553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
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
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h58 h63 h64 h69 h75 h89 h94 h96 h100 h104 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s44553 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z810 u96 96),Z5113,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u65 Z1703 65),Z5722,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2453 u127 127),Z6889,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨Z288,Z4766,Z288,Z288⟩,⟨(R u28 Z972 28),Z5259,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1898,Z5808,Z1898,Z1898⟩,⟨(R Z2664 u116 116),(R Z7610 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z472,Z4877,Z472,Z472⟩,⟨(R Z1127 u94 94),Z5371,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2095 57),Z6092,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2950 121)⟩,⟨⟨Z631,Z5012,Z631,Z631⟩,⟨(R u75 Z1387 75),Z5475,(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨Z2278,Z6492,Z2278,Z2278⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4299 u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z873,Z5162,Z873,Z873⟩,⟨Z1746,Z5744,Z1746,Z1746⟩,⟨(R u57 Z2512 57),Z7002,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4789,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z988 28),(R Z5281 u117 117),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u104 Z1951 104),(R Z5832 u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2735,(R Z7703 u116 116),Z2735,Z2735⟩⟩,⟨⟨Z490,Z4896,Z490,Z490⟩,⟨(R u71 Z1165 71),Z5390,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2160 u58 58) u170 170),Z6260,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,(R u57 Z3020 57)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5038 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u28 Z1414 28),Z5494,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2313,Z6598,Z2313,Z2313⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4641,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z905,(R Z5183 u117 117),Z905,Z905⟩,⟨(R Z1790 u36 36),Z5766,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7423,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z340 7),Z4808,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1041,Z5301,Z1041,Z1041⟩,⟨(R u7 Z1997 7),(R Z5857 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z2830 63),Z7795,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u75 (R Z544 u67 67) 75),Z4932,(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨Z1205,Z5409,Z1205,Z1205⟩,⟨Z2200,Z6338,Z2200,Z2200⟩,Z3071⟩,⟨⟨(R u7 Z713 7),Z5066,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1553,Z5545,Z1553,Z1553⟩,⟨(R u126 Z2377 126),(R Z6668 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3500⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4746,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z942,Z5205,Z942,Z942⟩,⟨(R u100 Z1853 100),Z5789,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2631,(R Z7488 u116 116),Z2631,Z2631⟩⟩,⟨⟨(R u1 Z405 1),Z4859,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1082,Z5324,Z1082,Z1082⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6008,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨(R u75 Z579 75),Z4957,(R u75 Z579 75),(R u75 Z579 75)⟩,⟨(R u57 Z1248 57),Z5457,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,Z6416,Z2248,Z2248⟩,(R u126 Z3201 126)⟩,⟨⟨(R u32 Z770 32),Z5086,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5575,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u63 Z2411 63),Z6793,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4031,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z819 1),Z5148,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1717,Z5729,Z1717,Z1717⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6894,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R Z294 u69 69),Z4774,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z976,(R Z5264 u117 117),Z976,Z976⟩,⟨(R Z1919 u69 69),Z5814,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2670,(R Z7621 u116 116),Z2670,Z2670⟩⟩,⟨⟨Z478,Z4881,Z478,Z478⟩,⟨(R u7 Z1135 7),Z5376,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),Z6112,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2955 121)⟩,⟨⟨Z641,(R Z5017 u117 117),Z641,Z641⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5479,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u100 Z2282 100),Z6512,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4403,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z882,Z5167,Z882,Z882⟩,⟨(R u100 Z1752 100),Z5750,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2541 121),Z7078,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4793,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z999,Z5286,Z999,Z999⟩,⟨(R u104 Z1961 104),(R Z5839 u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7731,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u75 Z522 75),Z4905,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u71 Z1172 71),Z5394,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,Z6280,Z2164,Z2164⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z680,Z5044,Z680,Z680⟩,⟨Z1461,(R Z5499 u117 117),Z1461,Z1461⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6616,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4683,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z909,(R Z5188 u117 117),Z909,Z909⟩,⟨(R u100 Z1794 100),Z5771,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2610 u116 116),Z7440,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4818,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1049,(R Z5307 u117 117),Z1049,Z1049⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5864 u117 117),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2848,(R Z7821 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u28 Z558 28),Z4941,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1220,Z5415,Z1220,Z1220⟩,⟨(R u75 Z2219 75),Z6352,(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z725 7),Z5070,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z5551,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R u126 Z2386 126),(R Z6696 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3517⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4751,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z948,Z5213,Z948,Z948⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5793,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R Z2635 u179 179),Z7521,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4863,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5335,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2071 104),Z6028,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u104 Z2912 104)⟩,⟨⟨(R Z598 u92 92),Z4961,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1291 28),Z5461,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2255,Z6436,Z2255,Z2255⟩,(R u126 Z3207 126)⟩,⟨⟨(R u32 Z777 32),Z5093,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u1 Z1666 1),(R Z5581 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2420 63),Z6806,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4211,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R Z5153 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1734 u36 36),(R Z5734 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u104 Z2489 104),(R Z6899 u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨(R Z298 u69 69),Z4778,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z980,Z5271,Z980,Z980⟩,⟨(R (R Z1923 u69 69) u117 117),Z5820,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2677,Z7631,Z2677,Z2677⟩⟩,⟨⟨Z482,Z4886,Z482,Z482⟩,⟨(R u7 Z1143 7),Z5380,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z6148,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z649 u69 69),Z5023,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5484 u117 117),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u100 Z2286 100),Z6532,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4535,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z894,Z5172,Z894,Z894⟩,⟨Z1756,Z5756,Z1756,Z1756⟩,⟨(R Z2556 u117 117),Z7300,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4797,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5290,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1968,Z5844,Z1968,Z1968⟩,⟨(R u126 Z2813 126),Z7775,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u75 Z529 75),(R Z4917 u117 117),(R u75 Z529 75),(R u75 Z529 75)⟩,⟨Z1182,(R Z5399 u117 117),Z1182,Z1182⟩,⟨Z2180,Z6296,Z2180,Z2180⟩,(R u57 Z3034 57)⟩,⟨⟨Z696,Z5049,Z696,Z696⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5504 u117 117),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2330,Z6626,Z2330,Z2330⟩,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4709 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z913,Z5197,Z913,Z913⟩,⟨Z1805,Z5776,Z1805,Z1805⟩,⟨Z2617,Z7454,Z2617,Z2617⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4849,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1070 u69 69),Z5316,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2021 71),Z5968,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7839,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u28 Z563 28),Z4946,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1229 u96 96),Z5424,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2232,Z6372,Z2232,Z2232⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R u71 Z740 71),Z5078,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5559,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u126 Z2393 126),Z6706,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4758,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z961,Z5217,Z961,Z961⟩,⟨Z1874,(R Z5798 u117 117),Z1874,Z1874⟩,⟨Z2656,(R Z7576 u116 116),Z2656,Z2656⟩⟩,⟨⟨Z450,Z4868,Z450,Z450⟩,⟨Z1108,Z5363,Z1108,Z1108⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6044,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R u57 Z2939 57)⟩,⟨⟨Z609,Z4968,Z609,Z609⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z5466,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨(R u100 Z2270 100),Z6452,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u63 Z3230 63)⟩,⟨⟨Z791,Z5097,Z791,Z791⟩,⟨(R u1 Z1678 1),Z5711,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2432,(R Z6837 u116 116),Z2432,Z2432⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4239 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),Z5158,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1740 100),(R Z5739 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u104 Z2500 104),Z6942,(R u104 Z2500 104),(R u104 Z2500 104)⟩⟩,⟨⟨(R u7 Z305 7),Z4782,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z984 28),Z5275,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R (R Z1946 u40 40) u46 46) u166 166),Z5826,(R (R (R Z1946 u40 40) u46 46) u166 166),(R (R (R Z1946 u40 40) u46 46) u166 166)⟩,⟨(R Z2689 u36 36),Z7677,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z486,Z4891,Z486,Z486⟩,⟨(R u7 Z1149 7),Z5385,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2140,Z6240,Z2140,Z2140⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z653,Z5031,Z653,Z653⟩,⟨(R u28 Z1410 28),Z5489,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2295,Z6588,Z2295,Z2295⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4581,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z901,Z5176,Z901,Z901⟩,⟨Z1765,Z5761,Z1765,Z1765⟩,⟨Z2576,(R Z7341 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z335 7),Z4804,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5296,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u7 Z1992 7),Z5850,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2821 u117 117),Z7781,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u75 Z538 75),Z4922,(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R u32 Z1196 32),(R Z5404 u117 117),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2187,Z6316,Z2187,Z2187⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z703 u94 94),Z5058,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1495 u89 89) u94 94),(R Z5538 u117 117),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2344,Z6644,Z2344,Z2344⟩,Z3470⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4741,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z926,Z5201,Z926,Z926⟩,⟨(R u100 Z1846 100),Z5781,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2622,Z7470,Z2622,Z2622⟩⟩,⟨⟨Z387,Z4854,Z387,Z387⟩,⟨(R (R Z1075 u69 69) u117 117),Z5320,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u104 Z2058 104),Z5988,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2878,(R Z7852 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u75 Z573 75),Z4950,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R Z1233 u96 96),Z5429,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2242,Z6392,Z2242,Z2242⟩,(R u126 Z3195 126)⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5082,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R Z1605 u127 127),Z5564,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2402,Z6713,Z2402,Z2402⟩,Z3613⟩⟩,⟨⟨⟨Z268,Z4762,Z268,Z268⟩,⟨(R Z968 u67 67),Z5227,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1888,(R Z5803 u117 117),Z1888,Z1888⟩,⟨(R Z2660 u116 116),Z7597,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z459,(R Z4872 u117 117),Z459,Z459⟩,⟨Z1115,Z5367,Z1115,Z1115⟩,⟨(R u57 Z2086 57),Z6060,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2946 57)⟩,⟨⟨Z623,Z5006,Z623,Z623⟩,⟨(R u28 Z1346 28),Z5470,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2274,Z6472,Z2274,Z2274⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R Z805 u96 96),Z5107,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u65 Z1695 65),Z5715,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2448 u127 127),Z6885,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,Z5138,Z811,Z811⟩,⟨(R u65 Z1704 65),Z5723,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,Z6890,Z2454,Z2454⟩⟩,⟨⟨Z290,Z4768,Z290,Z290⟩,⟨Z973,Z5261,Z973,Z973⟩,⟨Z1899,Z5809,Z1899,Z1899⟩,⟨Z2665,Z7612,Z2665,Z2665⟩⟩,⟨⟨Z473,Z4878,Z473,Z473⟩,⟨(R Z1128 u94 94),Z5373,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2112 121),(R Z6096 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2951 121)⟩,⟨⟨Z632,Z5014,Z632,Z632⟩,⟨(R (R Z1389 u89 89) u92 92),Z5476,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u100 Z2279 100),Z6500,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨⟨Z35,Z4301,Z35,Z35⟩,⟨Z875,Z5163,Z875,Z875⟩,⟨(R u100 Z1749 100),Z5745,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2518 57),Z7033,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4790,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z989,Z5282,Z989,Z989⟩,⟨(R u104 Z1954 104),(R Z5833 u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2738,Z7722,Z2738,Z2738⟩⟩,⟨⟨Z491,(R Z4898 u117 117),Z491,Z491⟩,⟨(R u71 Z1167 71),Z5391,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6264,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R u57 Z3021 57)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5040,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1447,(R Z5495 u117 117),Z1447,Z1447⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6600,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4643,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z906,Z5184,Z906,Z906⟩,⟨Z1791,Z5768,Z1791,Z1791⟩,⟨Z2605,Z7425,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z342 7),(R Z4809 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1044,(R Z5303 u117 117),Z1044,Z1044⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5858 u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u63 Z2836 63),(R Z7796 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R Z4933 u117 117),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1209,Z5410,Z1209,Z1209⟩,⟨(R Z2210 u171 171),Z6340,(R Z2210 u171 171),(R Z2210 u171 171)⟩,(R u28 Z3080 28)⟩,⟨⟨(R u7 Z714 7),Z5067,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 Z1554 32),Z5546,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u126 Z2380 126),Z6672,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3501⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4747 u117 117),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z943,Z5206,Z943,Z943⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5790,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2632,Z7490,Z2632,Z2632⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4860,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1088,Z5325,Z1088,Z1088⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6016,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨(R u75 Z581 75),Z4958,(R u75 Z581 75),(R u75 Z581 75)⟩,⟨Z1256,Z5458,Z1256,Z1256⟩,⟨Z2249,Z6420,Z2249,Z2249⟩,(R u126 Z3202 126)⟩,⟨⟨Z771,Z5088,Z771,Z771⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R Z5577 u117 117),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,⟨(R u63 Z2413 63),Z6795,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4103,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),Z5150,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,Z5730,Z1729,Z1729⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6895,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R Z295 u69 69),Z4775,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z977,Z5266,Z977,Z977⟩,⟨(R (R Z1920 u69 69) u117 117),Z5817,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2671,Z7622,Z2671,Z2671⟩⟩,⟨⟨Z479,Z4883,Z479,Z479⟩,⟨(R u7 Z1137 7),Z5377,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),Z6116,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2956 121)⟩,⟨⟨Z644,Z5018,Z644,Z644⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5481,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u100 Z2283 100),Z6518,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4405 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z885,(R Z5168 u117 117),Z885,Z885⟩,⟨(R u100 Z1753 100),Z5753,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2542 121),Z7081,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4794,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1002,Z5287,Z1002,Z1002⟩,⟨(R u104 Z1963 104),Z5840,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7732 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u75 Z523 75),Z4906,(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R u71 Z1174 71),Z5395,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2166,Z6284,Z2166,Z2166⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z683,Z5045,Z683,Z683⟩,⟨Z1464,Z5500,Z1464,Z1464⟩,⟨(R (R Z2321 u61 61) u173 173),Z6620,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3386⟩⟩,⟨⟨⟨Z87,(R Z4695 u117 117),Z87,Z87⟩,⟨Z910,Z5190,Z910,Z910⟩,⟨(R u100 Z1796 100),Z5772,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2611,Z7441,Z2611,Z2611⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4820,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1051,(R Z5308 u117 117),Z1051,Z1051⟩,⟨(R u71 Z2016 71),Z5866,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2857,Z7822,Z2857,Z2857⟩⟩,⟨⟨(R u28 Z560 28),Z4942,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1221,Z5421,Z1221,Z1221⟩,⟨(R u75 Z2222 75),Z6356,(R u75 Z2222 75),(R u75 Z2222 75)⟩,(R Z3118 u116 116)⟩,⟨⟨(R u71 Z733 71),Z5071,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u63 Z1566 63),Z5552,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2388 126),Z6698,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4752,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z950,Z5214,Z950,Z950⟩,⟨(R (R u100 Z1868 100) u116 116),Z5794,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2651,Z7554,Z2651,Z2651⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4864 u117 117),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5336 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2072 104),Z6030,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z2913⟩,⟨⟨Z599,(R Z4962 u117 117),Z599,Z599⟩,⟨(R u28 Z1302 28),Z5462,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2258,Z6440,Z2258,Z2258⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z780,Z5094,Z780,Z780⟩,⟨(R u1 Z1672 1),(R Z5582 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2428,Z6807,Z2428,Z2428⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4221,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z5154,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1735 u36 36),Z5735,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2490,Z6900,Z2490,Z2490⟩⟩,⟨⟨(R u7 Z302 7),Z4779,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u28 Z981 28),Z5272,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1924,Z5821,Z1924,Z1924⟩,⟨Z2679,(R Z7641 u116 116),Z2679,Z2679⟩⟩,⟨⟨Z483,Z4887,Z483,Z483⟩,⟨(R u7 Z1145 7),Z5382,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z6160,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R Z2964 u89 89) 121)⟩,⟨⟨(R Z650 u69 69),(R Z5025 u117 117),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5485,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2287,Z6572,Z2287,Z2287⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4539 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z895,Z5173,Z895,Z895⟩,⟨Z1757,(R Z5757 u117 117),Z1757,Z1757⟩,⟨Z2560,Z7303,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z332 71),Z4799,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1019 u116 116),Z5292,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1975,Z5845,Z1975,Z1975⟩,⟨(R u126 Z2815 126),Z7776,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u75 Z531 75),Z4918,(R u75 Z531 75),(R u75 Z531 75)⟩,⟨Z1186,Z5400,Z1186,Z1186⟩,⟨Z2183,Z6300,Z2183,Z2183⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z699 u94 94),(R Z5051 u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5506,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2336,Z6628,Z2336,Z2336⟩,Z3446⟩⟩,⟨⟨⟨Z141,Z4733,Z141,Z141⟩,⟨Z914,Z5198,Z914,Z914⟩,⟨Z1808,Z5777,Z1808,Z1808⟩,⟨Z2619,Z7457,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z368 71),Z4850,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5317,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u71 Z2022 71),Z5972,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7842 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z564,Z4947,Z564,Z564⟩,⟨(R Z1230 u96 96),Z5425,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u75 Z2233 75),Z6376,(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z5079,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5560,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u126 Z2394 126),Z6708,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3545⟩⟩,⟨⟨⟨Z247,Z4759,Z247,Z247⟩,⟨(R Z964 u67 67),(R Z5218 u117 117),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1876,Z5799,Z1876,Z1876⟩,⟨Z2657,Z7579,Z2657,Z2657⟩⟩,⟨⟨Z452,Z4869,Z452,Z452⟩,⟨Z1109,Z5364,Z1109,Z1109⟩,⟨(R u104 Z2076 104),Z6048,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u57 Z2940 57)⟩,⟨⟨Z615,Z4971,Z615,Z615⟩,⟨(R (R Z1339 u89 89) u94 94),Z5467,(R (R Z1339 u89 89) u94 94),(R (R Z1339 u89 89) u94 94)⟩,⟨Z2271,Z6460,Z2271,Z2271⟩,(R u63 Z3231 63)⟩,⟨⟨Z795,(R Z5098 u117 117),Z795,Z795⟩,⟨(R u65 Z1689 65),Z5712,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2434,Z6838,Z2434,Z2434⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4285,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),Z5159,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1741 100),Z5740,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2503,Z6943,Z2503,Z2503⟩⟩,⟨⟨(R u7 Z306 7),Z4784,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z985 28),Z5277,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z5828 u117 117),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R Z2690 u36 36),Z7698,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨Z487,Z4892,Z487,Z487⟩,⟨(R u71 Z1158 71),(R Z5386 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2145,Z6244,Z2145,Z2145⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z654,(R Z5032 u117 117),Z654,Z654⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5490 u117 117),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2306,Z6590,Z2306,Z2306⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4603,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z902,Z5178,Z902,Z902⟩,⟨(R Z1787 u36 36),Z5763,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7412,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z336 7),Z4805,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1023,Z5298,Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R Z5853 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,Z7786,Z2825,Z2825⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z4926,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u32 Z1197 32),Z5405,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2188,Z6320,Z2188,Z2188⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z704 u94 94),Z5063,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1496 u89 89) u94 94),Z5540,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2345,(R Z6648 u116 116),Z2345,Z2345⟩,Z3488⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4742,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z938,Z5202,Z938,Z938⟩,⟨(R u100 Z1848 100),(R Z5783 u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2623,Z7483,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z392 1),(R Z4855 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1076,Z5321,Z1076,Z1076⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5996,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,Z2885⟩,⟨⟨(R u75 Z574 75),Z4952,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R Z1234 u96 96),Z5454,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2243,Z6400,Z2243,Z2243⟩,(R u126 Z3197 126)⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z5083,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5570,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u63 Z2404 63),Z6718,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3632⟩⟩,⟨⟨⟨Z269,Z4763,Z269,Z269⟩,⟨(R Z969 u67 67),Z5229,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1893,Z5804,Z1893,Z1893⟩,⟨(R Z2661 u116 116),Z7598,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z467,Z4873,Z467,Z467⟩,⟨(R Z1123 u94 94),Z5368,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2089 57),Z6068,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2947 57)⟩,⟨⟨Z625,Z5007,Z625,Z625⟩,⟨Z1352,Z5471,Z1352,Z1352⟩,⟨Z2275,Z6480,Z2275,Z2275⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R Z807 u96 96),Z5109,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u65 Z1698 65),Z5718,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2450 u127 127),Z6886,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z5141,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,Z5725,Z1706,Z1706⟩,⟨Z2461,Z6892,Z2461,Z2461⟩⟩,⟨⟨Z291,Z4769,Z291,Z291⟩,⟨Z974,Z5262,Z974,Z974⟩,⟨Z1902,(R Z5811 u117 117),Z1902,Z1902⟩,⟨Z2667,Z7615,Z2667,Z2667⟩⟩,⟨⟨Z476,(R Z4879 u117 117),Z476,Z476⟩,⟨Z1129,Z5374,Z1129,Z1129⟩,⟨(R u121 Z2115 121),Z6100,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2952 121)⟩,⟨⟨Z635,Z5015,Z635,Z635⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5477 u117 117),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2280,Z6502,Z2280,Z2280⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4303,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z877,Z5165,Z877,Z877⟩,⟨(R u100 Z1750 100),(R Z5747 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2525 57),Z7064,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4791,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z990 28),Z5283,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1957,Z5835,Z1957,Z1957⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7728 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z492,(R Z4899 u117 117),Z492,Z492⟩,⟨(R u71 Z1169 71),Z5392,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6268,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R u57 Z3022 57)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5042,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1458,Z5496,Z1458,Z1458⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6608,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4655,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z907,Z5185,Z907,Z907⟩,⟨(R u100 Z1792 100),Z5769,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2607 u116 116),Z7435,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4810,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1046,Z5304,Z1046,Z1046⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5860,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u63 Z2839 63),Z7814,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z546,Z4935,Z546,Z546⟩,⟨Z1212,(R Z5412 u117 117),Z1212,Z1212⟩,⟨(R (R Z2212 u11 11) u171 171),(R Z6344 u116 116),(R (R Z2212 u11 11) u171 171),(R (R Z2212 u11 11) u171 171)⟩,(R u28 Z3081 28)⟩,⟨⟨(R u7 Z719 7),Z5068,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5548,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u126 Z2382 126),Z6692,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3505⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4748,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z945,Z5211,Z945,Z945⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5791,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2633,(R Z7499 u116 116),Z2633,Z2633⟩⟩,⟨⟨(R u65 Z418 65),Z4861,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5332,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6020,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,(R u104 Z2907 104)⟩,⟨⟨Z583,Z4959,Z583,Z583⟩,⟨Z1288,Z5459,Z1288,Z1288⟩,⟨Z2252,Z6424,Z2252,Z2252⟩,(R u126 Z3204 126)⟩,⟨⟨Z773,Z5091,Z773,Z773⟩,⟨Z1659,Z5578,Z1659,Z1659⟩,⟨(R u63 Z2415 63),(R Z6804 u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4171,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z828 1),Z5151,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1730,Z5732,Z1730,Z1730⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6897,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R Z296 u69 69),Z4776,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u28 Z978 28),Z5268,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1921 u69 69) u117 117),Z5818,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2673,(R Z7628 u116 116),Z2673,Z2673⟩⟩,⟨⟨Z480,Z4884,Z480,Z480⟩,⟨(R u7 Z1139 7),(R Z5378 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),Z6136,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2958 121)⟩,⟨⟨(R Z646 u69 69),Z5019,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5482,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2284,Z6524,Z2284,Z2284⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4407 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z891,Z5169,Z891,Z891⟩,⟨(R u100 Z1754 100),Z5754,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2547 121),Z7298,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4795 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1008,(R Z5288 u117 117),Z1008,Z1008⟩,⟨(R u104 Z1965 104),Z5841,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 Z2809 126),Z7772,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u75 Z525 75),Z4914,(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R u71 Z1175 71),Z5397,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,(R Z6288 u116 116),Z2171,Z2171⟩,(R u57 Z3032 57)⟩,⟨⟨Z685,(R Z5047 u117 117),Z685,Z685⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5501,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2326,(R Z6622 u116 116),Z2326,Z2326⟩,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4699,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z911,Z5193,Z911,Z911⟩,⟨(R u100 Z1797 100),Z5774,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2612 u116 116),(R Z7442 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4821,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1054,Z5310,Z1054,Z1054⟩,⟨(R u71 Z2018 71),(R Z5869 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2858,(R Z7830 u116 116),Z2858,Z2858⟩⟩,⟨⟨Z561,Z4943,Z561,Z561⟩,⟨Z1224,Z5422,Z1224,Z1224⟩,⟨(R u75 Z2225 75),Z6360,(R u75 Z2225 75),(R u75 Z2225 75)⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z5073,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1590,Z5553,Z1590,Z1590⟩,⟨(R u126 Z2390 126),Z6700,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4753,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z952,Z5215,Z952,Z952⟩,⟨Z1871,Z5796,Z1871,Z1871⟩,⟨Z2652,(R Z7566 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z431 65),Z4865,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1103,Z5337,Z1103,Z1103⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6032,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R u104 Z2914 104)⟩,⟨⟨Z603,Z4963,Z603,Z603⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),Z5464,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,⟨Z2261,(R Z6444 u116 116),Z2261,Z2261⟩,(R u63 Z3228 63)⟩,⟨⟨Z785,Z5095,Z785,Z785⟩,⟨(R u1 Z1674 1),Z5584,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2429,(R Z6816 u116 116),Z2429,Z2429⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4231,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z5155,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1736 u36 36),Z5736,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u104 Z2495 104),Z6928,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4780 u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z982,(R Z5273 u117 117),Z982,Z982⟩,⟨Z1931,Z5823,Z1931,Z1931⟩,⟨Z2681,Z7653,Z2681,Z2681⟩⟩,⟨⟨Z484,Z4889,Z484,Z484⟩,⟨(R u7 Z1146 7),Z5383,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2131,Z6168,Z2131,Z2131⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z651 u69 69),Z5027,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5486,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u100 Z2288 100),Z6576,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4543,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z897,(R Z5174 u117 117),Z897,Z897⟩,⟨Z1758,Z5758,Z1758,Z1758⟩,⟨Z2563,Z7323,Z2563,Z2563⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4802,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5294 u117 117),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1977,(R Z5847 u117 117),Z1977,Z1977⟩,⟨(R u126 Z2816 126),Z7778,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u75 Z532 75),Z4919,(R u75 Z532 75),(R u75 Z532 75)⟩,⟨(R u32 Z1193 32),Z5401,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2185,Z6304,Z2185,Z2185⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z701 u94 94),(R Z5052 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1473 u61 61) u157 157),Z5534,(R (R Z1473 u61 61) u157 157),(R (R Z1473 u61 61) u157 157)⟩,⟨Z2339,Z6632,Z2339,Z2339⟩,Z3447⟩⟩,⟨⟨⟨Z158,Z4734,Z158,Z158⟩,⟨Z915,Z5199,Z915,Z915⟩,⟨(R Z1817 u67 67),(R Z5779 u117 117),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2620,Z7458,Z2620,Z2620⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4852,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5318,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u71 Z2023 71),Z5980,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2876 u127 127),(R Z7849 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4948 u117 117),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1231,Z5426,Z1231,Z1231⟩,⟨(R u75 Z2235 75),Z6380,(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z745 71),Z5080,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5561,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2396,(R Z6710 u116 116),Z2396,Z2396⟩,Z3547⟩⟩,⟨⟨⟨Z265,Z4760,Z265,Z265⟩,⟨(R Z966 u67 67),Z5220,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1879,Z5800,Z1879,Z1879⟩,⟨Z2658,(R Z7586 u116 116),Z2658,Z2658⟩⟩,⟨⟨Z453,Z4870,Z453,Z453⟩,⟨Z1112,Z5365,Z1112,Z1112⟩,⟨(R u104 Z2080 104),Z6052,(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u57 Z2941 57)⟩,⟨⟨Z620,(R Z4975 u117 117),Z620,Z620⟩,⟨(R (R Z1340 u92 92) u94 94),Z5468,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2272,Z6464,Z2272,Z2272⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z797,Z5099,Z797,Z797⟩,⟨(R u65 Z1692 65),(R Z5713 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2438,Z6880,Z2438,Z2438⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4291,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z859 u89 89),Z5160,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1743,Z5741,Z1743,Z1743⟩,⟨Z2507,(R Z6944 u116 116),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z308 7),Z4785,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z986,Z5278,Z986,Z986⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5829,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R Z2691 u36 36),Z7701,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨Z488,(R Z4894 u117 117),Z488,Z488⟩,⟨(R u71 Z1161 71),Z5387,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6248,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3018⟩,⟨⟨Z657,Z5034,Z657,Z657⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5491,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2308,Z6592,Z2308,Z2308⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4631,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z903,Z5180,Z903,Z903⟩,⟨(R Z1788 u36 36),(R Z5764 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7414,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z337 7),Z4806,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1032,(R Z5299 u117 117),Z1032,Z1032⟩,⟨(R u7 Z1995 7),Z5854,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2826,(R Z7792 u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),Z4927,(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R u32 Z1200 32),Z5406,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2189,Z6324,Z2189,Z2189⟩,(R u121 Z3060 121)⟩,⟨⟨Z705,Z5064,Z705,Z705⟩,⟨(R Z1497 u94 94),Z5542,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2346,Z6652,Z2346,Z2346⟩,Z3491⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4743,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z940,Z5203,Z940,Z940⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5784 u117 117),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2626,Z7485,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z395 1),Z4856,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1077,Z5322,Z1077,Z1077⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5998,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨(R u75 Z576 75),Z4955,(R u75 Z576 75),(R u75 Z576 75)⟩,⟨(R u57 Z1239 57),Z5455,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2245,Z6404,Z2245,Z2245⟩,(R u126 Z3198 126)⟩,⟨⟨(R u71 Z751 71),(R Z5084 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5573 u117 117),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u63 Z2407 63),Z6739,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3633⟩⟩,⟨⟨⟨Z270,(R Z4764 u117 117),Z270,Z270⟩,⟨Z970,(R Z5231 u117 117),Z970,Z970⟩,⟨Z1895,Z5805,Z1895,Z1895⟩,⟨(R Z2662 u116 116),Z7601,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z469,Z4874,Z469,Z469⟩,⟨(R Z1124 u94 94),(R Z5369 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2091 57),Z6076,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z628,(R Z5008 u117 117),Z628,Z628⟩,⟨(R u75 Z1384 75),Z5473,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u100 Z2276 100),Z6484,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z808 u96 96),Z5110,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1700 65),Z5719,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2451 u127 127),Z6887,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z5146,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,(R Z5728 u117 117),Z1712,Z1712⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6893,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z293,Z4773,Z293,Z293⟩,⟨(R u28 Z975 28),Z5263,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1908,(R Z5812 u117 117),Z1908,Z1908⟩,⟨Z2668,(R Z7616 u116 116),Z2668,Z2668⟩⟩,⟨⟨Z477,Z4880,Z477,Z477⟩,⟨(R u7 Z1132 7),Z5375,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z6108,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2954 121)⟩,⟨⟨Z637,Z5016,Z637,Z637⟩,⟨(R u28 Z1398 28),Z5478,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2281,Z6508,Z2281,Z2281⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4351,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z879,Z5166,Z879,Z879⟩,⟨(R u100 Z1751 100),(R Z5748 u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2535 121),Z7073,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4792,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z997,Z5285,Z997,Z997⟩,⟨Z1960,Z5838,Z1960,Z1960⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7729,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u75 Z520 75),Z4901,(R u75 Z520 75),(R u75 Z520 75)⟩,⟨(R u71 Z1171 71),(R Z5393 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2163,Z6272,Z2163,Z2163⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5043 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1459,Z5497,Z1459,Z1459⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6614,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4675,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z908,(R Z5187 u117 117),Z908,Z908⟩,⟨(R u100 Z1793 100),(R Z5770 u117 117),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2608 u116 116),Z7437,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4811,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1047,Z5305,Z1047,Z1047⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5863 u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u63 Z2840 63),(R Z7817 u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z557,Z4937,Z557,Z557⟩,⟨Z1215,(R Z5413 u117 117),Z1215,Z1215⟩,⟨(R (R Z2213 u11 11) u171 171),Z6348,(R (R Z2213 u11 11) u171 171),(R (R Z2213 u11 11) u171 171)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u7 Z720 7),(R Z5069 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5549,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u126 Z2384 126),(R Z6694 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3506⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4749,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z947,Z5212,Z947,Z947⟩,⟨(R u100 Z1859 100),(R Z5792 u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2634 u179 179),(R Z7520 u116 116),(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u65 Z422 65),Z4862,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5334,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2070 104),(R Z6024 u116 116),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z2908⟩,⟨⟨Z590,Z4960,Z590,Z590⟩,⟨(R u28 Z1290 28),(R Z5460 u117 117),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2254,Z6428,Z2254,Z2254⟩,(R u126 Z3205 126)⟩,⟨⟨(R u32 Z774 32),Z5092,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u1 Z1663 1),Z5579,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2417 63),Z6805,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4179,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z830 1),Z5152,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1732,Z5733,Z1732,Z1732⟩,⟨(R u104 Z2485 104),Z6898,(R u104 Z2485 104),(R u104 Z2485 104)⟩⟩,⟨⟨(R Z297 u69 69),Z4777,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u28 Z979 28),Z5270,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5819 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2675,(R Z7630 u116 116),Z2675,Z2675⟩⟩,⟨⟨Z481,(R Z4885 u117 117),Z481,Z481⟩,⟨(R u7 Z1141 7),Z5379,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),Z6144,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2959 121)⟩,⟨⟨(R Z647 u69 69),Z5022,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u28 Z1404 28),Z5483,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u100 Z2285 100),(R Z6528 u116 116),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4531,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z892,Z5170,Z892,Z892⟩,⟨Z1755,Z5755,Z1755,Z1755⟩,⟨(R u121 Z2548 121),Z7299,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4796,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1017 u92 92),Z5289,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u104 Z1966 104),(R Z5843 u117 117),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 Z2812 126),Z7773,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u75 Z526 75),Z4915,(R u75 Z526 75),(R u75 Z526 75)⟩,⟨Z1177,Z5398,Z1177,Z1177⟩,⟨Z2175,Z6292,Z2175,Z2175⟩,(R u57 Z3033 57)⟩,⟨⟨Z689,Z5048,Z689,Z689⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5503 u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2328,(R Z6624 u116 116),Z2328,Z2328⟩,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4703,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z912,Z5194,Z912,Z912⟩,⟨(R u100 Z1799 100),(R Z5775 u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2613,Z7453,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z366 71),Z4824,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1060,Z5313,Z1060,Z1060⟩,⟨(R u71 Z2019 71),Z5956,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7831,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u28 Z562 28),Z4945,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1227,Z5423,Z1227,Z1227⟩,⟨(R u75 Z2230 75),Z6368,(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R Z3120 u92 92)⟩,⟨⟨(R u71 Z739 71),Z5077,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1591,Z5557,Z1591,Z1591⟩,⟨(R u126 Z2391 126),(R Z6704 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4757,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,Z5216,Z958,Z958⟩,⟨Z1873,Z5797,Z1873,Z1873⟩,⟨Z2655,Z7569,Z2655,Z2655⟩⟩,⟨⟨Z440,Z4866,Z440,Z440⟩,⟨Z1105,Z5338,Z1105,Z1105⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6040,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R Z2926 u116 116)⟩,⟨⟨Z606,Z4964,Z606,Z606⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),Z5465,(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨Z2269,Z6448,Z2269,Z2269⟩,(R u63 Z3229 63)⟩,⟨⟨Z788,Z5096,Z788,Z788⟩,⟨(R u1 Z1677 1),Z5710,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2431,Z6836,Z2431,Z2431⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4233,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z5157,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1739 100),Z5738,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u104 Z2498 104),Z6932,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R u7 Z304 7),Z4781,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z983,Z5274,Z983,Z983⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z5824 u117 117),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z2684,(R Z7658 u116 116),Z2684,Z2684⟩⟩,⟨⟨Z485,(R Z4890 u117 117),Z485,Z485⟩,⟨(R u7 Z1148 7),Z5384,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z6236,Z2136,Z2136⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z652,Z5029,Z652,Z652⟩,⟨(R u28 Z1409 28),Z5488,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2291,Z6580,Z2291,Z2291⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4571,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z899,Z5175,Z899,Z899⟩,⟨Z1763,Z5759,Z1763,Z1763⟩,⟨Z2564,(R Z7330 u116 116),Z2564,Z2564⟩⟩,⟨⟨Z334,Z4803,Z334,Z334⟩,⟨(R (R Z1021 u92 92) u116 116),Z5295,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u7 Z1990 7),(R Z5848 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2818 126),(R Z7780 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u75 Z535 75),Z4921,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨Z1195,Z5403,Z1195,Z1195⟩,⟨Z2186,Z6308,Z2186,Z2186⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z702 u94 94),Z5054,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1487,Z5537,Z1487,Z1487⟩,⟨Z2342,Z6640,Z2342,Z2342⟩,Z3469⟩⟩,⟨⟨⟨Z162,Z4735,Z162,Z162⟩,⟨Z916,Z5200,Z916,Z916⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5780,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2621,(R Z7459 u116 116),Z2621,Z2621⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4853,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5319,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z5984,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7851 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u28 Z566 28),Z4949,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1232 u96 96),(R Z5427 u117 117),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2236,Z6388,Z2236,Z2236⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u71 Z746 71),Z5081,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5562 u117 117),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2401,(R Z6712 u116 116),Z2401,Z2401⟩,Z3559⟩⟩,⟨⟨⟨Z267,Z4761,Z267,Z267⟩,⟨(R Z967 u67 67),Z5225,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1885,Z5802,Z1885,Z1885⟩,⟨Z2659,Z7587,Z2659,Z2659⟩⟩,⟨⟨Z456,Z4871,Z456,Z456⟩,⟨Z1114,Z5366,Z1114,Z1114⟩,⟨Z2083,Z6056,Z2083,Z2083⟩,(R u57 Z2945 57)⟩,⟨⟨Z621,Z4977,Z621,Z621⟩,⟨Z1341,(R Z5469 u117 117),Z1341,Z1341⟩,⟨(R u100 Z2273 100),Z6468,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z799,Z5100,Z799,Z799⟩,⟨(R u65 Z1694 65),Z5714,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2440,(R Z6883 u116 116),Z2440,Z2440⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4295,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,(R Z5161 u117 117),Z864,Z864⟩,⟨Z1744,(R Z5743 u117 117),Z1744,Z1744⟩,⟨(R u57 Z2509 57),Z6991,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z311 7),Z4788,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u28 Z987 28),Z5279,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z5830,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z2731,Z7702,Z2731,Z2731⟩⟩,⟨⟨Z489,Z4895,Z489,Z489⟩,⟨(R u71 Z1163 71),Z5388,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6252,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z663,Z5036,Z663,Z663⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5492,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2310,(R Z6596 u116 116),Z2310,Z2310⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4633 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z904,Z5181,Z904,Z904⟩,⟨(R Z1789 u36 36),Z5765,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7419,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z339 7),Z4807,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1038,Z5300,Z1038,Z1038⟩,⟨(R u7 Z1996 7),Z5855,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z2827 63),(R Z7794 u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u75 (R Z543 u67 67) 75),Z4931,(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R u32 Z1202 32),(R Z5408 u117 117),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2194,Z6328,Z2194,Z2194⟩,(R Z3069 u127 127)⟩,⟨⟨(R u7 Z707 7),Z5065,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1498 u89 89) u94 94),Z5544,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨Z2347,Z6664,Z2347,Z2347⟩,Z3498⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4745,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z941,(R Z5204 u117 117),Z941,Z941⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5786,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2629,Z7487,Z2629,Z2629⟩⟩,⟨⟨(R u1 Z404 1),Z4857,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1079,(R Z5323 u117 117),Z1079,Z1079⟩,⟨(R u104 Z2064 104),Z6004,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u75 Z577 75),Z4956,(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R u57 Z1242 57),Z5456,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2246,Z6408,Z2246,Z2246⟩,(R u126 Z3200 126)⟩,⟨⟨Z758,Z5085,Z758,Z758⟩,⟨(R u32 Z1614 32),Z5574,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u63 Z2409 63),Z6784,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3642⟩⟩,⟨⟨⟨Z287,Z4765,Z287,Z287⟩,⟨Z971,Z5233,Z971,Z971⟩,⟨Z1897,(R Z5807 u117 117),Z1897,Z1897⟩,⟨(R Z2663 u116 116),(R Z7603 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z470,Z4876,Z470,Z470⟩,⟨(R Z1126 u94 94),Z5370,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2093 57),Z6080,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2949 121)⟩,⟨⟨Z629,Z5010,Z629,Z629⟩,⟨(R u75 Z1386 75),Z5474,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u100 Z2277 100),(R Z6488 u116 116),(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z809 u96 96),(R Z5111 u117 117),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u65 Z1701 65),(R Z5721 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2452 u127 127),Z6888,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44553 ok44553)
