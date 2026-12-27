import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s28800 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8265123232001670463546) (lf 155653) (lf 155653)) (node (lf 3288719399) (lf 1130534362313244752) (lf 3288719399) (lf 3288719399)) (lf 1540282755513466902) (lf 3162383)) (node (node (lf 113261375897744) (lf 136354072559706) (lf 113261375897744) (lf 113261375897744)) (node (lf 34638576115755) (lf 7010429357724455305228) (lf 34638576115755) (lf 34638576115755)) (lf 122610177917086) (lf 3244363)) (node (node (lf 981871590655615122) (lf 134702523645972) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 97926090784102505085681668) (lf 101166075904032) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 8121032777) (lf 3441023)) (node (node (lf 125355869642914) (lf 1130525563267301412) (lf 125355869642914) (lf 125355869642914)) (node (lf 1695823) (lf 855785096081817648) (lf 1695823) (lf 1695823)) (lf 2007253) (lf 7527136358968959959068))) (node (node (node (lf 2483101701) (lf 126456722931776) (lf 2483101701) (lf 2483101701)) (node (lf 12819226791) (lf 828747002958528520) (lf 12819226791) (lf 12819226791)) (lf 1117015867454554312) (lf 3326231)) (node (node (lf 14026940553) (lf 1130493675550572552) (lf 14026940553) (lf 14026940553)) (node (lf 12953559227) (lf 7969759128750899150860) (lf 12953559227) (lf 12953559227)) (lf 140752589619408) (lf 3211609)) (node (node (lf 103364630364308) (lf 1130500273559961622) (lf 103364630364308) (lf 103364630364308)) (node (lf 57730333745221) (lf 828755800930730020) (lf 57730333745221) (lf 57730333745221)) (lf 6644391979) (lf 125355869110316)) (node (node (lf 7046750217) (lf 1103512761730449446) (lf 7046750217) (lf 7046750217)) (node (lf 16040845519) (lf 127555697705028) (lf 16040845519) (lf 16040845519)) (lf 9445854497302812360920) (lf 8265123215508996046876))) (node (node (node (lf 9664798852) (lf 136352864600136) (lf 9664798852) (lf 9664798852)) (node (lf 1466419) (lf 828759097586614280) (lf 1466419) (lf 1466419)) (lf 122610245066955) (lf 3457321)) (node (node (lf 1220629) (lf 1130522262853320712) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 7969732111551181389844) (lf 1581121) (lf 1581121)) (lf 13134550210374361710628) (lf 3506533)) (node (node (lf 12819095707) (lf 1130517866014703642) (lf 12819095707) (lf 12819095707)) (node (lf 128107668906121) (lf 936838887815807012) (lf 128107668906121) (lf 128107668906121)) (lf 1957999) (lf 123158993305676)) (node (node (lf 837765199746654370) (lf 1103500667773452336) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 8265082710607389065360) (lf 1044953867785797700) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2007229) (lf 7822284272944942678060))) (node (node (node (lf 112711552835717) (lf 8412697198885266473044) (lf 112711552835717) (lf 112711552835717)) (node (lf 16577454265) (lf 8560199052099731406856) (lf 16577454265) (lf 16577454265)) (lf 6241820701) (lf 3359035)) (node (node (lf 50029725442067) (lf 1130500272888872972) (lf 50029725442067) (lf 50029725442067)) (node (lf 1153027620231119024) (lf 8191327227616722354196) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16577798375) (lf 3449251)) (node (node (lf 12013838499) (lf 138003608223776) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 972878685722574886) (lf 1679437) (lf 1679437)) (lf 2007267) (lf 2031736)) (node (node (lf 95119232770189) (lf 1130525565012131902) (lf 95119232770189) (lf 95119232770189)) (lf 51132995624981) (lf 3252619) (lf 9150566939844758159404)))) (node (node (node (node (lf 548899) (lf 126456320278586) (lf 548899) (lf 548899)) (node (lf 4228243499) (lf 1130534363252768862) (lf 4228243499) (lf 4228243499)) (lf 8120901717) (lf 3293455)) (node (node (lf 3288473613) (lf 136354475212896) (lf 3288473613) (lf 3288473613)) (node (lf 1414164371814629418) (lf 7969660049559096819724) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 53332689952801) (lf 3211601)) (node (node (lf 1286173) (lf 134700107071508) (lf 1286173) (lf 1286173)) (node (lf 15503794371) (lf 936839987327189024) (lf 15503794371) (lf 15503794371)) (lf 136904835899593) (lf 94568469331996)) (node (node (lf 1368103) (lf 1103478676869480486) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 1044936280431722544) (lf 6375989323) (lf 6375989323)) (lf 2039929) (lf 8043681221830785957916))) (node (node (node (lf 4630618117) (lf 8412634141893413404744) (lf 4630618117) (lf 4630618117)) (node (lf 3288719405) (lf 6125057697579801018376) (lf 3288719405) (lf 3288719405)) (lf 136354476007624) (lf 3277083)) (node (node (lf 1543675923) (lf 1130496974085505032) (lf 1543675923) (lf 1543675923)) (node (lf 12953559197) (lf 909828289194442764) (lf 12953559197) (lf 12953559197)) (lf 843875) (lf 3473755)) (node (node (lf 1302559) (lf 1130517865746268182) (lf 1302559) (lf 1302559)) (node (lf 48933703852041) (lf 7674638258362913259556) (lf 48933703852041) (lf 48933703852041)) (lf 1630362445313294378) (lf 1523770)) (node (node (lf 7046832137) (lf 138001058709546) (lf 7046832137) (lf 7046832137)) (node (lf 12396576851988690042896) (lf 972891881070067792) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 9445854496202495295672) (lf 9150566931048665137180))) (node (node (node (lf 13422952585) (lf 116561923440716) (lf 13422952585) (lf 13422952585)) (node (lf 1466531) (lf 101164197117960) (lf 1466531) (lf 1466531)) (lf 1126021967331868874) (lf 3391789)) (node (node (lf 117108525670533) (lf 1103512759717183496) (lf 117108525670533) (lf 117108525670533)) (node (lf 175926222913568) (lf 7674593213570546450452) (lf 175926222913568) (lf 175926222913568)) (lf 9003074085041039229092) (lf 3457383)) (node (node (lf 14966841503) (lf 134701180551200) (lf 14966841503) (lf 14966841503)) (node (lf 50032947060803) (lf 8560226089090658467876) (lf 50032947060803) (lf 50032947060803)) (lf 16040902862) (lf 123159530176596)) (node (node (lf 102266259726498) (lf 1130534360165761072) (lf 102266259726498) (lf 102266259726498)) (node (lf 1008921229187940496) (lf 8560289163674697580624) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 25636487262) (lf 8043699245025388494892))) (node (node (node (lf 918828891648401540) (lf 123159530176596) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819259543) (lf 8781587002582412951560) (lf 12819259543) (lf 12819259543)) (lf 6510338139) (lf 3277119)) (node (node (lf 10404368998033204142098) (lf 1130517865075179532) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1663171) (lf 828753600967917590) (lf 1663171) (lf 1663171)) (lf 16577847527) (lf 3187075)) (node (node (lf 15235080355) (lf 1130494776941264932) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 936839987327434790) (lf 44535388921869) (lf 44535388921869)) (lf 2023651) (lf 8043555121041219354652)) (node (node (lf 103915728511117) (lf 134704670638148) (lf 103915728511117) (lf 103915728511117)) (lf 48933972254741) (lf 3383707) (lf 125355869110316)))) (node (node (node (node (lf 1597573) (lf 8265060184905422045248) (lf 1597573) (lf 1597573)) (node (lf 7449600047) (lf 7674476113383164837896) (lf 7449600047) (lf 7449600047)) (lf 66526963769429) (lf 3227925)) (node (node (lf 5435957257) (lf 1103458883646619656) (lf 5435957257) (lf 5435957257)) (node (lf 105015911276699) (lf 828747003226963980) (lf 105015911276699) (lf 105015911276699)) (lf 12986944728738600452128) (lf 3375445)) (node (node (lf 15944730714125) (lf 1103509461987557396) (lf 15944730714125) (lf 15944730714125)) (node (lf 126457663258818) (lf 122052099473440) (lf 126457663258818) (lf 126457663258818)) (lf 136355080093896) (lf 125354795368476)) (node (node (lf 15503515811) (lf 1130507971215212582) (lf 15503515811) (lf 15503515811)) (node (lf 1712335) (lf 8560289146082511536176) (lf 1712335) (lf 1712335)) (lf 206716307046488) (lf 8486421093999130017820))) (node (node (node (lf 10000343173) (lf 8412670170690432434248) (lf 10000343173) (lf 10000343173)) (node (lf 11215908654132681342992) (lf 7969732104954111623176) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 51133398212635) (lf 3211553)) (node (node (lf 10403094675) (lf 138001058430984) (lf 10403094675) (lf 10403094675)) (node (lf 11732417495893935505438) (lf 738671705165398036) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15504007363) (lf 3408225)) (node (node (lf 6375612447) (lf 137999044313114) (lf 6375612447) (lf 6375612447)) (node (lf 15638077641) (lf 8781442902787499622436) (lf 15638077641) (lf 15638077641)) (lf 892973) (lf 112163608428616)) (node (node (lf 1400875) (lf 1130525563669954602) (lf 1400875) (lf 1400875)) (node (lf 114912858317001) (lf 1044953873154637912) (lf 114912858317001) (lf 114912858317001)) (lf 25502253148) (lf 125354795368476))) (node (node (node (lf 9887797112474236461060) (lf 119860458373196) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 20669939748) (lf 999900281473581064) (lf 20669939748) (lf 20669939748)) (lf 6510321755) (lf 3244337)) (node (node (lf 116558232961156) (lf 1130485979237498892) (lf 116558232961156) (lf 116558232961156)) (node (lf 141300197744825) (lf 101165002424340) (lf 141300197744825) (lf 141300197744825)) (lf 1892455) (lf 3285391)) (node (node (lf 10625756950164884652048) (lf 138000520839200) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12175256455500821782594) (lf 828759099599880230) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 131407076245678) (lf 123159932829786)) (node (node (lf 24741897609229) (lf 134704671424600) (lf 24741897609229) (lf 24741897609229)) (lf 745555) (lf 17249018081) (lf 9150503889449974857772))) (node (node (node (lf 647215) (lf 126458065109076) (lf 647215) (lf 647215)) (node (lf 1107989974287270054) (lf 5534689831825006821388) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 6376087583) (lf 3440961)) (node (node (lf 120407194837147) (lf 1103464382010146836) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235375299) (lf 828753601236353050) (lf 15235375299) (lf 15235375299)) (lf 1908841) (lf 3416479)) (node (node (lf 1351717) (lf 134702523777060) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 8560226090190170095654) (lf 114912724082829) (lf 114912724082829)) (lf 2056403) (lf 94568469331996)) (node (node (lf 6936768500368374268044) (lf 1130525565817438282) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 12544200348022960848916) (lf 3260681) (lf 7822284280641524072506)))) (node (node (node (node (lf 106663500726404) (lf 119859653066816) (lf 106663500726404) (lf 106663500726404)) (node (lf 16040468655) (lf 6493920521460625080328) (lf 16040468655) (lf 16040468655)) (lf 123709622493385) (lf 3211543)) (node (node (lf 9731940489) (lf 1130485978969063432) (lf 9731940489) (lf 9731940489)) (node (lf 9224227824150620029082) (lf 8560027917512914272268) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1153045214564909264) (lf 3539285)) (node (node (lf 103914386186389) (lf 137998775877654) (lf 103914386186389) (lf 103914386186389)) (node (lf 1646665) (lf 828753601907441700) (lf 1646665) (lf 1646665)) (lf 7315480619) (lf 109962706092076)) (node (node (lf 2617548809) (lf 1103500667102363686) (lf 2617548809) (lf 2617548809)) (node (lf 14966972619) (lf 111063023042628) (lf 14966972619) (lf 14966972619)) (lf 141303956185305) (lf 8265096193911231774748))) (node (node (node (lf 11074183301) (lf 119860189937736) (lf 11074183301) (lf 11074183301)) (node (lf 105564995961004) (lf 7674593206973476683784) (lf 105564995961004) (lf 105564995961004)) (lf 12765570287955625001034) (lf 3162407)) (node (node (lf 12013723795) (lf 1130514566271811592) (lf 12013723795) (lf 12013723795)) (node (lf 12953575583) (lf 1044916484389994516) (lf 12953575583) (lf 12953575583)) (lf 57731139018789) (lf 3375461)) (node (node (lf 4228112407) (lf 1130500273828397082) (lf 4228112407) (lf 4228112407)) (node (lf 15638012041) (lf 999900283352629284) (lf 15638012041) (lf 15638012041)) (lf 15906676941) (lf 1638472)) (node (node (lf 10994520702001000833058) (lf 134701986119728) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 114912724066449) (lf 1044946171204288580) (lf 114912724066449) (lf 114912724066449)) (lf 2105589) (lf 8043618180232095678508))) (node (node (node (lf 112710479126669) (lf 125358016593996) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819308723) (lf 972852292208853000) (lf 12819308723) (lf 12819308723)) (lf 6510321749) (lf 3424565)) (node (node (lf 152834129715218) (lf 1103473177566429196) (lf 152834129715218) (lf 152834129715218)) (node (lf 869299194305118384) (lf 7969930269934786052116) (lf 869299194305118384) (lf 869299194305118384)) (lf 15638257891) (lf 3252619)) (node (node (lf 2885984291) (lf 134704133701664) (lf 2885984291) (lf 2885984291)) (node (lf 981897982156300482) (lf 855785095410728998) (lf 981897982156300482) (lf 981897982156300482)) (lf 679987) (lf 125359358771296)) (node (node (lf 11068532859376786243596) (lf 138004682702958) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 14698569923) (lf 3187075) (lf 116559775957036))) (node (node (node (lf 1695889) (lf 9150593986731289870426) (lf 1695889) (lf 1695889)) (node (lf 1107989973884518550) (lf 6124985642184786214924) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1008928926708908190) (lf 3227973)) (node (node (lf 102815008776339) (lf 137998641659924) (lf 102815008776339) (lf 102815008776339)) (node (lf 55530505183301) (lf 936833390257668122) (lf 55530505183301) (lf 55530505183301)) (lf 8121032807) (lf 3539325)) (node (node (lf 6778363941) (lf 1130514568150859812) (lf 6778363941) (lf 6778363941)) (node (lf 114362968260748) (lf 7969786166841337839658) (lf 114362968260748) (lf 114362968260748)) (lf 1728691) (lf 8043618171436002656284)) (node (node (lf 8707709974640019669132) (lf 1103503968455868496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 134154714497172) (lf 3244301) (lf 8265060181606887161914))))) (node (node (node (node (node (lf 548869) (lf 119859250413626) (lf 548869) (lf 548869)) (node (lf 4228259887) (lf 1103503968992739416) (lf 4228259887) (lf 4228259887)) (lf 1777753) (lf 3211535)) (node (node (lf 1187857) (lf 125359358771296) (lf 1187857) (lf 1187857)) (node (lf 34638576115739) (lf 666609715228344332) (lf 34638576115739) (lf 34638576115739)) (lf 1843297) (lf 3260747)) (node (node (lf 981886983952629915) (lf 138001058529300) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 97926681079912863791333380) (lf 972867685371379744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136904835916005) (lf 3473791)) (node (node (lf 125355399856260) (lf 1103509463061299236) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465227) (lf 936849889374634032) (lf 5436465227) (lf 5436465227)) (lf 16712130791) (lf 7822284264148849655836))) (node (node (node (lf 4630585349) (lf 136352327729216) (lf 4630585349) (lf 4630585349)) (node (lf 16040452263) (lf 693629113969360904) (lf 16040452263) (lf 16040452263)) (lf 123159866671304) (lf 3162395)) (node (node (lf 14027202705) (lf 1103473177297993736) (lf 14027202705) (lf 14027202705)) (node (lf 12685107373) (lf 828759097855049740) (lf 12685107373) (lf 12685107373)) (lf 1859683) (lf 3359067)) (node (node (lf 103364630364300) (lf 138001058545686) (lf 103364630364300) (lf 103364630364300)) (node (lf 48933166948361) (lf 7674611236765148987428) (lf 48933166948361) (lf 48933166948361)) (lf 1630363545496207434) (lf 1409068)) (node (node (lf 3288637449) (lf 1130534359494672422) (lf 3288637449) (lf 3288637449)) (node (lf 1712209) (lf 936859785516154954) (lf 1712209) (lf 1712209)) (lf 9445854497302812360888) (lf 8412697168098940895260))) (node (node (node (lf 109960827576452) (lf 8043735291414593568844) (lf 109960827576452) (lf 109960827576452)) (node (lf 483379) (lf 7674638242969750470664) (lf 483379) (lf 483379)) (lf 122610245066907) (lf 3195179)) (node (node (lf 5704491029) (lf 1130525561388253192) (lf 5704491029) (lf 5704491029)) (node (lf 35738356162593) (lf 8560027921910960783380) (lf 35738356162593) (lf 35738356162593)) (lf 13134568224772871192612) (lf 3539301)) (node (node (lf 14966579355) (lf 1130525562596212762) (lf 14966579355) (lf 14966579355)) (node (lf 1044953874766045320) (lf 8560199067492894195748) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 909415) (lf 125358016593996)) (node (node (lf 95669055742114) (lf 1130525564072607792) (lf 95669055742114) (lf 95669055742114)) (node (lf 941365585509941392) (lf 1044957166320730180) (lf 941365585509941392) (lf 941365585509941392)) (lf 1941693) (lf 8043645201829859950636))) (node (node (node (lf 112711552966797) (lf 119860995244116) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416508055) (lf 7969930263337716285448) (lf 12416508055) (lf 12416508055)) (lf 6241755165) (lf 3391803)) (node (node (lf 50031738724379) (lf 138001058463756) (lf 50031738724379) (lf 50031738724379)) (node (lf 1153027620096901296) (lf 8560262109091584475156) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 15638257831) (lf 3473785)) (node (node (lf 15235063971) (lf 134705744511008) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 999900283486847014) (lf 44535388921925) (lf 44535388921925)) (lf 2007251) (lf 7379472334386467536924)) (node (node (lf 103915728511141) (lf 1103509464806129726) (lf 103915728511141) (lf 103915728511141)) (lf 46734814781461) (lf 3285391) (lf 8412724198492798189612)))) (node (node (node (node (lf 1161964990027153412) (lf 136351925076026) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 7449468971) (lf 1103512766159634536) (lf 7449468971) (lf 7449468971)) (lf 6510288969) (lf 3326223)) (node (node (lf 5435957261) (lf 126459138850916) (lf 5435957261) (lf 5435957261)) (node (lf 1414164371814629402) (lf 8191020978444014092300) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 53332287299617) (lf 3244369)) (node (node (lf 18143888236565) (lf 1130514567077117972) (lf 18143888236565) (lf 18143888236565)) (node (lf 15503843529) (lf 114361557975072) (lf 15503843529) (lf 15503843529)) (lf 1117020816129425608) (lf 109961632350236)) (node (node (lf 6912598055) (lf 1130500274633703462) (lf 6912598055) (lf 6912598055)) (node (lf 7449731147) (lf 972874282441408560) (lf 7449731147) (lf 7449731147)) (lf 206716307046488) (lf 7822338307344378200092))) (node (node (node (lf 4630683653) (lf 112163608428616) (lf 4630683653) (lf 4630683653)) (node (lf 35737416622125) (lf 6493992579054663139336) (lf 35737416622125) (lf 35737416622125)) (lf 1117015867454554312) (lf 3326235)) (node (node (lf 1812111379) (lf 1103478674856214536) (lf 1812111379) (lf 1812111379)) (node (lf 12684992669) (lf 936849886958714892) (lf 12684992669) (lf 12684992669)) (lf 15504023779) (lf 3490139)) (node (node (lf 2214846491) (lf 1130525562327777302) (lf 2214846491) (lf 2214846491)) (node (lf 57729796874249) (lf 7969786163542802956324) (lf 57729796874249) (lf 57729796874249)) (lf 1941613) (lf 112163071557696)) (node (node (lf 1333122667527847972) (lf 1130507971483648042) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 12396644407632502292496) (lf 999913478834339920) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2056411) (lf 8412724189696705167388))) (node (node (node (lf 1155085) (lf 9150539935839179931724) (lf 1155085) (lf 1155085)) (node (lf 1466515) (lf 909828288926007304) (lf 1466515) (lf 1466515)) (lf 1126021967331868826) (lf 3440941)) (node (node (lf 85771907383428) (lf 1130534357481406472) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691421881) (lf 7674611227969055965204) (lf 106115691421881) (lf 106115691421881)) (lf 1099005867797004452) (lf 3359083)) (node (node (lf 999903581552459926) (lf 137999715434528) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 6107537483) (lf 8191327236412815376420) (lf 6107537483) (lf 6107537483)) (lf 16040902830) (lf 125358553464916)) (node (node (lf 1417261) (lf 138001461477438) (lf 1417261) (lf 1417261)) (lf 1728595) (lf 25636487230) (lf 8265060173910305767468))) (node (node (node (lf 918828892453732493) (lf 9150593983432754987092) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819161239) (lf 8560262102494514708488) (lf 12819161239) (lf 12819161239)) (lf 6510338139) (lf 3309887)) (node (node (lf 10404369013426501156891) (lf 1130525561656688652) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1728707) (lf 936849887629803542) (lf 1728707) (lf 1728707)) (lf 16040911015) (lf 3219847)) (node (node (lf 12013887651) (lf 1130496975964553252) (lf 12013887651) (lf 12013887651)) (node (lf 51132458688581) (lf 7674755353052736733222) (lf 51132458688581) (lf 51132458688581)) (lf 2023635) (lf 8264916049926136627228)) (node (node (lf 130304007577741) (lf 134705744511044) (lf 130304007577741) (lf 130304007577741)) (lf 51132995510293) (lf 3178761) (lf 9150611975841031946284)))) (node (node (node (node (lf 1335443) (lf 112163071557696) (lf 1335443) (lf 1335443)) (node (lf 11879702699) (lf 666607513789169672) (lf 11879702699) (lf 11879702699)) (lf 66526426865737) (lf 3277077)) (node (node (lf 3288604689) (lf 1130480481410842632) (lf 3288604689) (lf 3288604689)) (node (lf 105015911211163) (lf 101164465258508) (lf 105015911211163) (lf 105015911211163)) (lf 123710025179345) (lf 3391829)) (node (node (lf 18143888187405) (lf 1130531059751780372) (lf 18143888187405) (lf 18143888187405)) (node (lf 15436677314) (lf 999913472794427424) (lf 15436677314) (lf 15436677314)) (lf 136355080077512) (lf 1277980)) (node (node (lf 15503581351) (lf 134701315031078) (lf 15503581351) (lf 15503581351)) (node (lf 14966989007) (lf 8781650074967428808752) (lf 14966989007) (lf 14966989007)) (lf 136905775456473) (lf 112160655638556))) (node (node (node (lf 11074084997) (lf 116561655005256) (lf 11074084997) (lf 11074084997)) (node (lf 106114751783085) (lf 8560027915313891016712) (lf 106114751783085) (lf 106114751783085)) (lf 52232909905995) (lf 3244321)) (node (node (lf 12013707411) (lf 1130507969201946632) (lf 12013707411) (lf 12013707411)) (node (lf 12953575611) (lf 747678904554356756) (lf 12953575611) (lf 12953575611)) (lf 15504007331) (lf 3440993)) (node (node (lf 2080595991) (lf 1130493676758532122) (lf 2080595991) (lf 2080595991)) (node (lf 14027399305) (lf 909828290805055524) (lf 14027399305) (lf 14027399305)) (lf 7315693645) (lf 116561655005256)) (node (node (lf 3154485291) (lf 1130534359763107882) (lf 3154485291) (lf 3154485291)) (node (lf 123709085573325) (lf 1071975470918910040) (lf 123709085573325) (lf 123709085573325)) (lf 2105595) (lf 9150611967044938924060))) (node (node (node (lf 9887797121270329483268) (lf 9150566957436944203852) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 20669939732) (lf 1044936277747367944) (lf 20669939732) (lf 20669939732)) (lf 6241869909) (lf 3309873)) (node (node (lf 954848892909928580) (lf 1130488178260787212) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 141300197744817) (lf 936849887495585812) (lf 141300197744817) (lf 141300197744817)) (lf 61029942616103) (lf 3482023)) (node (node (lf 87046201075363972919820304) (lf 16845832224) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 120410416455883) (lf 7674638259462424887334) (lf 120410416455883) (lf 120410416455883)) (lf 131407076245678) (lf 125358956118106)) (node (node (lf 26941055082509) (lf 138003608961118) (lf 26941055082509) (lf 26941055082509)) (lf 14698586323) (lf 17249018049) (lf 8043735273822407524396))) (node (node (node (lf 1216014783430770704) (lf 136353669906516) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1107989974287270038) (lf 5682263784414951669772) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 123710025195727) (lf 3522881)) (node (node (lf 102814874558611) (lf 1130485979774369812) (lf 102814874558611) (lf 102814874558611)) (node (lf 55530505150531) (lf 828759098794573850) (lf 55530505150531) (lf 55530505150531)) (lf 66527500755045) (lf 3441021)) (node (node (lf 368677) (lf 138001058660388) (lf 368677) (lf 368677)) (node (lf 130305886871693) (lf 8560289140584953397286) (lf 130305886871693) (lf 130305886871693)) (lf 2056371) (lf 9150359765465805717532)) (node (node (lf 8707709976289488486564) (lf 1130531063375659082) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311307530389) (lf 3326217) (lf 8043645209526441345082)))) (node (node (node (node (lf 1089541) (lf 9150566950839874437184) (lf 1089541) (lf 1089541)) (node (lf 11745452199) (lf 828743704423596040) (lf 11745452199) (lf 11745452199)) (lf 136904298930389) (lf 3227927)) (node (node (lf 11879456909) (lf 1130488177992351752) (lf 11879456909) (lf 11879456909)) (node (lf 9224227824150619963546) (lf 828753600296828940) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 123709958062288) (lf 3359063)) (node (node (lf 103914386186381) (lf 1130493676490096662) (lf 103914386186381) (lf 103914386186381)) (node (lf 48933703852101) (lf 7674593222366639472676) (lf 48933703852101) (lf 48933703852101)) (lf 7449894987) (lf 116559775957036)) (node (node (lf 7046750245) (lf 1130525563401519142) (lf 7046750245) (lf 7046750245)) (node (lf 16040714443) (lf 114361557975108) (lf 16040714443) (lf 16040714443)) (lf 141303956185273) (lf 8486457122796149047324))) (node (node (node (lf 738671712145571973) (lf 8486511190180933402696) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 97318457409680) (lf 7969741112153366380552) (lf 97318457409680) (lf 97318457409680)) (lf 12765570287955625000986) (lf 3227943)) (node (node (lf 14161207443) (lf 1103496267042521096) (lf 14161207443) (lf 14161207443)) (node (lf 12819325103) (lf 6125057704176870785044) (lf 12819325103) (lf 12819325103)) (lf 59930162274341) (lf 3391845)) (node (node (lf 6375596055) (lf 138001058578458) (lf 6375596055) (lf 6375596055)) (node (lf 128107668971721) (lf 1044936279626416164) (lf 128107668971721) (lf 128107668971721)) (lf 15906676909) (lf 136352864600136)) (node (node (lf 102816082665643) (lf 1130514568956166192) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709085556881) (lf 972891874627551300) (lf 123709085556881) (lf 123709085556881)) (lf 2105581) (lf 102266124582956))) (node (node (node (lf 112711552868493) (lf 126457528238156) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416606375) (lf 999873890375729160) (lf 12416606375) (lf 12416606375)) (lf 6510321741) (lf 3473717)) (node (node (lf 10671546515) (lf 1130494775330652172) (lf 10671546515) (lf 10671546515)) (node (lf 9445602264933595545776) (lf 8191291198819703324692) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 128108608643239) (lf 3375481)) (node (node (lf 2886000675) (lf 138002668584992) (lf 2886000675) (lf 2886000675)) (node (lf 113263389532354) (lf 101166210383910) (lf 113263389532354) (lf 113263389532354)) (lf 203416228479026) (lf 1835104)) (node (node (lf 97318390292645) (lf 138001460527166) (lf 97318390292645) (lf 97318390292645)) (lf 14698569875) (lf 3195139) (lf 8265123224305089069100))) (node (node (node (lf 1433759) (lf 8486529214475047567450) (lf 1433759) (lf 1433759)) (node (lf 16711688377) (lf 6272559594774731063308) (lf 16711688377) (lf 16711688377)) (lf 123160269373598) (lf 3342661)) (node (node (lf 120409073901723) (lf 1103472078591655956) (lf 120409073901723) (lf 120409073901723)) (node (lf 55531042054213) (lf 1044919782925172762) (lf 55531042054213) (lf 55531042054213)) (lf 66527500738633) (lf 3359103)) (node (node (lf 125905692565667) (lf 1130517866685792292) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062963875027697804) (lf 936849888971980842) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 9224480056518695862450) (lf 8264979100320919928860)) (node (node (lf 8707709976289488437388) (lf 1130525566220091472) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 134154915848340) (lf 3260685) (lf 112162668904506))))) (node (node (node (node (node (lf 286739) (lf 123157785346106) (lf 286739) (lf 286739)) (node (lf 7449485359) (lf 1103509466550960216) (lf 7449485359) (lf 7449485359)) (lf 6510288981) (lf 3244303)) (node (node (lf 1140957193) (lf 9150612004428334268512) (lf 1140957193) (lf 1140957193)) (node (lf 34638576050203) (lf 7453151215494289850380) (lf 34638576050203) (lf 34638576050203)) (lf 53332690018385) (lf 3342667)) (node (node (lf 981886983818403986) (lf 1103486372243030036) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 97926681115941660810297348) (lf 1044925280483049504) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 128108608659657) (lf 3506559)) (node (node (lf 1026915284114751620) (lf 1130534359360454692) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 972878686393663536) (lf 6376005711) (lf 6376005711)) (lf 2040055) (lf 8043645193033766928412))) (node (node (node (lf 1409392645) (lf 7822338331533634011208) (lf 1409392645) (lf 1409392645)) (node (lf 16040583343) (lf 7674539163777948139528) (lf 16040583343) (lf 16040583343)) (lf 136354476007636) (lf 3195163)) (node (node (lf 936845489248239752) (lf 1130494775062216712) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12685107357) (lf 7969786150348663422988) (lf 12685107357) (lf 12685107357)) (lf 6913040483) (lf 3391835)) (node (node (lf 846763051944411276) (lf 1130507970141470742) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57729259970569) (lf 7969759141945038684196) (lf 57729259970569) (lf 57729259970569)) (lf 1630363545496207402) (lf 136350985551916)) (node (node (lf 7046832165) (lf 1103478677137915946) (lf 7046832165) (lf 7046832165)) (node (lf 53331750395977) (lf 972888582535184458) (lf 53331750395977) (lf 53331750395977)) (lf 9445854497302812229816) (lf 8486484144393913319452))) (node (node (node (lf 109960827576452) (lf 8265096220299510841420) (lf 109960827576452) (lf 109960827576452)) (node (lf 417811) (lf 7969786148149640167432) (lf 417811) (lf 417811)) (lf 122610245001371) (lf 3244331)) (node (node (lf 10182981046450943836164) (lf 1103509461182251016) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 175926223028272) (lf 6494001592850987663380) (lf 175926223028272) (lf 175926223028272)) (lf 13134568226422339960868) (lf 3359079)) (node (node (lf 12819095703) (lf 1130531060154433562) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 7969930278730879074340) (lf 1663051) (lf 1663051)) (lf 909391) (lf 1671244)) (node (node (lf 102266259734699) (lf 1103509463866605616) (lf 102266259734699) (lf 102266259734699)) (node (lf 1008921229322190992) (lf 8560226109981379395658) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1153058959936815292) (lf 105564659515436))) (node (node (node (lf 774704907479523460) (lf 9150566961834990714964) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16577405095) (lf 8191291192222633558024) (lf 16577405095) (lf 16577405095)) (lf 105180088500219139439820828) (lf 3522875)) (node (node (lf 50031738707987) (lf 1130507969470382092) (lf 50031738707987) (lf 50031738707987)) (node (lf 1597507) (lf 8781623037976501747732) (lf 1597507) (lf 1597507)) (lf 16040911075) (lf 3506553)) (node (node (lf 11476983971) (lf 138004682096672) (lf 11476983971) (lf 11476983971)) (node (lf 51132727140427) (lf 1044936279760633894) (lf 51132727140427) (lf 51132727140427)) (lf 2007219) (lf 7527046286976412385308)) (node (node (lf 97318390243469) (lf 1130531062570352702) (lf 97318390243469) (lf 97318390243469)) (lf 51133264076869) (lf 3318163) (lf 123156845821996)))) (node (node (node (node (lf 1204357) (lf 7527172407557188288576) (lf 1204357) (lf 1204357)) (node (lf 4228243495) (lf 1130534363923857512) (lf 4228243495) (lf 4228243495)) (lf 8120967257) (lf 3178773)) (node (node (lf 2214731785) (lf 136354743648356) (lf 2214731785) (lf 2214731785)) (node (lf 1414162721943142426) (lf 8559955859918876213260) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 12986944728738600517712) (lf 3260753)) (node (node (lf 18143888236557) (lf 1103500665894404116) (lf 18143888236557) (lf 18143888236557)) (node (lf 15503843523) (lf 118759604551712) (lf 15503843523) (lf 15503843523)) (lf 136355080093924) (lf 116558702215196)) (node (node (lf 1324114368627269666) (lf 134702523793446) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 7449862223) (lf 8191291214212866113584) (lf 7449862223) (lf 7449862223)) (lf 25233924200) (lf 8043699236229295472668))) (node (node (node (lf 4630814725) (lf 8043735289215570313288) (lf 4630814725) (lf 4630814725)) (node (lf 4362477615) (lf 828752500516749320) (lf 4362477615) (lf 4362477615)) (lf 1794139) (lf 3391773)) (node (node (lf 1812127763) (lf 1130500272620437512) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 972854491232108556) (lf 1564735) (lf 1564735)) (lf 15369789635) (lf 3178845)) (node (node (lf 2214846487) (lf 1103509462121775126) (lf 2214846487) (lf 2214846487)) (node (lf 57730333745161) (lf 8191147092427720228900) (lf 57730333745161) (lf 57730333745161)) (lf 893029) (lf 116561118134336)) (node (node (lf 1333122667527847944) (lf 1130514568553513002) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 12396644407632502259728) (lf 1044949475108126800) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2056379) (lf 123155772080156))) (node (node (node (lf 42334217805837) (lf 8265123241897275113548) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824099) (lf 936849886690279432) (lf 12550824099) (lf 12550824099)) (lf 1126021967331803290) (lf 3457325)) (node (node (lf 954848892909928580) (lf 1103463281961631756) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691421873) (lf 7674638249566820237332) (lf 106115691421873) (lf 106115691421873)) (lf 1099008066820260004) (lf 3391851)) (node (node (lf 53330676293661) (lf 137999849668640) (lf 53330676293661) (lf 53330676293661)) (node (lf 6107553867) (lf 828755801064947750) (lf 6107553867) (lf 6107553867)) (lf 131407076245678) (lf 1736788)) (node (node (lf 26941055131685) (lf 138002266783818) (lf 26941055131685) (lf 26941055131685)) (lf 696403) (lf 25636356158) (lf 8412634126500250615852))) (node (node (node (lf 918828892453707908) (lf 125358553464916) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16577454231) (lf 8560289124092278980616) (lf 16577454231) (lf 16577454231)) (lf 794719) (lf 3350935)) (node (node (lf 10404369013426501148690) (lf 1103509461450686476) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1859779) (lf 101165404782618) (lf 1859779) (lf 1859779)) (lf 16577781927) (lf 3375485)) (node (node (lf 15235113123) (lf 1103478676735262756) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 7969930279830390702118) (lf 42336231399437) (lf 42336231399437)) (lf 2023603) (lf 8412490002516081475612)) (node (node (lf 103915460010125) (lf 138004682096708) (lf 103915460010125) (lf 103915460010125)) (lf 12544200349672429731908) (lf 3211529) (lf 126455380754476)))) (node (node (node (node (lf 1597587) (lf 116561118134336) (lf 1597587) (lf 1597587)) (node (lf 11879702695) (lf 6051198663690790535176) (lf 11879702695) (lf 11879702695)) (lf 66526963769417) (lf 3326229)) (node (node (lf 5436088337) (lf 1103463281693196296) (lf 5436088337) (lf 5436088337)) (node (lf 102816351084699) (lf 828752500785184780) (lf 102816351084699) (lf 102816351084699)) (lf 141302345490649) (lf 3424597)) (node (node (lf 10478164982626875818004) (lf 1130534358286712852) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15436726472) (lf 1044957166320730144) (lf 15436726472) (lf 15436726472)) (lf 7449976907) (lf 102266124582956)) (node (node (lf 126455515504802) (lf 1130514568285077542) (lf 126455515504802) (lf 126455515504802)) (node (lf 16040730831) (lf 936853188446388286) (lf 16040730831) (lf 16040730831)) (lf 136905775456441) (lf 9150503880653881835548))) (node (node (node (lf 10000375941) (lf 9150539933640156676168) (lf 10000375941) (lf 10000375941)) (node (lf 106114751766673) (lf 6494001586253917896712) (lf 106114751766673) (lf 106114751766673)) (lf 52232909840411) (lf 3277089)) (node (node (lf 14161191059) (lf 134699301765128) (lf 14161191059) (lf 14161191059)) (node (lf 106115691405471) (lf 792714901499150356) (lf 106115691405471) (lf 106115691405471)) (lf 1035953273856082082) (lf 3490145)) (node (node (lf 4228112411) (lf 1130494776270176282) (lf 4228112411) (lf 4228112411)) (node (lf 15638143177) (lf 936849888569327652) (lf 15638143177) (lf 15638143177)) (lf 7315693613) (lf 123158724870216)) (node (node (lf 3959791659) (lf 138001058758704) (lf 3959791659) (lf 3959791659)) (node (lf 123709085573321) (lf 1071984267011932264) (lf 123709085573321) (lf 123709085573321)) (lf 2056429) (lf 126454307012636))) (node (node (node (lf 9887797121271134814221) (lf 123158993305676) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 169328146415636) (lf 909801896486141960) (lf 169328146415636) (lf 169328146415636)) (lf 6241869901) (lf 3375413)) (node (node (lf 116558702747780) (lf 137998104789004) (lf 116558702747780) (lf 116558702747780)) (node (lf 106115557171377) (lf 936830091722784788) (lf 106115557171377) (lf 106115557171377)) (lf 1612349146718330978) (lf 3359091)) (node (node (lf 10625756967207516225552) (lf 138001460477984) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 120410282221763) (lf 7969786164642314584102) (lf 120410282221763) (lf 120410282221763)) (lf 811091) (lf 1785946)) (node (node (lf 11068532859376786292772) (lf 134705745166440) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 14295916739) (lf 17248821441) (lf 8412670155297269645356))) (node (node (node (lf 1302673) (lf 8412724223781565628506) (lf 1302673) (lf 1302673)) (node (lf 1107986675349635222) (lf 666609712812425228) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 123710025195679) (lf 3547567)) (node (node (lf 120407060603027) (lf 1130488178797658132) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042021443) (lf 101165405077530) (lf 55531042021443) (lf 55531042021443)) (lf 7047274597) (lf 3473789)) (node (node (lf 6778363941) (lf 1103486373316771876) (lf 6778363941) (lf 6778363941)) (node (lf 130306155323533) (lf 8781650069469870669862) (lf 130306155323533) (lf 130306155323533)) (lf 1859795) (lf 7084387479601361141788)) (node (node (lf 8707655931444491223180) (lf 1130534361910591562) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 134154915848402) (lf 3178765) (lf 105565599039546)))) (node (node (node (node (lf 872488965) (lf 123158187999296) (lf 872488965) (lf 872488965)) (node (lf 12819226795) (lf 7674512142180183867400) (lf 12819226795) (lf 12819226795)) (lf 136903762026697) (lf 3277079)) (node (node (lf 14026940557) (lf 137997836353544) (lf 14026940557) (lf 14026940557)) (node (lf 9224218816401005428890) (lf 7674593209172499939340) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 140752589668568) (lf 3424599)) (node (node (lf 103914386137229) (lf 1130494776001740822) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729796874309) (lf 7969741127546529169444) (lf 57729796874309) (lf 57729796874309)) (lf 7449894955) (lf 119858310889516)) (node (node (lf 3288653833) (lf 1103509463195516966) (lf 3288653833) (lf 3288653833)) (node (lf 1827023) (lf 118759604551748) (lf 1827023) (lf 1827023)) (lf 141303956054201) (lf 116558702215196))) (node (node (node (lf 1122313) (lf 125357748158536) (lf 1122313) (lf 1122313)) (node (lf 105564995960976) (lf 8560036922513145774088) (lf 105564995960976) (lf 105564995960976)) (lf 12765570287955624935450) (lf 3260711)) (node (node (lf 12013756563) (lf 1130517864806744072) (lf 12013756563) (lf 12013756563)) (node (lf 12819325087) (lf 6493992585651732906004) (lf 12819325087) (lf 12819325087)) (lf 13134568226422340206660) (lf 3424613)) (node (node (lf 6375858207) (lf 1130507970409906202) (lf 6375858207) (lf 6375858207)) (node (lf 119311039013001) (lf 1071957877390688292) (lf 119311039013001) (lf 119311039013001)) (lf 15906480301) (lf 116561923440716)) (node (node (lf 102815948431523) (lf 1103496269726875696) (lf 102815948431523) (lf 102815948431523)) (node (lf 123709085524113) (lf 999913472794427460) (lf 123709085524113) (lf 123709085524113)) (lf 2105533) (lf 9150422824656682041388))) (node (node (node (lf 95118293049477) (lf 136353133035596) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819308711) (lf 1044909887320522760) (lf 12819308711) (lf 12819308711)) (lf 6510321693) (lf 3506485)) (node (node (lf 10604437650) (lf 1130496974353940492) (lf 10604437650) (lf 10604437650)) (node (lf 1153027620231151800) (lf 8560226080294565445652) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040927463) (lf 3408249)) (node (node (lf 11208532131) (lf 134704670638112) (lf 11208532131) (lf 11208532131)) (node (lf 119860593524939) (lf 909828290939273254) (lf 119860593524939) (lf 119860593524939)) (lf 2023669) (lf 1867876)) (node (node (lf 97318390292621) (lf 1130514569895690302) (lf 97318390292621) (lf 97318390292621)) (lf 981901281160872082) (lf 3219847) (lf 8412697176895033917484))) (node (node (node (lf 1695903) (lf 125358956118106) (lf 1695903) (lf 1695903)) (node (lf 16644571321) (lf 6493920523659648335884) (lf 16644571321) (lf 16644571321)) (lf 1008928926708908190) (lf 3162443)) (node (node (lf 120409073868947) (lf 1130494775867523092) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042086981) (lf 8560226083593100328986) (lf 55531042086981) (lf 55531042086981)) (lf 8121032805) (lf 3383707)) (node (node (lf 125905692565637) (lf 1103500666968145956) (lf 125905692565637) (lf 125905692565637)) (node (lf 129756131049612) (lf 972878685991010346) (lf 129756131049612) (lf 129756131049612)) (lf 2040053) (lf 8486340029205837201436)) (node (node (lf 1433647) (lf 1103509466014089296) (lf 1433647) (lf 1433647)) (lf 6376071191) (lf 3293453) (lf 8265096210403906191418))))) (node (node (node (node (node (lf 548883) (lf 125356808634426) (lf 548883) (lf 548883)) (node (lf 3154468903) (lf 1130534362850115672) (lf 3154468903) (lf 3154468903)) (lf 5973385289) (lf 3260687)) (node (node (lf 2214731789) (lf 126458870415456) (lf 2214731789) (lf 2214731789)) (node (lf 32439015923739) (lf 7674512144379207122956) (lf 32439015923739) (lf 32439015923739)) (lf 53332690018337) (lf 3178833)) (node (node (lf 981886983952621714) (lf 1130507970007253012) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 97926681115943860034904068) (lf 101166210138144) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 136904835915977) (lf 3539327)) (node (node (lf 125355869642884) (lf 1130496976098770982) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449747535) (lf 999900284157935664) (lf 7449747535) (lf 7449747535)) (lf 2023655) (lf 105563585773596))) (node (node (node (lf 2483134469) (lf 8265060189303468556360) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 8559982879317617229832) (lf 1450033) (lf 1450033)) (lf 136354006204616) (lf 3244315)) (node (node (lf 1204243) (lf 1103475376321282056) (lf 1204243) (lf 1204243)) (node (lf 12953559213) (lf 101164465553420) (lf 12953559213) (lf 12953559213)) (lf 827491) (lf 3440987)) (node (node (lf 103364630315148) (lf 1130514567211335702) (lf 103364630315148) (lf 103364630315148)) (node (lf 57730333810761) (lf 828759099465662500) (lf 57730333810761) (lf 57730333810761)) (lf 1630363545496010794) (lf 123157785346106)) (node (node (lf 7046733833) (lf 1130500274902138922) (lf 7046733833) (lf 7046733833)) (node (lf 101553310987325458780586000) (lf 1044946176573243466) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 9187586568371679461560) (lf 119857237147676))) (node (node (node (lf 13422895236) (lf 8486457149184428113996) (lf 13422895236) (lf 13422895236)) (node (lf 1532083) (lf 8560081958509419560968) (lf 1532083) (lf 1532083)) (lf 120410684874907) (lf 3309867)) (node (node (lf 117108525670547) (lf 1130531058946473992) (lf 117108525670547) (lf 117108525670547)) (node (lf 175926223028256) (lf 828753600833699860) (lf 175926223028256) (lf 175926223028256)) (lf 1099008067021611234) (lf 3408231)) (node (node (lf 14966579351) (lf 1130534358689366042) (lf 14966579351) (lf 14966579351)) (node (lf 5302231115) (lf 8191291207615796346916) (lf 5302231115) (lf 5302231115)) (lf 7449927759) (lf 119860995244116)) (node (node (lf 102266125508770) (lf 1130531061630828592) (lf 102266125508770) (lf 102266125508770)) (node (lf 1008921229322158224) (lf 8560262142076933308496) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 7449862207) (lf 7822338316140471222316))) (node (node (node (lf 918820095555379332) (lf 8412724220483030745172) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819259559) (lf 8560226073697495678984) (lf 12819259559) (lf 12819259559)) (lf 1826911) (lf 3162431)) (node (node (lf 10404224882845128286226) (lf 1130514566540247052) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 5033730115) (lf 8560027923010472411158) (lf 5033730115) (lf 5033730115)) (lf 15504007335) (lf 3539321)) (node (node (lf 12013854883) (lf 1103473179177041956) (lf 12013854883) (lf 12013854883)) (node (lf 59928820162635) (lf 1071957877524906022) (lf 59928820162635) (lf 59928820162635)) (lf 2056439) (lf 7822194192156302082076)) (node (node (lf 130304007577765) (lf 1130534361105285182) (lf 130304007577765) (lf 130304007577765)) (lf 51133264076821) (lf 3350935) (lf 9150593961442522431532)))) (node (node (node (node (lf 1335429) (lf 7822338327135587500096) (lf 1335429) (lf 1335429)) (node (lf 7449468967) (lf 5460866824533992112136) (lf 7449468967) (lf 7449468967)) (lf 8120901705) (lf 3195157)) (node (node (lf 3288473609) (lf 136354877866086) (lf 3288473609) (lf 3288473609)) (node (lf 105015911276715) (lf 8781316788803793485836) (lf 105015911276715) (lf 105015911276715)) (lf 12986944728738600517664) (lf 3342673)) (node (node (lf 51129505521691) (lf 1130525562193559572) (lf 51129505521691) (lf 51129505521691)) (node (lf 13826064578) (lf 122058139484192) (lf 13826064578) (lf 13826064578)) (lf 128108541542600) (lf 123155772080156)) (node (node (lf 11745419427) (lf 138001058676774) (lf 11745419427) (lf 11745419427)) (node (lf 14027448523) (lf 8560226095687728234544) (lf 14027448523) (lf 14027448523)) (lf 25233924184) (lf 8265060165114212745244))) (node (node (node (lf 9463472261) (lf 8265096218100487585864) (lf 9463472261) (lf 9463472261)) (node (lf 4362477613) (lf 7674584199774221926408) (lf 4362477613) (lf 4362477613)) (lf 52233044189259) (lf 3178785)) (node (node (lf 10134659219) (lf 134702523547656) (lf 10134659219) (lf 10134659219)) (node (lf 4362592315) (lf 828747003763834900) (lf 4362592315) (lf 4362592315)) (lf 15369789603) (lf 3318163)) (node (node (lf 4228128799) (lf 1130534358420930582) (lf 4228128799) (lf 4228128799)) (node (lf 14564335817) (lf 8560081973902582349860) (lf 14564335817) (lf 14564335817)) (lf 893005) (lf 1572928)) (node (node (lf 1333122667527831560) (lf 1130517867088445482) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 12396644407632368042000) (lf 999917876880851032) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 893021) (lf 9150593952646429409308))) (node (node (node (lf 9887652997286160605188) (lf 8486484170782192386124) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12550824083) (lf 972878683709308936) (lf 12550824083) (lf 12550824083)) (lf 1126020317460381850) (lf 3522861)) (node (node (lf 116558702747794) (lf 1130484879725854732) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115691389105) (lf 7969786154746709934100) (lf 106115691389105) (lf 106115691389105)) (lf 1099008067021611172) (lf 3457387)) (node (node (lf 10625612834976808796176) (lf 138000118136864) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6107521091) (lf 7674611237864660615206) (lf 6107521091) (lf 6107521091)) (lf 16040706222) (lf 136353669906516)) (node (node (lf 26941055131661) (lf 138002669437008) (lf 26941055131661) (lf 26941055131661)) (lf 6107603027) (lf 210014103650366) (lf 112161729380396))) (node (node (node (lf 647185) (lf 9150611997831264501844) (lf 647185) (lf 647185)) (node (lf 855785096216887446) (lf 8781650052977196253192) (lf 855785096216887446) (lf 855785096216887446)) (lf 778331) (lf 3408193)) (node (node (lf 102815008792731) (lf 1130534357749841932) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161633475) (lf 7674584209669826576410) (lf 14161633475) (lf 14161633475)) (lf 9076870068535266394278) (lf 3391869)) (node (node (lf 8338730055520019054755) (lf 1130500274499485732) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 8191291208715307974694) (lf 44535388872717) (lf 44535388872717)) (lf 2056419) (lf 8486276978811053899804)) (node (node (lf 130303739076749) (lf 1130517869235929162) (lf 130303739076749) (lf 130303739076749)) (lf 12544200349672429731860) (lf 3227913) (lf 136350985551916)))) (node (node (node (node (lf 1597603) (lf 8265123235300205346880) (lf 1597603) (lf 1597603)) (node (lf 12819243183) (lf 6124985639985762959368) (lf 12819243183) (lf 12819243183)) (lf 12691900407449987481672) (lf 3162391)) (node (node (lf 5436219409) (lf 1130484879457419272) (lf 5436219409) (lf 5436219409)) (node (lf 9224227824150620029098) (lf 7969732107153134878732) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 141302345441489) (lf 3490133)) (node (node (lf 86322065875085) (lf 1130488178931875862) (lf 86322065875085) (lf 86322065875085)) (node (lf 15436726466) (lf 6494001601647080685604) (lf 15436726466) (lf 15436726466)) (lf 7449976875) (lf 105564659515436)) (node (node (lf 3288653861) (lf 1103496269055787046) (lf 3288653861) (lf 3288653861)) (node (lf 1695947) (lf 972881985465417790) (lf 1695947) (lf 1695947)) (lf 136905775325369) (lf 8043735265026314502172))) (node (node (node (lf 11074117765) (lf 8265123239698251857992) (lf 11074117765) (lf 11074117765)) (node (lf 864788446912544912) (lf 828753600028393480) (lf 864788446912544912) (lf 864788446912544912)) (lf 50033349713947) (lf 3326241)) (node (node (lf 10403111059) (lf 137997836648456) (lf 10403111059) (lf 10403111059)) (node (lf 12953575599) (lf 101165002129428) (lf 12953575599) (lf 12953575599)) (lf 1876069) (lf 3514795)) (node (node (lf 6375596059) (lf 1130496975293464602) (lf 6375596059) (lf 6375596059)) (node (lf 14564270217) (lf 972878685588357156) (lf 14564270217) (lf 14564270217)) (lf 7315497005) (lf 125357748158536)) (node (node (lf 3959808043) (lf 1130507971886301232) (lf 3959808043) (lf 3959808043)) (node (lf 123709085556937) (lf 936859778536783940) (lf 123709085556937) (lf 123709085556937)) (lf 2056381) (lf 7084387488397454164012))) (node (node (node (lf 95118293082253) (lf 9150593979034708475980) (lf 95118293082253) (lf 95118293082253)) (node (lf 20669825044) (lf 936823494653018120) (lf 20669825044) (lf 20669825044)) (lf 6241869853) (lf 3391797)) (node (node (lf 1237015) (lf 1130493675819008012) (lf 1237015) (lf 1237015)) (node (lf 141300197695665) (lf 7674755343157132083220) (lf 141300197695665) (lf 141300197695665)) (lf 131407277777123) (lf 3391859)) (node (node (lf 1335331) (lf 138002265882656) (lf 1335331) (lf 1335331)) (node (lf 120410416439491) (lf 8560081975002093977638) (lf 120410416439491) (lf 120410416439491)) (lf 811059) (lf 136354072559706)) (node (node (lf 11068532857727317475340) (lf 138004280049768) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 14295916691) (lf 141303889002688) (lf 8486457131592242069548))) (node (node (node (lf 1433745) (lf 123159932829786) (lf 1433745) (lf 1433745)) (node (lf 1107989974287171734) (lf 6051198665889813790732) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 123160269373646) (lf 3195205)) (node (node (lf 120409073885339) (lf 134700106776596) (lf 120409073885339) (lf 120409073885339)) (node (lf 46734412161093) (lf 936849887898239002) (lf 46734412161093) (lf 46734412161093)) (lf 66527500755017) (lf 3506557)) (node (node (lf 827429) (lf 1130507971080994852) (lf 827429) (lf 827429)) (node (lf 129756332400842) (lf 828759099868315690) (lf 129756332400842) (lf 129756332400842)) (lf 1859763) (lf 7527109337371195686940)) (node (node (lf 8707709976289488486540) (lf 1103500669920936016) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1098997070630109332) (lf 3195149) (lf 8043699252721969889338)))) (node (node (node (node (lf 1409359877) (lf 125357211287616) (lf 1409359877) (lf 1409359877)) (node (lf 16040452267) (lf 7969660047360073564168) (lf 16040452267) (lf 16040452267)) (lf 136904298930377) (lf 3293463)) (node (node (lf 11879456905) (lf 1103472077786349576) (lf 11879456905) (lf 11879456905)) (node (lf 9224227823600260169882) (lf 828755799320117260) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 140752589668560) (lf 3490135)) (node (node (lf 86321998758028) (lf 1130496975025029142) (lf 86321998758028) (lf 86321998758028)) (node (lf 44535120437257) (lf 8560036937906308562980) (lf 44535120437257) (lf 44535120437257)) (lf 7449698347) (lf 123156845821996)) (node (node (lf 7046832167) (lf 1130531060959739942) (lf 7046832167) (lf 7046832167)) (node (lf 1958095) (lf 122058139484228) (lf 1958095) (lf 1958095)) (lf 136904835801273) (lf 9150539909450900865052))) (node (node (node (lf 1188989885118226436) (lf 126457259802696) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 105564995944592) (lf 7674611221371986198536) (lf 105564995944592) (lf 105564995944592)) (lf 12765561280206010400794) (lf 3309863)) (node (node (lf 14161240211) (lf 1103500665089097736) (lf 14161240211) (lf 14161240211)) (node (lf 864796144299262110) (lf 7674584206371291693076) (lf 864796144299262110) (lf 864796144299262110)) (lf 13134568226422340206628) (lf 3457381)) (node (node (lf 10671579287) (lf 1130514567479771162) (lf 10671579287) (lf 10671579287)) (node (lf 128107132035209) (lf 7674701308757696561188) (lf 128107132035209) (lf 128107132035209)) (lf 130307430383788) (lf 119860458373196)) (node (node (lf 102816082649251) (lf 1130517867491098672) (lf 102816082649251) (lf 102816082649251)) (node (lf 1008921229322191048) (lf 1044949469739221060) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2007277) (lf 7527136367765052981292))) (node (node (node (lf 112710479093893) (lf 8265123246295321624660) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819308695) (lf 7674755336560062316552) (lf 12819308695) (lf 12819308695)) (lf 6241820749) (lf 3522869)) (node (node (lf 1269787) (lf 1103478675124649996) (lf 1269787) (lf 1269787)) (node (lf 1153027620231151792) (lf 8781587009179482718228) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 131407277777063) (lf 3424633)) (node (node (lf 11476967587) (lf 134705073340448) (lf 11476967587) (lf 11476967587)) (node (lf 119860593516738) (lf 936849888703545382) (lf 119860593516738) (lf 119860593516738)) (lf 2056437) (lf 1884262)) (node (node (lf 130304007577771) (lf 1130517868430622782) (lf 130304007577771) (lf 130304007577771)) (lf 1744981) (lf 3227907) (lf 119858310889516))) (node (node (node (lf 1695919) (lf 126458467762266) (lf 1695919) (lf 1695919)) (node (lf 1531963) (lf 828743704692031500) (lf 1531963) (lf 1531963)) (lf 123160269275294) (lf 3195211)) (node (node (lf 837756402579759250) (lf 1130496974890811412) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 55531042021381) (lf 8781650062872800903194) (lf 55531042021381) (lf 55531042021381)) (lf 7047258185) (lf 3408255)) (node (node (lf 94569074278532) (lf 1130522264732368932) (lf 94569074278532) (lf 94569074278532)) (node (lf 129756332400780) (lf 1044936280029069354) (lf 129756332400780) (lf 129756332400780)) (lf 2007269) (lf 102265050841116)) (node (node (lf 3288719403) (lf 1130531063778312272) (lf 3288719403) (lf 3288719403)) (lf 188022797303890) (lf 3326221) (lf 116560715481146))))))
set_option maxRecDepth 524288 in
private def p28800 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc0cb894a99ff18cc67ec6d90bdd33de2d58c2b1171178612f89b519ee24742f0812d129933de0418cf68bc326d448e8c5f19f6081403986050bc2186c67880d899f716ac1c58cf99856265267bc08f0112229464588da99e3029c0568cf099eb09440b4828a99e7072c0e68c91135933c664e893499df16ac6154ced8126023c44e4ceb825a04cc4984ce98dd617da5f6c55b0b622fb436a45e98bd21732673cce313f5339601b806480870ccc0214ce3873a334a670c6010dd217d266fc02f00c933762d685ab10fe202407187b499b7010c66cc5b7005e00c40924c8f871e323a2f3c0730bce182a66bc60500e5323e2d58c8e99ab15cc2b3827499a716ac2404cd180260722667c21d039133362d5838b185626ea665c5430fd933262a1875e991b186c06c49b598be097411085b70b6616b44da82e3057e09ac094814902823232663c033180d331604b83870ca526d612e89b4998700c40204cc1997601ca65fccb900e532f636c861a991b08144918953127602b404980d9191a32ee30d86d90c0932e63038c1d01b1194e0398609046217962f28652994b32944a1813b122d329609981371255326628f892699271ba430b468380e61a0c2f54c8d93a60e340394c7f84ba26a2314c6d10c51317e62f85dc8bc70b040a745dd8bc626142ee8ca51346066464645e38bba32942f181e5006e272462f8c99134518e609980d88c331ba431c45dd91de25940438c93029205140a08a09125e251c08680ad18fe036430b85dd0c31324e2f18cb5042e16b464982be996f1bac3124cb58b6e16d42d681f703f608746584ca58bc616dc2da85ad00ea01dc15f8235194a07dc659c1fb1963057c0e44ca58bc616b403a8077057e08d44e485b70b66026465282e293b30e6424045e38bc62762657c62f02a131c62db85b30b5a31c2656c5ad057e02041608381029e32ae0398ca98d0618ba64dc5ad0b56040a2f1c5ad1936178c4e482cf057e328603a82368bc732444d985e3039a26140e788ef1942329665288ca994f02b403986010c0617762ec85dd0c5e18940a8846901d1329612e8ca3833a268a650c037193f02640204c9d8282318a64dc077192226cc2f18217139207344c281cf11de08844d180371933067402088ca992f185c37485ea990318c4503c6eb0c1d178e2f189d9059e27245038181130a065c12e89a28bc7178c2d682bf140e088410b89a31392065c0c089848bc716ac6408075029205140a08a09125e251c05685e318b9325621a8c5c99270b3c4ec4c918b5a061a647c37106b918fe2f2863e991b232c645c02f0081322637f86cd8de21b32643c217013608ea642c63f00e617943044c838b5a16ac63d4187843a07120c0c181001e061a640c96518ff04a42d685ab025604b44a38c7b125d31f62408a0898f702dc08346838dd218022f1c94712ca31e463a85b70b5610d43b480e902460484314803500d2178c1b0868306a20b9c4f64c798212042c086891511de31de01a806498eb16ac1c48c5d985627d2503c5b50ade157c2638c5d140e167c4ec4c73844231b60ae819498bb317463687ee98e301dc04f82e3057d31be2da856f0abe00cc2664c6d855a281c20184f10b962f5e5eb858a98d7004400b817e98d3172c2f4c6fb0bd2319e37685b098bb16d42b7855f098d281e62e8a0698cb15c42af83f498c716b42d58106940f281c49785ab07fa28240a48c61873a1202362c6db0bd21b1426a4c5f84ba276262ec25f13b1311e03e82be8cc316041fa4169988e19820b3c16702d215ea62dc57d083a141c2d04c598b02171262bc05906fd3116622866098ab1b7432bc6f10cad314e2ec8687075131460a482bf189701fc23f44918b62124462586ee989f16142be85d304f61692626c1630031312e37886b098931bec623c6fd0ca9305e12986598b62305c32c46958dc21a52348c6910d471bf43514c458dfa1b6a34dc6fd0d35310e2d68299053609340e14c418dc2196225ac013002a12d261fc059024530f610e81c09877086c0e146b38a720dda1e4c58b091a1b7c37086b2877f0efc03c83c8987315fc1fa4b8b880e0f341f64aad955a074c5c5416182c2057c6114c378532308c0af8c35843a070a619c09f008130c61a08046985f02cc0654c2d85d22ff2615c39705d20d7a614c859184f2174279885a8b5317442d44c258196004c0c1429d8b5a0a8c14e4c238b5a0a72610c07500f211e2333c6e90ccd307e15385c4983b1b4430e4c1b8622306626c84e10af51af62d886bd182f1b84379416382c2058c2bd4c15872e0c3a609c39906bd30462d08583062d303e1d08080981b02d41ee4c0b8b06169a604c0af0199301e19f8044980b15f42d44c03813e0112600c6e90d0d2ffe10c855097fb0e5c1ac447b917210d4461447788f601f423b4bf987222fe25fdc39106660c3a5fcc333078d2fde2d882c50dde1bc43374bf58a7a15c42b18bf3855617125f8c2a90b892fbe22a834b0a5e10e42d886a317db1bf437645278a5e0d2c2934beb8b1a12fc5f4c6dd0d771bc435d4be783aa16c432686d30de92f9629e85c497c711541a5843e97c3114421d4bdf816a02fc0904bdd876a0ef40404bdb8b1a2f662e58bd78db62f5637e86fa97a702fc0804bd1881a2f3e2048868979b0f541eb80189797114423483d10871) (ReplayFast.packedGroup 6 0x1874368860700e60824105819509d6279a2f1c0850bc506ce01e81b31b4605040d98d5d0212243c09480730c0223e437485f70c5e073c69d89509abb08240ff89b6836704244878141025201f403d81b30bc623e403982090416153c4f348f99b4a04a430086050dd21b64317861b01b202a447c8d3b88da054247cc8d51a2e23e22f1c07d00f60234048895b11aa323c6ae8956836704246b08129009602142fb81cb0366074403986010dd218bc2f1815d1a7605fa2fbc085028204a403e804f1aea17dc18c86eb0c0601cc104820b13ce13ac18a490f9ac236940a18141025201d403d85ab0b5a27844b089b1011a08246de80730c02181437486d90bea18bc30d8d9f01b20b0416180a7000202a44e18105121e08dc0848d170396013c4754dbd828616ac6dccdb91b7730ac4f84db980fa01ec1c58da9141136de28f89f09b6b153c4d148fd803a007c46d8d1711f936ce0118325007d34062d58d009b630e342a78c749b5f08444d94d5d8a3e35726d6c5ab185625e26d2cc83028624ac0a089251b4a24746d585c7125d36ae03e807b1b5313ac2a94da789120eb26d2c141190615cc2b3818904f1368e0468ced12a136861c68c749297253c6bc894a9b3f04a42d585ad01b2053c0538d9e995301cc65481549b3f04240824d9d871201ca2f1c12900ea01ec2db85b503f2252c2f182369b3702b4099828501ce36666b88cbd0c4d32c606e814504e125be2d6896f1962269a6cbc0af1b21363e6c789469af3057c6bc4d958426153a6c9c07f078d30062448385180136460a380dc9b1f0a144d946798db219e26c6c15f03ed362e0fe809b1b0e261c10489911b130b3c11e4d878b5a07740e24cfb870233ec4d18d858432153a6c1cce100e5360601b81e11aff057c0bf4d7d8c0601ca600c073075a30043004d7b934e0a144db4d798b5a076c0e349f3807227ca6bac0851ae935de2c4827c9aeb013c01f8d7399fa17e26b8c0ad01b135be22883d11adb11a421d4d6b8b5a05046b4c217057d355603d8d54835706ac32086e29acf318c05881269acb08bc1644d3b8b6e16ac2d6800d007200dc69d4d63855e0b126b0c5ad1a89357e67789569abb153c4b24d5b8de2198a6acc08d025a053c06c8d57997a18ca6aac0750479354e0188c329aa301ec06e4d4f8d1e19b42ff46478c8e1abc2fe4d4d9266352e04d81e5046d352610a823c99cb026c0f28ce48bcf179c3474d4784ba0b7a6a2c165043607226a1c48308ed35062c68d3f8b621b7437886ee8c831b4c3204d3d801a00bc69dc127020934e665581529a6f01d46614d3584323442699c54f125d34c60cb89769a5f17844c546a58de21a92696c33107851b7e37086de8c1318240394d2b927a320c4924d29990624ea349c6f10d25349e12182529a4b15cc2b382789a470b3c49d4d2188da173268fc24304a1347667789dc9a3727741c589e69a3316b40e381c5002601ec6314c83827e320a68bc5ab0b5a345a483c5ab0b5a007400f88e5120e345e0588117020934561128d11872a153a4ebc6fd0df61732307c60f0dd617b238ec9370a3e24fa1fac2270e3a26d41fa898f032e06740cf89731162275c6888c7180ea31c2688c0331a070ce4022471d87ea0894681898f032e06744b988b100661c7223dc47b1135340e11284eb0a9533de1d0854e99eb0e54040455f83fe08044c343f5844e157c2f082250a820ab467a8cf704ba24d468188a5034606a44b4899f007205fc00983f49a0700c438e4d01871233e267bc25d0b6e04844a6893511fa042c3844cf5844e17841128c9d0026003412e871d114a05fc679c1a312d133ae04c8cde99bb08942a74c91816232724f9c15d02fd23d603a8c768e2b1c5447a88cf0216234a47ac113021a23d238ac8f91262044446a455f8abe27cc112871d001a32740cb87148e3b010403c854e8e2b16b438a85ab0e3a00cc66c893301c61c222afc9f3044a06740cf88c709ba152a1fac5b70abe16ac2d685710e3a1c545ed80e30e4a1c242cf812107ea0342637c07d0a9d2ab61c0854e93e717644f981290b56320c62f8c9111ae147c61589ff92ae04b449349f384be245a4bfc24319e9245e67589170256246246bc129129e04ac09689371906247a2ecc2270bb1151e303863d00e6151c0c645d998be0814680809319ee34544f980730c02176434385e118be26d42da856f0ace157c4bf8041008e026419c8cb509de131c6488ccb0302340c0cb88d692ff17844da8c5f0b6e00340178031193a049c4bf8c6f0ade159c19c833309de25044ff84d319b925fe0178cb50066024c4da8c5f0ade159c637831906720cdc1d683a909de122c1b18ccb155a25fa637cc6f002226d42d6856f0ace012403a807700f20afc188827b0a2613ba4f9ccf718be178410285ad0b5630ac68889f30092011c03a807700660afc67982c1198927ce2d58c2b0672067c4f94c31806630c268ac38707163442689c149090134462d58c2b13de0284687c333009133de62f85e1033a343c454851f19ed343e2d6821d038a32d40f08d049a1b16ac61589ac9a03178462f8d01033a2272685cc2b12ad342636c863a9a0f036448f4cf399e625e2682c197033a2282681c1d3039e25aa680c2050b5a3404020807500ee026405082bf196a23544ad82c1192233140e7894e9a03)) (q (ReplayFast.packedGroup 6 0x36a4071cd1b050a185c47c80e28c2f24bc1c589268bdf35846d488f28bc31784104820b1b52279a2f0cd61135636a468e434d80e200040a381b3025201f403d85ab00e6180c3758625185636a4072834d01ce02b464c892e869b000403880e50c021ba431781290b560a1430b40e58c0a1b6430d8d4a80e318f44b4807101c717844b2407183663584479807101c2038c08480e500fa042c086834d071633bc48588e719ca23d44bc81cb004205640dc86450db2177c2f7800b007e246e1728319061d0d361a68c5c91e734341c589b28c7b00040a481b31ac2367c31e88d19a3a25ca31ec001028e367c09485ab00e6180c30286eb0db2190c30d814b185618f448e89648c7b038c084814701ca06cc6b08129021604346b888f311a2339431e414b8366358409480730c0a1b6430d8d42800300040d98d61025226146cd8d890296367c62f820b00e6181436c861b123635c4495491b923606cc6b08985000236240a58d9f18be082c6cd81290b5610d46158957194e249a48dc001036635844c28d890296367c62f85ab1a16038c0848001036635840728d9b025226146c4814b1b3e317c10580730c061bac32185ab086a30ac4ab810b021a242c4738ce511ea072c48d4d9f9b5606ca6cdc07d00f616ac2a78da11b7136260d98d61130a05142d589691b12362e6858a089b13362421a85c718bb16ac62e4d898b562784615843513b926166868435136125ce4d5820b13cd185e30b8972923706e40ac89850a3e36b247fc94f021623fa31ec91f11a2246c47a81590c7935ee03a8d7580f608ea6afc1b31ac200046a6c71d128d352e00081b31ac224dc09481471a8735c448f4d1d841236ba4e5ccfd0d1503960d98d6101ca269c03e807b0b5630ac4dd8da90cd3147c4e4434f850a001c1a780ec81cb01f403d854f01c9194e03986070da219a415840e581ca25940d980e51ac2253c28f8d5e81cb16cc2db81b300fa01ec2a789b505be358400085ab0b5a194c11788190fea06d44d989371356171c07280e31362051c6ac891e8ca706cc6b0807d00f6153c4da8cc10b6616dc16f80010252272c2d686530fea15146c789e693970b0c4f389cb071634724e5c2c3000224f40d9812900e618144e586d9124a186c6b84d018c0201ca66ac2c3050a1eda4e5c263139533066ae8203135506ce03e807b0a9e06ca4e3c4dd138d32561428800929730ac4ee41b3836605144a58c7598ea083c108899098eb268c10689e6929733540d98145198201ec2d6894b134625944f38a0918ea26cc0e4815f0332261263ac001128e04a463a80730c061bac321862500ea16ac142815b0372072c63c8c9501d5252e660894b1a02266a69dc38b1b75340668089b10b56342e28f8dba9a0301ec2d681c91303057c0cc8980929706cc0a2894b1a02342c03d819d12df06644b74d33926a067449c494b800216ac4a589351a6630ac38e4d33800225ae6bc81991265252e680896b129a06644a5496b871a335409480731a02180437485f5036605142e3807b0b5a26ac0e28d87039625ac4724d0b8b8e2642680c1b3028a16ac6158cfb8b8e33e628f89dc99ab01ec046808f010a02444b2895111aa256c6c38c8f129e247628f8956836706cc03d85ad123a335448f81c902be066448d4cf189a20c5a66ac1b300fa01ec69981b319de3262660c5730ace0524646c14704f117862d5838b1a1506ce64681b30bc201d403d819d12a636244a8497382922552483c6f10dae156a471c2ad04f118f60e581b88bc70cbc1e345e1929a06ce2f081b3191a178c0a4899b1a0233c40008935011a04a403e807b1ae2356430e810d0da2236c3038d8700e6261c1058db48bc332340d985e301ae01f403d898b19aa153c2f045e3800206742f1893912760b3c48345e38252067404680ad1ae2356430e8109021a1b4448386070c7a06642f182cf11c633944b94c8d81ae34924b4c07d121f01ec2a748f9815a039c2d586250dd618c430bcd4302a106ce160808d000204a403a807b0366241c49a8d710c2e187437486d10bea181c4878073191a25a401081a31316263c11b8d8b039623e446d4c8d800224d4160808d00ea01ec116898b19ca08dc46d81cb12d7007447c490f9a02266c0a48991058633ec4c54907800201d403d819d120e08f449c4907825206740468d710c3a1b44303863d1aaa06642f148f9821a013a2fbc9b31af226122f1c12900fa01ec4b7815b040e01cc0c68ccd09a2154c4e441b3858206cc2db8001024604a42fb8d710332067430d86d90c4e02b4084807b0bc603a4073843511f225bc4e181b1029235ea47cc07b1b0e352c4c0896b0292366c4bb45f7800201ec0ce81991a9a24e22f1c5b70002048c03d819d033233bc4bc8d4b137506ce000810901ae04a42d58935015a35c430d86d90c4e03a467c85730ace10d44cd814904f100062b985671906050413c807d00f6243c6d88d611b4a050409481b31356253c04685f700e618142f186d9000232322fbcd6100fa01ec108854f1365178e6d28d61129e02340a089ab121e04a403a807b0b5616b430086050dd21b642fa862f0c3603646cf80a705820b0c08289a7021208dc47c81cb009d06ce2f18da5028204a40d98001120e03641048cc08367178c6d28141025201ec2d585ad0366041400980a701b2) (ReplayFast.packedGroup 6 0x16ac4c288f908ce171c64a498591a2369400148d18006358446882ad04ba36dc135839f18be248e4d4820b00e6181436c861b1ae2248a4a9cd5702a92346468839d01c523460018d61073e16ac46888f9930a26aa468c0031ac20e7c468807301c216ac2d689ed0b8e0d3c1428802869f0e744d840e3826a04dc4f040038002000c1a7838101c6361410b8c5f1b420e2c6738d4319c627c2071c38119a6038a1a7c00311f20d3c2d6821700020afc1678d1b139d0d3e47c8003000203842d585b30746334c24f834f129a266c2edc48910ed0d3e1a78217055a176c48dc54f13cd23e647c80030b5a085c00082bf059e0e444e748f9800223e4671834e91f3000c1cf8c5f0b5a085c00082bf059e263c0008ce30bb719fc00082170b5a0afc16085db13a519fe00082170b5a0afc16789528bb7083c03986010dd218bc2448154869f04dc2ed400380060d3c4ef80a3000216ac33f8d8513ce30ac4ee8081042636f233fc003069e18ee1c889de869f00042d5834f070212042d5863b1b4234ec504463b870236121a7cd5f0c7636144d180030c76361463a85ab18560d3c47c80010b8e27ec4d885f781460d221a7c13500e6180c375867f0c8618940708a010bee3174051828502b60d3c1a880eb03720d840268109039601ac477463b80060e7c1c889fb0b8e2802004c6eb0cfd000e00180010b560024240434984260202004c39d000703842d5800301c600244f08137185627746c28c7513ce01cc30186eb0cfe18ec4ed40e38b560e141c18dba8013000c6c28c750b5630ac09a80730692246c00488f9026a038430186eb0c4a0a1407680a70002037407143498b5630ac63c834911f232521a4c5ab1856002630186eb0cfe03841a485f6800703842d5807f070200244f0813718560e7c4ee8c7513ce01cc30086030dd21bac2fa867f13b6000c64c8dbd8a3e26aa64cc5ad0c2e071447281cb06d2014a4edc51f06a226ac1b4861711c918ee2d58c2b13ba0b9c4ed4009870203842d58135073e31d403986030dd619fc61589ed001223e41a4c5c713e226c41a8861706d223aa004c39f070204d463a807313460d2418c86050db218ec1728009062613440c649ed8c061bac312813518ba17dc1a789ec9347266c2e389a2869316ac6158c7913da171c03f834893db180c375867f070203844f68c5c869332641a489f098f3180437485eb18f127b61a8836313d932561d185b3093e03842d585ad141225942fb8489192923fe06e813500fe16b400980a7015e072407680e9050a23fa6dcc393010136de06f812b122e09ac4aa4db5813636ba6d8c5ab06bd36be10a80809b5b253c30b88d491d323a430b89ae9b570c7c1d34da5842a153a4e3c19d0342271a6d1c07900fe08ea6cfc3a11b37088c2a74d99874236126c4c393074228026c3c00119a503860708d5f8002338a2fbc9b31ac2268c0cc85f69303080c106898a83670e8424040e18b5630ac0d980e1011a258230bc2131b0d03864c081b3141227c407089e10c2e0d224e9c0010b5a085c4e982be8c2f16b46b0821d0c2d176e095896081c326040d98a0901c235841a440e1930206cc50480e10693147c4d840e18366266c4c08a09071604d4108807301c206744e140e18c061bac2ed86010dd217d40d985ad0426361c0e281c911d6072c0ab801d139a013c1a480e1001534be697898e9a97026c1bf4d43871e346e051808093cf317c4f341b38b5630ac0d949cd803a014a0d9c435036627344ee8221042e25ca4e6c435130234320d9c981086a27d40d989ad0416368409b89cd00e633560468956939b260421a8137000216b430286d90c3634344ee82bf139a33544ca4d0d8b8e27d2685c079047933561358d71069927360ce89cd059e26ea0d9c4350b5a35840e4899502be06ca4c0c98111e6086411189c3033a266a4e9c2cf13a532662d68d610c2d260647984350b5630ac111821912e726ec492c19d132923d60e78cd48bc316dc2da85ad038a0724040815f0bc123ce1cf854e87eb07341fa4617839226044cd45e1813a07ea0d9c19912f1052e1ca80e5843e153a000c001011a021446a809112b6323c4ab81b31ac2253c4b4851f12c900060d9807d00f616ac0008c2b1b52357a071c92f13ce02b414280ec800300040d9812900fa01ec2d589730292051c2f08969029630ac07286170c4a1bac30180e300e5185e07480eb015a0a1449240e580f601f40d981490bc2358409488f301ca01ca0a5c96912e6051c0a48001025216ac0a588f51856185c68d80ad050a31fe6cc80ec91eb052c4b4807b00fa06cc4b981490bc2051c000812900ea16ac03986030dd6189432188f51856326405680ed050a33e263cc003007d052e4b4807b00fa06cc4b981490bc2051c6b088f3029525ce0d98d6112e625a403d807d0bc2317c1058c7e92e725a40d98d9b00023584094807312e6097462f8c790b5630ac28f89cc994f0c6401f4c79836635844d449738c061bac3218625025216ac4b980eb0c7a0a144c2c91d13cd25ce09480750b5618f447a890b123b30ac67c490b8b5630ac47cc5c71b6d23d64b289e718f20a140e580ed000a06e231ec9ab0c1726c42e389b28bdf182c039434d925610d44934071941210d462e4001836604a403e807b0b5600040a4814700e217841a685ef1856))) (q (q (ReplayFast.packedGroup 6 0xafc1608947036e1ca2302c8f313d9000e09e855f000216b4110825d057e16dc2d9800305c616ac2d68001020e029c64d8109027a0884135867f00f20e04656807319722462001c13d0abe0974001893a8abf04f42b985670abe177464188d11ad60b3c13a45dd811a000c498455f827a00042d585730ace16b42ee81fd057e0b043028c831936041c13a81090026029c16781c90abe251a302c5ad027a00040fe82bf000624d41008d23127117762ee813d0c0a151462f46058bba0e0466e813c8bbb177409e88d30c0a0874112866918be1c7428f89248c0b16ac2d68001020e029c64d8109190604f415f82c100e6180430286e90db218bc30d814f01b22462469c9230bbb04f400180010ae6159c2d68217057e0b3c6948274827b16ac2ee894b00061774695893d0b5616b40008107014e04f446888d3132235844d5860b0a3e279c4948cbf0276367c4f048d3827a17740ce89b68c3b0e6c6cd45dd8b5630ac46985dd1ac227b464189a911a617746b089ed0b5616b40008107014e04f44688c831a3a18744938cb900e60e046d0848113e1187646985dd1ac227b42d585ad0002041c05880a7002a04f44688c830cd2347430e807307020e241c58c7c8c3b358430286d90c36187428f8d068c3b180437485eb122a007c01f81a90632283427183128bbb000c00085ab0bba318407045dd827a25cc4698c75027a248c64188d10b5616b400081070026029c48e861d0362236c2ee838b11f1236e68c81cb0b5616b40008107014e326c08488d1190601cc30086050dd21b642fa861b1242067447e804f11b60784679492181b2248230ec61d1b0e24ba491c0031a65247e161814e8cd326ec33489a6923b16b403f81c91559234e1cf8d9b027a0e7c46980010b5616b40838015123a262c18b84dd0352267a48ec13d073e234c00085ab0b5a041c00a813d138e0c5a469c003124624d2219c433085e2fb2468c08d011e254238ec8d1134d182e6ae8cc1134d04f62d588e90c16279c48e860b027a084c4d5460b91d200042d585b50c16234c6b082150cfe1c744f683a306ba352c6d748d38b5630ac47485730ace234c4b5461d8b5616b40008107014e320c1c5851f123e036430e86d10c0e01cc046894e925f000c07085ab0b5a000408380a7190628244978da10c3a1b4430389ef00e525ae001893512d627b24f7c08d12c919fe2db85ab0b5a19fa4f6c0031a99182e2d5860b18a635844f689850a3e30ac1c889ee928f247c6ac894e8e3b000c0008941128e350c38e4c538006182c62980e100fe23a400085ab0b5a31d463c8c83020e004c05381c918562ab41c888e498f30e444a04c5380fe000c00085ab0b5a0e4c6c48399128227bc083851f002607244d748d3990609e2305c07f11d2000c00085ab0b5a0e740708c531ac234744698107002602c40ca8d611a3a000c07080910702138c30580730c021ba42f5890b01222454506801f065600fa629c003073a03844748c75012201fc00085ab0b5a234c64181070026029c0e48c2b155b0e0455680730c0a1b6430d892f0a3e0364493492f81b224ba556c38100e632ec68348d381220e0403f80030b5616b44a38c2b0e3a24fc6bc8617038a24cc46981cb00e600841b48ce100a5274e6418d24935304e449789270a3e247a4d1c07318a6180248dc20d130d19fe64d8107016219fc04048e9843223ca472c08d0122256a33fc09b024d04f600180010b5616b449e89ab19a2041a070c139027a24ac64189428007000c046808f12a20384001808d0cfd178667c89e681c323a4001808f010a024407085e1123623944f38c8f19f1246e48d88e98006023c0468951000602140468dac8bc316ac4df8a0111d2147c2f040e193460e546c28003011e000404880e1123626da4d1c0030122021404789bf13be246c474496f85861fca494c223155923e64d98d611945178661589ee8bbb33344e440e1937e269c10f85e08007000c49480e1136a17740ce8d2e8bbb000c49480e1136a17744c588f9134e08744b748f98b5630ac28f89ba81c324a400085ab134626a46b088f901c2171c4e940e1925226a46b088f901be03824d4cc79192a31e44d485c7033a357c4cd49a99252328c63c49a39252268c6b089a911f316ac47c49a99ac224a406f839d1351268e63c89a3192b06744c849a392520e740ce89a2935326a42e380e19b1e038263cc003125226dc4e48c791b0e317263cc003073a31762e389c2925324a41cf8cdc925324a44edc39f1b3524a61cf80031252248c4c84929923624a41cf854f043e2342494c003073e366c4c58923938e152248dc28501c123460ce898681c303842d585ad100518ee2d5854310fd157e2af82071315000e0018d61042a18ec1c0854f1b42000467189a88c77000c48d88d1000608546b080010c7609ac494854f18be276c10580730c0a1b6430d8d1b1245276e0008d1b135d24a64c289ed041601cc30286d90c360e44491cd71125118ee4688003042a3584000863b0a9e317449189da98bb346c4ef463b873a0e7c4f6863b0b8e26a24f6c39f072228024c2c391135d248e2e3808101462802468c00311a2246e09a8db691a32614001821504d6097415688d11ac2248c48d498591a2000c4c28d9b13b7358400085ab13a712044d4c5ab1b1626c24c2c0031ac2) (ReplayFast.packedGroup 6 0xe00185730ace09e40a38ce28007000c026893d0b6616dc16f8935127224c4161810f0002226c0508197033e24cc6638944821f250c4988001113624fc2d585b30b6a250424f8489102e0d2c408855f06f50136026800313ba043c0a589b71322279c2d68dbd0bb607240af8d308bb701ec03f8cd28297277400088b313c210d40a585db0bba279c2b7856709de18ea2eec0a10b6e16d42d6833f198e0114007802f03f6071a2edc9e113ce33ec4d5414b93c225542d585b313be127c2ed410f9322052c087447b843e154a232c0330089052e1d0890f19a5043e4f08435021e052c4d58001116602844db85b70b5616d42d68803036a1f7c0f9819f198e2792087c955025626dc049820113c20e2403986010dd21ab421a85410b6616ac2d689df093e122440085cb0df61bfc37e86f10dda198c36b810f06cb090c144410f8a32148414385b10ab6043c1b283cd08c9013602685730ace11ec2ee8d0d191a27c22eec47b0ae6159c6468003009a180c62e89c880e316ac2d680710fe511ee001804d130204d42d585dd132a26ec4fa8957058619a468689f108f61894240447b9376255c04985ab11ce11ec086807f08fa15142418d388cd326ec4ab82c30b6616dc16f85ad135a190e14287f48bbb000c02685dd19c6180a312c5ad00fe0e4c0e281cb03c233140cb897a8c07000c02686030abe19fa301c5b30b6e0b7c091860312ca171c4b046038b5616b416186030b8e23ac30bc10d0f0a0a043ba46038b5628244778435021a1e122eec5ab1392171c63089c288f716dc2da85ad196607121a6c001119606ce28f88a8809b01342d6821f0392057c00181b3132a26ec0cb89788367000c026821f18de16d42db821f0b5a07140e4815f03f600040d983a1010202641a688ac836716cc2db82df03660d3404c85dc869b000468288a4836700042d585b30b5a22b44a889c3013210d40408395093e26fc2448817055e2002026c969000601344d68285137616dc2d585b305be255c16181b30b5616b43f9846f13e1013602683950b5612041a644378c0e01ca1a6c5b30b6e000c16f80eb0abe16dc2da85ad03ee048c1a68285086e11ec21a896111ea23aa23dc5ab0b5a1fcc3dc82c3039e235221bc5ab0b5a254447089c3021a10d43bc434d8b56269c46e894f1362043416184350f0903ae00085ab0b5a22a4456889d08f60a144b7404d809a261c1428003131616dc2d585b30b5a0b7c4a682c30fe610d40d9899a809b000c21b89810b6e16ac2d982df009a06cc04c813508660a140ad86690c061bac31286430372072c66f8617021203ac07380ad069919a633489bf12b627ec0498d9c8cd30e0c0398097012a254230bc0990b6e337c09085e1815e0372219c5b3093e16ac4d3894f136226bc16184350912205a026c5b30b6e000c16f85ab0b6a0dec09181b30b6e16d40fb85ab0b6616b424f85e1050a10cc21a87790fee20043f987b9009a053446a45e18b66127c4d388dd129e26c44d78369058612244084437800222a414285ab0366038a001c00300f600042d686171166264421b89ab1af207244bb86690336279221bc617086e178230bc5730ace185c13c40718a3e01c230bc003028e10dc30b867e8c3710d42e3861a8c2f01f403a86168cff000446585c71185185e2b7856700820124008833909de0c5a21bc969000510ce2d688eb12c227ec08683690eed038e2d9849f000216ac2d6847b118622f444e84891001000e0018001086e226a001c003000210dc4594003886616b40018213038a072c30b8d79026a18f421b80e28cd3027c0078d0281c7000407188b88c7b028c28dc391010110de00185ad042610dc0e440e38002232c1c580e28a2b028c6dc4437813e0d3a219c003073e36521a7c00f0081038e00088a5117a2284449820d004e0da404580e19b06014a001c00301c2353467180e281c30d3c49e8d9901c10d3e6cc80e2850700bc0224281850610dc218851b0a2a2fb2001c5730ace000c13c41b7850210ca001c00311d206dc1a785e08c3b147c4f3434f99c63534485828519c6027c2d585ad12ca01c430d833319b60d3c3bc810d11dd186e50485b3093e28042d585ad050a171c400848912c906de00088b90a3e232a001c61b126e000c0db434f805e300a0dbc5ab090218f2001c94f135a26cc1c581b7000601cc04a898480070d3c30186eb0c4a000c4d5461b800222a404f8605843217761cf80808abf00bc64f41b7836e08241038990836f246c4d5413d843208f2001c43511fd00062d68001027a000c2ee8221057e0b041358605036e245c2af83990cfd06de30285dd036e04f2302c13d0bba00042d6822104ba0afc2db85b305c6186c09e85dd000216b4110826b057e0b046b0867f0c0a157c1d08c5e8c3704f42ee826b1ac2000c6528d9f13d917762d58c2b027a00042d585ad11a6041c0098ccf11a6320c09e85dd0c0a317a309c6d10c25181600188d70a3e27fa2eec13d000216ac2d68225057e0b040d9855f8b5616b40008107014e326c0848c830006157c6ac813b12c1157e48c8131125506de30e89b4800733bc09e80010b5616b42af8d6104420afc160826b0006239466a85dd1936041c4688109014e34d44a3851f18bd000e09e855f044209ac6b080030b5616b43028001020e029c64d8109027a)) (q (ReplayFast.packedGroup 6 0x1124bcc39712f126ae29289a9855a06c414b49a783d608fe04d8068847308fc03b82388ce33104338499f8566091c14b499b80c6049a4cac4a5097d26461e6840507dd1a561e6869493171ad43824695880a34841f786950e01261e2e985c481ab02c407f40cf81aa0034067498592ca19824c0c47306b525ee1e986608aa30e842a8497985d20c424bbc09d00d125ce34b86f292df0f4c1fc496b8daa1b2c29449658aea131a4b0c4670895253e204894f07dd256e156829892af11b4358848c92ab03dc225495188d610f24a7c697129b1b942c7494b8d2a0fba4a3c3030cee1a224a2c6dd0b1d250e2bf8600928303241fc493f895e12b400c493d87a6112249dc2a30b8924ae229892a9273102449949379a7e162a49ac15f038524ce69f858e926335bc35386df0b1d24be253852892570f3c21f4929871619f2493c00d02fd24962e1837692470dfc1ae49218072060a48ec025010e246448dc5dd192617d248cc113009d0ac610182c30561194e10182c30ca52456044836d00520382487c02f00cd242e09f80b701fd23fe29e837c91fb110c5e948f980f201dc2a748f5842e08ea452c04f114a0542479c13901b123be045802906de014a475c23b00fe0f0a474c33d0091239e051823a88f310b423c48e5872611fa470c015016602d418b84e589ca13a42bd48dd85da0bac2bd48db842e0b3c46841f583d607d246bcce503ca0484154823e91ab0f3c21c48d3866e0112468c0a30479232e1c2867c918f051404048c385aa1712460c01d063e0dbc45ec03f117335cc02848b78cda0eb2459c4510bbd08de10c82369163086411d48ad859e085c11e489d82922272301c1450c0522a60a88051114b33a4318426d84da09a42bd48a1873a0c5a44ec225181d226e1ce8314913318442fc489793960e9a449c1450bc120661ce830e902f347c0b4828890230dbc02847f38142301a3e1c391061d1ee624581508f6f137418b41ef83de07b42e242d185a217123c2c67d195d1dd61f480c48e3b05840bf471589161d6a37ec03300811be61c8831683eb0dd403441f183ea170c0f846f7844a0afa37ac687074d1bc635e84c28ddf04dc33e46eb870e0ea213bc0af1a6e0372137c26f0ada09da2a3c20f0a8d1ba60488daa8dc30e146d346d98afa3042369c03918491b462d68c368bbb04b42ee46cf807205fa34ec6e10d391ade37886ee8c931bc4324462d8de218b2005c6d90015184636c86108cfb1ba468046758dd219f2339c6750ce5199633a86648cbf19d432f464f8cea193a35ac6b70d691aae35b86aa8d3f1adc34f46978d6e1a5a365c6d30d9d1b2636986c88d7f1b4c35f455b8dfa156a347c6fd0d9519b6336868e8cf719b433d46358da218d233bc6eb0ced16c637c85b08de71bdc2d846ef8dde16c236ac6f50b61177e37985b08ab71b542ad400b8bbe002a37dc285026a08241584639815a18e2073c12b01cd1bb62c18c5a8b5315f42d446d78afa302a357c039185d1ab60508bf8899315fc26442998b5a0a622d0c57d0b41112e2d5844a889b16ac226444f8b56113a224c5ab0891131e2bf84c6899f15fc26744cb8afe132a266c57f09990fee2c083fa87ef16041fb43f98b020fe22d1c57d0b45169e2be85a68b4b15f42d2429f8b5a0a7a14dc5ad05350a5e2d682968d0b0ba460a467f8066300a335c0a1198d19a600088ca8cc70004460464d800222f2321c001117118ee00088b68c4b00044564623800222a230ec0011141186e000889c8c2f000444c460b8002226a303c001118d180e1128cf48c0314e42e240e78156042c07345218cb61b4c32645198baa0a9c5f242e18a7a0dda16cc1351ae106de01a80ca8367080c118410f8d5e19aa075c2e10b7a0b62039c66d0d0901c637486228007000c00086010006000407581b3021e358430585b30b6e0b7c0018071190600044568ced1132227409c82c3036e225c05480730286230c1c48cbe80e700042d58c9b0212053c31a86d10c0e01cc1c083890902230a0dbc001115222b42db85ab0b6a16b468b80b1112607dc63181cf0f86050c3db85190a4206dc461460180e222ca075c8b900e3180407585b70082327c03a80708c0302c469b8c628bbb02a406c434d83f20a0e04d823c8367000c0d9809f01d601020d9c10f000222e44ed81b28503050c28a414b800222c2087c9d3000503ae01885b70b5616b469e4071824e326a026c17717d5000e02680031ac2276c6a6404d800635840a585b30b6e013416f80031ac216b403889bb12ae26b4161864280e316cc2db804d05be000c075810f00e202841408285069a010a140c0a10b6616dc16f8d61134e26cc4a782c306660a0c4a785b70b5616b4091861711b901c6001804d0b6616dc16f80eb1ac2043c1408285069a01c402085ab0bb701d4219c07909010a062d585ad134e26cc4a782c310320a043fa40718866186c14289c312c20b0c038434d8b5616d42d68031005e336438a837d0ef20d2c3bb410f93b6000a075cd6101d6367c1a6404d809a000445c810f000501360268003021e00040d9c8cb000235840d9404d809a000c10a8cf6809b000c6b0804d029727744d589db0c390136001804d021e19fa026c0031ac234d4026810f8b6e038c04f82151ac216d411d8c8b03f1038e0198c32809b0004454828501c5) (ReplayFast.packedGroup 6 0x38de20288849c6b16b412389b0937711b44dd4e3385d20e5c1ad4e31848e38be15e82969c5b129c29686bd097d24ee2d6893a9c571b743528bca9c530e3c1e34e2780f20d7a712c92b0b1d388e5e686609c43031c00c4c5598aa164221cc46f0871387e23785e89317262c2464e1d86be0e3c1bf4e1b854e261a70ccd25099d385e10981c89c2b0874709c141057d384600a801101a1383e060825287730ee40404e0d8afa17442e2492f8a5a24ba705c0c101be0492483c2f106bd0d9625489071bd105a60b48364988b0abc2c68c4506c938266938c550b1910fe354843e9bdb37b43804c499892172a703c2731c0b04fc05b81009c0705c42664e018b1e379636e86570d263792348cbcb0d22264269cc5031a7137fe62082569bfb150c4434dfb8a8621c2495cd1d0db90fb61e783ed125537e65ea8d2087db1a441f649a3812e268a026c4fd009937de0088182929f0f344a749878afa261a6fac46d091d37ce0af84cc9be313bc283830e8e071b2c38185ca9bdf05f42664ded8dbe16326f5c17104ad37a636e858c8e1f030c3874de7855e25fa6f0c213047904560a6811492bf3784242848b12bd25ae296896a9bcb0fbc6f1c55904a525ae253896a9bc325742448a029bbf103449948a5810e229246bc09b11ad22a604388a88c8f02243234dab811a0542470c39f11c134ee2968daa998f009c69d49d7826e331a279c4f313ad204604588109233009448c495188a22542460c08b11811b8604a86e09bbb16a423b4d8b8706362a3b6c1430ed9376e0a18d5e9a9700946a544c38a5a130a671c0b719c5264622c899083eb02740fa4dd9813e340a4e6c0851399361626d8d8491fb050c47e4dcd9b9a37540344dd792de0d726eac00f0022374e0e1807f06b5374607b844c9b9f03dc22585791845373603b80790386005c1ad4dcb8742087c0404dc982f2075a6e3c3f91b8b030412b4dc381ee36626e0c24704e136fe20c897a9b7b13d40ba8535132936ee009800d030536e62bc8274992f325c01f4db7813a01aa23dc39b08f532ee0ad8cba9b5b00e40694da588a636925bfcba7176a147c5bf4dab85fa130a6d3c52f0a5a21626d2c46108be1e326d0c75d0e8a0bf43a64d9f9846076c3684cb9805e0cfc65c4d9d867a337a487c099121d366e0188c089b330f4c2254d95828603526c7c4b300312f5e5eb85c89b170b9c1b183509b13137466a4c3b82ca30ea6c3c02d063a12e4181476d8732111423e454b82e605dc3b645498a9201fc2a54d858ad215842b7857502ce08540ca4d79813e0d026b8c049008e01e46b5c011061d12f629984bc9ac3114c1e783ec915300944544d5f888a04026aecd4d078d35660bf84cc9aaf16042be84209a9b125c2e2494d87fe1a7c4a64d4b8226021c02846278c22189a454c113115122660128087113134fe2638d3d8aea0fe269dc1d300a534e625584c691871b8c2c845e785ae230a1d5c5e7075534de32f82569a6b31541294d338bb21892698cc150989078e0f186ce93a7274c2c64d2f85aa23421fac3f50c4534ae07b8247053130de61b8d269a53129c29684be948f12ac2644a3d948e28f2692c5130a22348e25584cc9a3b195c12b48998226226268dc53d00c60dfa68bc2af0b9934362b5857904f1341e32b825098a7314c2c8489980a2226406246b18d261ac422c848e99ef0a9467b4d05804600fc18186770bd931be2c2827b18dd340629d85c4948b065c0cc8a4499f730541284cf98aea1982383c2c50ce61c1a523c197148d266e155899a99ef03dc0904cf385420b7a677c19d03322c9a1a0c34100910ac609782b099db091c673c2a30531338e09f80dc99c319840684cdf805e32e266dc011002e2f341fb4cd986a20c0433c868099ab0e7c1884cd389c631b2668c0770aa5333615285c4998f10d4076464783fe191a662c2f10af533062228c2c9977081c0c64cb981320112659c123024e02c40834caf87360bc41ad4cad8776127a354c6cb0d51329606e8278933f0a844cf47118e22030c3a54ca38b5a0a842e24c1f8baa307a37cc6f90685327e0188046993710743304c99894e12f264ac5bb05bd324e62f82250a951a5622c8694991b170c0918121006a01a2634c4ab18d1322e2dd837f092e198263ec45108d610e263ccb4d16ba147c5b34c758b0631be2e985a298d314142634a9f83a62a7a4ddc9bb091d317634b83ec98b7117c4994aaf956e2abc0868a7e98a71b7432b8d26986f197c373858e985f10643304c25897e305635f865a8cb3196468f4c118dba303e32b8d1e9817129c25f4c0781a20492601c45b0bbd2fe61e88be297cb090c60b4aad803a00fc6b989cc9297252c2ef497392e60fb2506c21b02ca0652504cdb31403325c06c49ff842a31b24fdc5310a8631a24fac16b02da15ea4f8c57b02da308a4f7c3890cf927b601a89e78136077403449e582820a4c07f49e1873e0c524efc2130475277610981db02be0702143c287120d275e27d883e93a7275c36d49c997d21632261c4a70985271e1b483631505270e21a83508c8f073c32349bf80720342323c04f0c8e06e24ddc6b50de51dd60158774936f0874040460f86460fa4307803e936b02a40568a728c1f183c06249b3817a041a4d8c4b1135f161c2bd406d899a14e429d806c935b01fc03c8195001e)))) (q (q (q (ReplayFast.packedGroup 6 0x1bcc34b83cf07de03043558ecd111106e62178845091a1bcc355886b10960d2c5e541599be63b2442f400b82b2002c32281b890bf10bc4228e7710be3b2c2178845082239dc4994ecb885e218a42fc42f1272217a764cdf31d923b2c21788451d9d3b4625584ca9d9f11f420883cf0de61a5c35583ef01823b3675280df1ad93b2e21788451d8624e24fdce7d182d26ae4fd8543095226aa764cec91c9e10bc763834b054a2542764c42f1091393e2178868908b393c4224ec78a5e14c43e34ec581be39f2422c84508b611444214845908a115442f49af9d721b44264482f8afe12ac4d74825904a116c4174d6d879e35b2761c52f0a621f2a760c5310fb13afe26384cf095e05fa75ec5390022017c70e4ebb88a621da75cc577095e30d275bc45908a621e275ac0d11d490b1611782c49d6309747584df3854a37cc07b8e431d0a14e423f839306a60dda4b9c3cd12e53ace00980d0930b004c1ee89849d6330ec757ce99052d3aae22888649be714e47558df29d5b03741374df39d02175c29c8e1d00be267c6f981bf1d413aae00b8011095a3562754c4290cc13a9e33085bb12c93a9615281209d473a6414c4ea1854a3a6400c8e9f81e630d274ec40f0e693a6e6b787e09d33093412780189d2f12bc0b74b0396060b0c5954e9598ce1a8c6b74e1d9c3a0df2749c37d1d2302741e34e8f8426070a745c0c5190205425f1cc670d462f8a217c2a5085e0f4c6e180f71c7f113c1cc8e8508fd10be23b842e930b15fc2d6824d095e15ea23ec52f0a621f3a21cc4a90a8626ac2e5442f885e261423e8e3f08721c1629887de887314ac2bf82a50b5a171474580c90b5e11ac21c84c7099a16640bf8661049a05840af83cb01be0a5c21d82ad0d561c146904e3f8a621fba246c52f0a621f4223ec48d130a10bc23e88511102116c57fcc6717aa2bfa23ec47d0a720df402f8e810a720a9444084391d16133408b871c891b2614217847d08d6114415285b118ce1bcc32f8bd50d461ad424689511ca60d2c42e885b0956140c2658d6f02e2037c71f4e738a06169a57fce611a41123615285390d660df41d1848d080619841fd85750af2045c7204985885e11f4152857f0b5a1624739852b0b8a175c4c28aff1cef14bc4284aff8a562bfc1be49858b5e14ac4c24e73885e39cc73b88511d1b116c6ef4e7788d6114415285b118ce17a432f86a3055a114473b85590af236f45f04e7388fa162429c8e8106fa175c57fc05f0a722bfa4c2c2a508d6261436e86db0cae1a945ea85cd055a15645f080df053215e42bb8e728ab30f2c2ac8e0e9c7f1b4412082509b7b037c14c442f885e21da383c7070b9532961598247194910e62ba84af095a38841fc443182e60942217c42f08fa10c474488550696115463386a3087110c629c837d1d023a242184d39898e38fc2674aff9c76267c08b8df307f206fc5e64431911234e42a48dfd110e11bc6de8e530dfe1adc2188aff022e3a2e1fd83f90b322592217c42f1d1314c43f24e8787961982217c47d1d163a2429c837d130a1b7436d86cd0d6e2f5429c842f09563a1c266442f9bfa221c2e4842f1b993a2e2c485d71d023a26744845510a93a262d889331a8239dc32f840309e215d41fd84cb018237aa743cd81133d26162c7858d080613c44c24c7d89de0e7c187447d854a31f41cc876d08fa3a1603d814918853a0e29c8c689d0315fc29c8ccc9cc30ab47354c7d9b8630aa4a8c45118ce1a8c36a86cb08d6254463e80df0aaa14a42f481b11cc12f5e236840d17ad383e70783f89cff058c0bf443987a210e2735c585048e37fe1528e6a8c9737fc3254e7d81820482358c4050d6139ee25584f10995373e6e78c071c8714e47214e6b85320a5c07780f31cd539e629c84cc9ba7267c1598dd29cef198420189329ce70fe433080c1080639cc73ac52b126539ce26684c702e213c4737429f84d60a7a683c58d17d61b742ab8d069ce303042018e6f9256164208ac45d022939b62358e529cd730ec6524e698b0e12cc2bd47a98f5221e422b87ae8f53114422e87a89ccf30ec14b4e6580be0dfa61acc23186a0a62731cb5f033a293272fc5591cbd3986156829a9cbf310412ace5f04a9391672284c29cbf03041fc4c25984a095a72ec24705760a5a72dc3d31cb300e41fc46a788d61a9c380895112b7173406f895a9caf15f42d682470b0a15ea6f9cdf30385272629689c9193136f66e68c891ca5317635f8dbc87db114c1f646c19932317436043ed85fa0fb2715ce2b0b1537ce2578df2999b16b46664e558e0a394e2a185c89ca305d45f54e4f88a6117c22c884c9c9b065c53c4e4b857a26da724c46d0b9113de27b840f0d8a163a6fcc2990b1e0ab46fc86da9c8f12a426ac54309a9391660a82569c870a9407b844b0aea15e4720c6d1099938fe2bb86d09c7b091c6eac58704e90fae2c786dd0d76195c26183eb04ad374e61d8dc08faf1f1c3eb852f1ba5373e1528dce998b0bbc6624d379a6e16c26e9c6d50d9637323e6c52d0f99373625485430a45301e6e98dd51b9a0a9407b8c069c770a8412382b305311f36298852f0f99374e00980151ba5203e4078e3b0f16116c3cc4e3b88ba118c422480f88be1164230878e8f07203c23187829c7310447004de3871e0d6a4c8cde307e11ac623686b11321) (ReplayFast.packedGroup 6 0x119c239835b089e0f2c2b585cf0a82150c447885d09de117c27886c082b311540ac469d8d3a219243dc2a501de3a12432c52d054a21cc69c88539102212e229815890770a9407b883a8d3b212c23783d10d3a2bfa425c0e71096174443183cd1cd60aec15e82ad0776127c233869d0b991aa62c186a890970a9407b829905760af434a47dd89020ecc25046a98ba2107c351c5070b411a5615280e701ee30fc040835308e63742327c64f08a61154425464f90ca117c429449192e6214a21dc2a501ce16b429f8e0c87770eec1d9808082b311bc21d40e781ce3a5412386a901ce0564152864f0b5e114434a8491081a163c36e86db0d9a2f5421c8d2110f60ab42c38dfe8d2b039c0ac82a5081a218407b8df88c9f1aa40738159054a193c24886950a621f74236840d0d451a566ef86a88c9f1aa40738159054a103434a89330a621f543ee83cd08da193a34ac15901ce0a9407b8299055a24c429886950fa924c615280f71d691aa60ac8e7d01cf091c073443d8a461aa421e470188aa2f8a073c52d009a039a355c46f07a22532258c4b11b1d039e0738e668d3b1c0434e83fe88770f443798e1f0d560ab46de843a91c71a6c5ea83d108de10042e680d711c5151623785449037095c06083fa8d470f44327c58f0a8b1b7436d86a517aa256c21d42f5894e14b417a43eb87d612fa292c6dd0db61b345ea892f0b9a0d14233844c81cf039c261c52d009b129c026446b936239a475043cf9882371a073c4c308a210b407383cf0a5a177c63386a308d6149406f8e9b17c205e41e58e5e8a4b0a9414c82ad1c3d130e07383cf110212461e9895485ff103449842f589fa3942073c3cf02b222341e78889079e1fbc40d8e9f0a5a042413f899f036227ec0bc84590daa1afc26182ff05ea0bec633868f0d4616c432f864f094e25ac2928dc903aa151404480510bea17fc03886750cda0d441d4846b1ada1244073825697db03dc71d481b879e14b41528eb310362fb43f0481b848e0a941e78e9f0a5a3acc22c8c670d6e1bfc35185b10c9e3ae406f8d6d103639040d88e3f052d3ae674f852d1d7127ee22c817913f53ae622c82a51d6b1adc37f8e3f05313ace69c857912a93a7e1e788729d2b05644414e7d879e22326a7cd4f074d391604b83a8918719d42fa43eb8d7e230a1f3c3eb07ca0f9c7224e67879e22225f4c58b17d2302a730c2471cce37021e7c3cf0eb5395615280131d3d390e43b845310d1322606f81208b9f192c64485ce9c8305e411781d497db11ac22884a707a217a474a8bed055a037c12082989c7f0ab469043cf82b20f3c6f9c5310a5a1fa257fce610b990f3e1e78aff08a21d52381c7030c97129c29241d782f2192c0eb49f18b5a27c461a43cf879e2552603c0f7180e11324aac0f7054a38fc4aa4d3981ee34e26acc4590fb10f3e1e983ce86e70dcc0914d3b88b2390a430c45908a2218267dccfb181534e61528df3186932361cd8cc506bd0ee61d883b892e70bf44b94bd991ba0c5a4fdc6bd1a751b0617e86c0935f04840918985806a034239ac4070e69255e5ec858e878301f41e0495187320d72422c38f06b920ce0078eb2885f1adc4ab43cf81ee0a94646424d881620ca0acc9fb135e0f3c0ac824d08fa10bc4228c670d1e1bcc35586b70dfe0a94123898501be254421c887e92a325442358d6d0696394c423424d9d7a14e41268ebe935f05642c184ab085e0a942bf85ad048e395c4c280f311ba0f724d5cc3b0fdb097414b47d789561c1629c84c6849b27ec217824d108a056428183cf054a091c69c847d0de61aac4d58e7d0fae1f1c1a587d2849b093415280f71d7214e41238e40849b056429c8503079e10bc1528ebd0fda037c3828577049a35623f6cebd135d1c1675a85af1d821c142988d6d08d61fb43558e549d6b3ad422c86f30d5626ae4d584591ada1f7a4d5c45918ce1a3c37986ab135635b443f4eb59c861f6473ecc670d1e26ac4384e4388a2218a4fdc2a501ee3ae42178159048e27ec72b4d3981be34e26f9c00f00263ad269cc2a51d72056421782a5048e30d472b8013002e0f72646c57913f70f6c41dcc35001e3ad2246c56b089d0f3e41d8df3085e27ec1e7848d054a323469c43cf885e0f3c4344985848e161461a801713090f3e43b8855079e19124fdcec302b210bc28189fb0d6e319c37f868f1c8612342338e4f9ca6221a721c87710aa221c1a58dcc93f710bc4fd483b82b237cc15285391d123a047278e7d1c86119c41d4e7d9d7a37cc4d7c2a50a723ae438e84cc90773ae412385851cae308c14c89af079606c461d82ad0a12140c2cd82751bfa035c2e786ff0e021b3434e8525095220ec2038400966315245984df39be6393c07b8e890de61aac06f8877079e11bc21d4df381ee3aec7274c8d854a3a146468dcf80f211fa42bc6b70dfe17220acc8571b9e05642178873054a03dc1238299055a1a5609080c10d29373e42b888897df0e641ad4b8b85ee2e2a4fdc86910bf117c42a4857854a056407b8df3085e1234233885f13f60ab442b847d037217a24fdc2a501ee3a146258c4290bf393c42a845f1d8603dc15285e9055a0a6412089fa90af104422c8e7d1c01123607b8dcf089906e622d884882b337cc0ac8881037212341e7840510ae19162378bee891b06e42178845091a)) (q (ReplayFast.packedGroup 6 0x192e296864a9b1f175424f4cc78a7a37ba64cc52d193102260448cc69233021c48c4b738a762dca5dac5ad1769194e09786529adb0c7c011803e9acf00cc6264d39846a08cc0404d3188aa177a677c0310089332e20c849c996f030c6934b8b88be2e2a247c14d08ba123a658c1fb03f208cc0e44cad813201a2650c4ad098d327665b85ec99170aa40934c4988ce1272413c149057d2096412845908be209a5bcc3d307ae041a5b9c4af02f61322592c127024602c44df4b21803203cc7514aa5855e312468f41d5836a0752292c2430a492a860b98b72953f0f541fc4801953e200422a87f8953f114422d87f6952f16f4093461d96ee2a7c59041d383a62de455281d11655074e30e81cd03a62a8230eca97039e2c92292c2af05150fd6312800307ea187207ac0f50a49316e10981c4988317146b38122987f03047374c29842607021e0c0750781302e03d8ca0902300a44084c078aee131a5f4c141020d249e009892697c72ff45f0c4ad09990fd60c383f4976b005c00985ab020e327403e8db100052e5e1778358972732c413a4b918aea13325c4c3d31d5121e6237846d10f12e1e5278b85033a2d825bac22103290c461ce831094df2e4c5ba819d14dd0b1e15782c696e70b143388d1e96670d541bb4b0d972e2ebc2e38bb294830f6c07a8a4115ff2fbc2274a41889603d400c49fb81e2112a4ecc58710a615ea38cc719145a33bc58c4981881a3a724b9c1731a3d25ae13a895b817615ea4aac07700ea0afa429c24912a91c66429871892ab092c00c493194da2e440ce8b7291c7088c0ca488196c629440ce8b8690f72d8459b8199149d21960a282be90a7068c0cb8a368fc3294c5c4819d16c91f765e68019018e0fda3e6c06306f51d3e2bc82708e8f2e5c5c282c316190a2615782888e7711b42378750849b1014126471996a233bc52047038b0a1aaa380c0b3016a15ea355c24b04e1142e2858b510342290234acc110b19172622a8e1e8a53015c091452587b6112a285c19f035228da235c40918b50fae6f685c8876710243a342f582b2100c17a80e7079e37cc1d984fb09fa13ca1d9c76102b2100c38142f582b20ecc17a846a876737cc0ac850b0806091c152887310a6091c07382a501ee0fac61f8c2305320ecc72543eb854a03dc6118c3507d606fc34a450b82b2039c2e88e6b057a0aec20187cc82db05b43a744fb881e1c62235c4090e3510ce204874c87d7039c1528e8509350f3e4bd843283af101c38c416d880e1cea0acc0e7054a16b40b6858102b217542e281d70a7d0dce698825083af16b4073816d0b020a940ac85d50b8a075c4cf8e3b056603bc16f8213047601e42408cac83af0f4c1b94159848e075c0ac8df3094e05dc1f541d782b205b40eb8df3079e10ec1fd80c1126638940bc87df08aa1f3a1e7c15902da075c07387dd079e10ce1db866107aa12842dd83771826126a0ebcdf302b205b4073841903ae11ac21d83cf17d210cc2c8446b83ae05b407384191be611ac0ac44f382f2341a235c4a70fba0f3c2c883eb08671b6c0bc8bd507f215ac6ff82ad0b9a11bc3ef43cf89f61aac41c41d7894e05642c4816d01ce0fcc06484191be616040eb83eb02f2039c1f980c90832160423585490a1609f46658bb483af11ac2794185836214a20acc16d079e0fec15287011be6075c123816d0876056472a83cf01ce0304064843301de03742928b37030a05743e882748a4b091c21d82a504ae1954330856b07aa3ac447188808867091c152829902460af44bb80690866126a21dc0e7054a0f4c07b8c35002e10ea0ebc16d079e0fec073816d1be61c0412387dd079e03040eb80ef022e149433083d51c3914962dd852483af0a9461181230362012c0eb87ee8fbb039c15280f71b860a646118c3f10f611cc4db470181ce0a942d68e0d0a7e17441e787008e07039c15285ad1c1a14fc2e887019cd60af415d86950a4b1f7424e443b9b86260422743cf8e0205b429282a501ce0f3c0b6841b1caa10ec14c4701848e1c02294c3450a511c0615280e702da106c1e78299018e10ee07780dd052e30ec13e826e879f091c0b680e7087616ec24b84950e060f3c1fc80e70fc2370c38180df08360f2c29688810e0221723f0cdc30d3b30ac1bb43cf81ce05b424a8dc30b02030406483f310ca11ac0b680e7083614b41528159079d11ae2d6846a82b31a740bc81590fc10f3e1e782570bbe196c35f8c0b185211544404703855a039c20d852d0b020a942d68c35184604840d883f30e0521961f98117191510ee152816d01ce16042d685c50a7e10ec15e82bb0d2a219461183bb07f2045c24f89d906f1219615d82ad01ce106c29685810b5a06c40e187039cd21c0c425c543111d10ee2d680e702da160415285c50a7e0f4c1f98ea501de049c630843a8fa315ac33047cd8776128234ec1750fa1193e5908b3d0a3e2cca323c0290c8d148e25385228a4b15e41fc43e7801e0344093416d848e05b46f985250d3a193c0bc83e712651a7635588628c9f1f7c22989328a4b05b415280f70532308c15681b10a4a163a2e7c58709dd12464318455109105b6123816c887717141ba849e86e70a9407b8373089d05b634e87cd08760a94439816d0c9e212c248416d854a03dc6118c3b036230d40b6801705320ab443980e7180e) (ReplayFast.packedGroup 6 0x3dac31784869ed704a44f7867d150a0e3454783311ed30ba46c44d2f858223422a3c0d7033a29e2243c1550906121c1e3833b15110b6606b8a7900fa01d403d88cf119a151c16c8a7302860674545819914fa0ff453f8a7711ce34bc54481e7065e35722a3c0d714f204a403e807b0c3e307431f8199033a29dc53e88e703b629d453d808d02b632ec2a384d117fe2a3a7a9c0d7034229e27a0cdb3150535ae4fa81c893bb0cbc76b46fd812629d2304c4e303290d3e03e807504cb0cdc6b5804481af3d04132834f00ea138c0c880d7151a182453e81a50dfa29da1a7c07500f60d3c0ca426580f6283c4ee8c6d14ee3d4c1328a7093bb27742718a8c84cb099453a4f6584223d924eeca7f04c629c44ee8a7494130cbc342426593ba2a3403e88cf119a29fc271826493bb283c4ee8a8f034e3da453b49dd941e02345048a7302862a2c1c689dd02522a0c3418db29ed301ec2758c6c9ecf076c11d4a09815a04a45078a0915052776507820b0422081453d8a8114fa27740d38a7693bb0af44ee4f659e7a2a02793c203042229f454780a3072a36ba304c09f042a06540208a71151a00cc78a8ed10c12027c10a8049066e2a1c53a8a8d1512122c275830b0eb22a3c040849b070e050c7938a728c13027c687410f858619f43178609021e098c15886fb14e209fc5398cbf0e36029c7ac4f63825a3d8a4adc0b912b53d8e538812f04d62a027b0ca8701420cc450781a91519340e6818a8c9ebf027c0404f5d83b608e27adc27f1eb3042407f4f57825e080c33e45f78402081c53e85f714f52fee46e8bfa9eab0ba45fd4f5383323d4653f826314f13d3e0118a829e9b338c5394e4d9136138c7264eb583fa07fc100820514f629e475a8a8e9e970b3c53f4f49870e2a3a7a2c079013e29f47a283391e8f06945464f45802e0c3a7a1c09707593d065388f3f84c629fa177c39905dd3cf612e8a7e9e7711146154f3984be29fa79bca75014a04bc44e8a809e6b1a145424f33854a049a798c2c315013cbe7958a8d1e5b066c0718a769e570ce478d4aaf8556015c0934a9195222aba38dc08d029d1c2638d80c30e113ca67948ad706da2a1a794c36f06c62a12793c09509160c9c1d6868b1e4b32f431c4f23815232fa790c387162d2ab60428aac9e3f00d406943a986c60ea2778c57d04fa240258bc09106523bc251ac39f062d22be2be827d115d28ce1b88e32945b28b459d8b650332294a516ca330342066c5164a339632069c51b450b8a161f82515c0bd01fd28a65198a35162e28a45198a35162e28aa418c4b9106128d651981a5034e066c51a4a29833e28a278ec2a9019d3c6e04f8048908f118423188469e3325946174f1788320fea5f9c53d17e52c5e0d081a9034e2c5a78aca7709722a0a789c10d02a10a6e150829a9e2310741fd4f0f89fa05dc786c92b0b1934f669e8e789e1714bc23186b69e1307e41a481fa9e0f00541ec8e95889e3a542244f058b5e0132781c2a31e0606f47574f03803203f47514f0186a611cc224477b88b6118c3bd4def8a7637ba77fc1f91dfb026c0334efb895e05ec73c4ef988ba1ada777c57f1ddd3bde2be87609deb0c7c4f54ef38122023c4de4ef1807e22de45b85f28fc705dc0b987e29ddf07940c045578aae0942776c57f0afa144a4fccce91a952566201895f12b2121c24589f88a4f02446b6443f8b0e09e221ec43d0696149c2aa843e887b14bc1a5845508790a3612181b505193bae0bb86949dd316045f9417582ea34a2177c2ef08820d7a62ac0c118a93b9e2c08d9584e209d40a2896b01b93156693840318a92d5e2278d9508912c7e0de829c947b14ec2644a33963e28f45194b1f963e06740cc8b2e963f2c7c0d18b569dcb12240a94ee38b86048a770c15d124113ce29a84f29dbf160476cc5ab0b890f2623483c89d1702a40968e8a995b00bc65646af80721abc06580fd05312bb61d08cdc95233b645768a909dbb14e42674edb816202d42254ed982262a423a7c56b0e9d3b5e1c883149dab118435b4ed38ba2106c2d04a9380220112548ca9302162a42576c11115d9223e44784f909fa222a447c88d09ea223a767c4ff11193b36010803e9d9700740274ec98e02032a761c16312413afe05680e89d7b0aa40914ebb93ea070275cc12d1b913ad60b284df03293ace21681009953080c6544eb1803a00fa752c07500fa0f0a750c41b189d3a7e1a284489d3b349c3dd4e9b8692267a74ac14301fd254e096895301b13a1633d85fe91d302844744e7d8066060c0bf8e6f8a76131a735c5d109411ee604a87b89a93027c6a44e678062034272fc39705d20c5a72ac2191a162ffa6c2cd8513fe1332700c0c308c238021d4c38307510bc62ba844b089e0bc45f74e518e3e104438d4e4b857203aa720c5d1083e168271fc43515e1310e15282990aca333429e8c429c7314f411c4c9d803e02ac085808d01d2327401f4d8786c6361a132c25b04ca2f6270fc0ab025603a245ec32306da22f26d5c487026236aa6ffc0b71bb5183e00f860e9bf30fa4180491b9236352a64bc53b18d1177604685dd003e325a6f6c4591c71377e1b0835a9ba30a9414c428b84860a2a6e4c08d029e33fc01f46bd8d7a12f26e3c2430ab5156632b82430ab2156a6e1c53b1b7b34f42664db180c623fa291c52d0a45))) (q (q (ReplayFast.packedGroup 6 0x187c333827f0561121e18c84871516138c44d461f808a00142f585f10cce18d437d871b1eb229ca2fbca870aa729fc28ac26304ba29c44ed8a80886f2a3426e8437072a334221bc43714fa0e54002851514f206744da8a0e8a2b088c0404437951a0e5446788cd0146086419883c314fe028c46885e70a7a08ea09dc0451a5d03b609889ee8173028c5f440a7990a32ea037c0bd017e13b2022c0b914e217dc00a806f07020e741cb839115162a14543813b1b0e17bc336804506260c641d48a82808b01bc1ce8a8b017229c41c0813b07222a1c6c385f707fa2a242f7866d00f200341858045141e29fc0538a8d0b3e109c06cc3d707f1029e195846d075901be00a830f014e30742f88515141e01bc53c80d914fa1bf40768a870dfa3da2076c3311e822a3206cc013000a03b410a843680df145450780a7183a17c40ce80d914fa01bc0764515814e1884336831906660cdc53a8a8715062a242458e35195e29f40768cf51e9103660d08a8d06623da454340a7817229c4053812d14e9029e05c8a71014e0362076c0b914e217dc05380150a2a086410a821704262a3c53c8a8114f604e40768cd71b0e2a1c1878331151a134c65d863f0c3e23ca28ac0b914e217dc05380050102020c53a812d197d10de6a18a8f09d60652076cd0919e232ea05cc0ed017602e446788cd086e29f410a8a790a2a3cbc50781a118322a3228ac0ed00fe005418b44379ea203b403b800d033a067c6818a0e81db03b479c8a8081db02dc53980b9014e004c15680ed086e18a42a983a107361454545455381da02ec05c88cf119a13942a949d7800a067c0d08a7d1ebe283a2a9c55301d9145654289d7050a304a21bc0ed1e9a02dc5398135017602e42fb88cf119a10dc28a8383150a139472f4515802a02e405d80ed016e29cc09a85f71e7e29e47a68437000a0e040408cd515162a1c28a80a114fa3d860ce8a0e99ab233c4668385150e028c2728cd51ec229f27a6c0050106361c0408395150d03b600280ed0106361c0408da987222a1a609cda914f503b654780b714e604d415680b90bee029c00a80131b5229ec142851f150a3d3421b862901da10b46098f658b8e2a2a7a6c015000a0e041c3835b150e0ee43e14da98392339c0e144ed89ce13b42bd45f78bee36a47b28a8e9b530e7c2fb81fd1b5117de0fe8a79041e2a3c2a78a79040e29ec0fe80130392083c547839b150a0e8454585f7150e081c53d820d1502029c13f829314e610d44eb862b00e6362c54145f7841e2a3c00283950bed3d1e24283851b0e233c466867d0d0e1ba471a836105d20e5c61683171e8e136400683db13b13d1e00283fd01ba29c2798c51f1509059600b83171cbe28d41898a85151e3cc453c81651e6f147c53d4f31873a2a2c18c8d87041e29d4600c13118013cb619887c29a870e1c1c58a871a862a124edc1391b0e3cb467e8f2113b62a3a796cd871ed13c861c3821119ad39362f5867d1adb2a0409c8a71026a3d32697c00501b932be18c8caf0dc22a2a657ca83091632bc19c8d6d141e2a3c0118f20995f0ba418c848b0806361c1d188cf119a0d0c7a183af070e0d845478caf185a34bc2208a77146a13a40b18e7c9adb122c6c383a3044e0ce450780a5150635b42f886351e6e227479881549c6b361c1d18a851e520e0c1d34d2f9e8e0ce40d18a0e99eb0e7c00282191ebd2fa610c8cf4936b065c0cf8a770cd62a324a9ca75112f023401f47f3826229d223dc0a100910d3e40c8011069e2a343f980111bb229f475a8a7501260ba45428a8305d600544668a871e520e0c23d8a8909160c6c1d386890d0e002433e8f571b1604ac540842d14e6226c71a8be888f739346188a76869f20641748a83069e0de47948a87063a20aa1a7c81901422a4a16cc00503fa08147af8a7c81af066c0cf8a770cfe29f2002c0d7141e001418c88da81af001416c8a87063e2a0a002c2d9150e361c00283851516051c0a18a7114e6035c5078639183a17c47b440d785b22a1c0028383150a035c544818b866e1a1206bc2d9150e00141c28a8b02922a040a38a7114ea050c4da8d870916225c4a94005800a2a040a2814914e22a2c06b83fd1511035e23d834f141d001616c8a871b0e062c53a80d714f204a410684370c6a00145388147151612240aa889780ea01ec16082c3047a29f2002c0d714f20b645438d870252083466b8d09031a001465f447b81ae29e46978a7505b22a1c6c380d714f23db454784dd15063cb41068207150229ec0a4847b151635b47948489112d3cb654182d9150e361c7964f6d85b22a1c6c380d714f204a41078f6b99ae33f47b4cd6d1505361e04a8a748317134416c8a870316283c53a8f6906720cdc5468a831512122c72f82d9150e035c53c812900f62a1479482e7074e1a2c34386790cfa361c103820114ee29ec53e815f03b6070a7b4c07d0629062e7b480d7031629e27b4ca8305b22a1c796c1290d0635b2697c1a115190b6606b8a7905b2283c6978a8d1ed23cb453e4f6981ae29e4697819f15193d4e19f807d00ea01ec11d88d1078e14647524d2f85b2283c19f88db80ea012216cc0d714f20b645408a7f11b6151e0ce8a7c890f0e341c48a8f1ed22a1216ccf53151a035c53c812900fa01d403d820d05b229c40a38a8b14ea02342a38a7d1a5e) (ReplayFast.packedGroup 6 0x25ae125896a951f0a9c6584a8d8a5a33ea360c52d0d812a2e2c18df0948300345204757881a1d5a1fac5ad07e905b639a816c95130924734483788da20da543c03918992a160438f129507073c7654a81854a0aac6144a7f827e2f7253ec141136d087e10f893494f715ac6dc4a798836174424c4a778ad215dc2b7866694eb032406384b094e714e41db837694e30cfc68d4a0f81ce14f466649ff832a27fc25784c893f7015c05249df8a0e31d24edc41d12f5275e0c8816e938f1a1417049c3895639e24dacb2503f526ce29e893a935b15fc6804395872a0f1a0e4c4b303911cd620784090e65093612687350e91254e15280f71869246e13982750442059a25ec4a5097923ce0bb84be8dab00a41808e8500a112fe36a85b10d7e197c25f45358a6a05e435d8657097f155c25f458f9822163a471c15b09dd047e093811f054a2de2469cac3160a2a645738b4316920da448d48cf86760efa466c41901a1232e096815086e7090c1b9410581fe04140a184489163012c0e7861c915b2374187486b8baa328a16cc1db05b120a61918dab19fe225a3f9c7b919021dd2307c0ab0c1d1f361c489c28f6f048c01a81208e3700e401b81248dfb02c408046fb806a019a333c8dd0625194e0bb84fd184918fe23a89fa898305dc26082568c7300cc02346219c76267c15980b7141a09e225ec2fd0979187e25585050995181615581208983305426045f7987610fa2e3c0150022032a16dc5bb0b860b6a2a9c3b706fd151e12389b28a8b15ac2bc82728a37175415482dc8a330aa415080fe8a2b1614269cce304e5121e29e83c2886f2bb462f43ab873a086a1a7c52104a10ac629d84cc84470f442a2421b829211fa109ceb71d5621aa103c09d00c9077602f837c831b0a942d68c5882cb14f43e6415b8aee15a4138413b85520b7a06bc03111a5029e04a88ca808b026c0ee89de800b011406b8a0f000a29e4100820d040e066453e8a8114f629dc53f82cf1eb9001602280d7141e001479e8a811e4e17da022c045014e01e403b813b14f2056c1c38383151e2a1417489d70f6e2a320adc0a701ae283c54380a30a8d04ee05380d7141e04ec53b815b150e028c0d18a7c82b70e141c38a8b151e13ac243413b82ba029c03b80d7141e065409d8a7d0352334c546413b814e01dc0028d4309d62a3a022c13b14f23cf4022413b827629c4053808301ae283c0ce8a7d01462a1c53a812d0cfa17ac053808301ae3da450740459502056c53c813b14e204e405380830cfa335c3178cbd02ca04ec5388139014e020c06b8a0f008a001454380a314ea29f431c82c30ca629cc7ad871a82cb035c2a98a0e82b704ec5388a810272029c04180d7141e067453e80a31ed62a1a09ecc6b062d043e18c8684814f029c0878a7901ae3d82087c0d7141e04f410d8a7b0442043a09ec13d150e001428d413d827a035c5078a8d0352029a09ec4e302c9029e06b8a0f14fa06345468213150e029c53c821509c61452053c213150e29f40028223014e0e1c54782190101029e158815b14f6081c1098a871b0e29f409e80a6856329fc53e88ad1ad9088e0ad8a7b072e0e7c1588a8482b7035c507819902b5084e53e8005031a2a341c8834914f60cc421b8a8f0a3e3cd2107c3c30a320f1a087ca75021e2a0209ec2131bc2084c09e8a8f09a2083c4bc8f371509083e1118a79031a2a34109813d151e083c1988a87069e00141a48a7b09a2397c798434f873a0eac545421389a2035c507834f116208ec54781fd042e084c53d8a830046134c4bc8f3089a7063454680d7141e0c641988a871b0e0e1c726895287572a0c19a8a890632035c50787f31e8d0d3e119800501020e741a7839f151d0d3e5458f4b0b8e2a02111c4d1000a0854040821501ae283c28a8da8831b035c5078005031a068453c8a7f1b5e09745408a8f073a3d920b3c16703290636002860481af0d3c54680d7151e33d453e861f07560d3c54680d7151e33d453e822300ee31b40c643ab869e2a3406b8a8f19ea29f4275818c85b300cc6bf422381ae2a3c67a8a7d073e0d3c54680050102088c0c6c19f14f1035e1a78a8d008a035c26884d314f2283453d818d14ee00cc0ae801905d23cc20c6c34f151a035c2698a7909a2063403b8f45032906361a78a8d01ae13442698a79141a29ec0028f31072e36bc0d28a7c82b729f453b82131ecd035e1a78a8d02b60e441cb8a87150a063453e80d7061619fc5418379138e3b4478a831d1051035e0ad834f151a0e445438a75073a2a2c244888709360cdc06b89ad14f106360ad822700f201fc1a78a8d033e069453c8a770c420c2c232415b869e2a34022815b14fa067c0d28a7914ee00cc0ae801905da39f20adc34f151a0b6453a8005013e0d247af8daf14f6085c53c815b1502035c0978333150e06346c38d091e410d3e1a78a8f067236240088046869f0ce41a78629150e361c1c3813b14e23cac53e8eb514ea04b419c848907563cd431489c7150d18f619c84e3135a0c521a7c34f151518a619f847a8c4329f40ca815d0c3f069453b451593fe29dc0b281a7151905960b28608890f0e7418b801705d22a1450688e314f60ac628f8a8e821f29fc0878a7d042a001428a863d150d043e1048f63011a00140d48a7f151a043c1588f4f090e00fa158c2c30bd6)) (q (ReplayFast.packedGroup 6 0x1e4a3e9c45f08aa1f4a63dc2ab13592fc65068e7492a731ec12b485f89f221c241cc0bb04e5209601b8039024d1be6297885a8c8b05cc3ec458f848e254a280c5d517e113f6123843888d714c439141b988d606e4434446b88b2217a168c4fd09e2163c23582d1104a3c6478b8419185e16ec1ea86f909420ef466142d189fa11ac2c78f790a7616d427882d11e2e30bc768857913e63dd2168c4fd08d63de429d85390956161c73d8c6b124e0b441e583d30a0220e4322882a9d3f119c74f483f88be2142235c83f09fa3de429585390e9a11ac3a24f799ef213f27bbc9bf09953dd625585870afe13bc1858f7699f333e42654f499e9206527b9c7051a7e3d862b485770ade15d42bf891b015e037403d81451ee5163e2c7883e9e9301fc18b4f39802a0044635853b1ee939d60ca821503e538c62e185bb05b920fe27c875e904b140427c883e8b1f13f4278858709563ce441284cb1cea0d0c20184fd104a3d2463485b509e212ac26585870afe0c2c184858f09de3ddc2bc824b05a1163e41284fd1e9213c418484ab099605c4634853b0b8616d42958e830b0e064461d8f5b001a396c1688e311266163c4004e318af238c47b04f778b0e25a466e895b087d3d2627e8f39104a12ac2c3858909e2132c21283431ceb00cc020879511f213ba412c4fd095613c47378589085213f4255858709e2209473d8c6b18fa27cc1fd482589fa12ac27884c70e0a20944c08e7485a315fc27884c70b6a3d22165c2cb05a1209628088249e7313f425584f11cde13c427e839109563ddc7418f790a56170c1e28077013a3ce419784cb0b1227cc1fd81271b12203e40789329ef312ac27884c69eef13c43eb83be88eb11d424f484f88ae118c4274f7589e224fc2634f73895e06540ad47fd881a1ff23ccc4090f313dc60a086f69edf18e42674f6d88be1e423acc75908221d2a7b5ca0d18da07ca7b4c54502cd3d9e6cc83991ecb0f4c5ab479788aa1e5a2fbc2470566039c2fb4dcf80ea373a2fbce3b133e38142fb4f638b0e09c4139819301b602027b0c6d101ce39327afc5810b560f4c2bd4f5d86123d6e2c08bcd13b13d6615d82bd0101231e13882750576231a7a8c0611c393d3e23f8143089d3d361ea86609e9707cc6d481f69e932a1c1fc4f47868a24f27a2c39111593d065ee84a089fb13f43ae4e07848e0acc7038e3a9e0310343ad4de388121d2a471c587042e086447146719a3e19c46b14473818237cc4cd8da686af11cc2248f011b1e0d5c6f14f3f99c609e279ec2af12ad3ce62c384ef0616153a79bc2b9010120de23788369e6b0aac798c06302453cbe2ea813a9e57117c6a04cf199e22fba4fac1f702c636a20e3c9f5038d3c9e2c08bf09e4311746a04aa98d721a3c32544df836a24ba26bc4df09ae3b9a47ac8f505b92a9e7908aa906d20d8c5534aa997320dbc5544f2195562e8c1b68b9a9e2b041c75e43c988a20f22767c2ab1d9d0d361a681f29e27338c0904f078af222b2775c141024101ae04d806a9dd30bf439842f593660bd2752cea5093d386e29e8e1a9d9f14f403181f897730a9c1714afb97862ee421a8afa9d97093c0654ebb8196033c05a866082070a4c0814eb78b0e0c5a2e7c1910b9d256e4ad80dc92970f344a54eb58baa0aa41714b0196022ce42448b349d63065c4514ac592f6120255ec57f0a76307a50ccac51432066455e4eab883e313a695c2a51a553a9e056842d01d13a1629d8ee89cfb0aac031853d03f539a6155853b1c191af629984a50d7928ee0d18a3a9c9b0f4c5e943ff921602dc09f8ca4852b15ec14a8eba843b08741ff4d3f8a7234fa722c509083a3a9c2d04c398ad6107461c4b97824e170c1bf4a9588de1e8248ec91d161521062de8120907b210427e8501107921067678840839b073454a444188820e645cb4e3585460a5a1f6c34b07d91fbe11787ee9c3f2f341fc4df188da1eb2182c3e900560c12600c095180124e62d5857b07b60f6400c47958c7a00cc020807718da05742738e7c8f171e2c3ca8da51271379e2978792875b0e1c1d64de18066060a6ebc8d100fe33fa21bc437000536e66d684cc9b5300dc0c14d8997a2222420288729b0f11840618d369947328c3c9845d10a90e6e1cd835a9aff05041488a2a9adb01d403e83c6982330442c54d4381861c4a4d1c387134534be41781949a0708e45c14d0183fe335a67fc0a3078d33ee2b6857709dd33d6031853d1c3933c62e38dd699ab0f5c0654cd18cc215d473c4a478a0a291a666c52f109132fe59b8b85032e2d8265ec4ab056132c60ca8a0d042a07c2657c52f0ff5034e00a801101a508862a2822114f51fe63fc845d0eed328e22d84630f5932760438052990b2f542e54a139572284c0d48ab4990315dc48d4a8d848605dc5464c7b8ffe317e061877e841b14b43ae4209841a08245a64c4d8eb61cbc0a68712985305c46f342c782160b1a4b0c0df12c10ffe2b685650ae615e46b543d187a211bc1ff4a8582562a12310c24b0c4130960958c9c9053008c4144c1d86aa3c1a0eac53103a9305627e8eea98270e1c7224a418026290217ac4b705e9056625b8158879f10641e74a778ac229da5f4c5d5093908de0518236968702147584b218216387a582c13f18f52b9e1cf85ab185633740014ac38662144a54cc2a51641) (ReplayFast.packedGroup 6 0xac40e98f150856061c0738589095615fc70c85b5038a071c12cc42907f6032471141878552161c255857f1d6a3cbc12c82b3057209740c38f5f0e1232b41fa85b502de20bc5bc87b68857074c15485891c3216ec17181d30b123c5470c89d70b7610ac15482df04ba28c46568f8693af16d41548eb51e5e096415982b9105e2f7c4d781070886109c5f441d39e2a12ac15881d2910b175473d41d383a6035678a8f9d08fa0b4444280c101aa24dc6298776910b11f4168896f101f214449b43f58baa15fc2e28d5917c60fd20e9c47d101e033c2bf8f151f3a16242ea8d230b6a3b440e28427110a128431481d2838f09244eb41c58b0e07140e3807f1e0d348e6918f149f3b161c12382b3133e38ec1ffcc3b07fe10fa7c9c47d1f253e6e06a896e8f231e446a04f9997c6000a78ac58914ee36da571c2b3199d1aae3558d9104dd2b0628887f115c5287e29d8e188e13211c78a41d383a61c245678a1f03462b027cbc1730d291f2e3e5845b08a21f2273bc45b0ff52fe63e78bf90fbd300e77f8d408fcb0ac47c28dc28fb711f43f28c030f9d1f2e3ed8d310f9535866668d611ced3e560618de59bca162a7c9cca3126d03562e380d496572cac35b440f881e1ce27c8c1430101063e506818f06993cf65f4833b1b1d38de79e88148fdb28343f64db78a22132a6acc5d51db11fe674782cf052d1dee3bd87f8990714c43dd4bc18242049c01b8bc0955335643f247af87720dfa0b7c16f0af51c963d78c9e82df05bc5e6471f8e3e1c92442cdb70941208e0ef8f2e8ec71d945c587628fdf1fbc41142f3955234a211fc037047d002e179800a8e4f1034393486f81821de2360c3cd080a1b0235ece3710dd0bf617e86bc8ef325bc3bc471f881a1c7a3d7cc8300811e7e3d784050f3d1f9e03e80fe8f4714dc3a2448f8f46123a3b9c77308ba1f9a3d9c7b308ba2212709ce1302451d1e10d87469f1f36447524827904e3a9415f4907948a1ce2103ce1d006a081c032837700f2241a58ecb1d05313cf66fd8f3d0ffd1ff620487fc9dff1fec22f87fe9c87201422c87fe9a7734ec7214ee98a6616c20e1c07b038638ba714c45f10b118fe31f808099ff10cc3b04c93927a1cea399c7331dd21cda641c3bd09410cfe19f837e978f38a41be4bc1824e01a403a8106977737ec22c8dfc96db3bfc0f94b558ba21692595c457109b11744264a6b9096324a530cd6b03e129765c78b71032e2d22491c5ab0b6a248c0014a3b8a2628ea30bcda319fd182e095812d0c16320c30b4a3b907a181a50bc19916d90cb621a8a60864f297451d832d06420c9c52b4a15942a065c50b4a5d94762974191831b14cd297652e8329177d298e2558f60878f0e441e34a3b9476298c18e831f14d5298e5318325178d2c76671826e948b29143ad4a59895620bc2da84c6948b0e943a24a3b97822eec1958a58946328ec5228a31033a2caa51dcb5514762c7274fced71d3e3cb27c6c4e111593bee46e80189d3f138446e4cd9803e00740024c75811a0552475c0a311d51fde3fb8c7506560c745244c7594a60c7c5d04c1d8a723162107c20f0475213e2818c74907f2cd4526819916bd1fde5d68a4d064a2e6a248c83f09211e96064896e8f231e9472387908ef31de469e47a588aa118c72387a48f23213c3c847a188b6115423187a08ef314e454f8e1d006e387c77d806500f202741af86b28ecf1d9c23187c68ed31de423184550ed11de63b284570f911dde3bb846308aa1de23bbc7f708ae1dda3c7c45708aa1e3a497c247183a214a325c92f0c960b9c1c58cd89b7b16bc6e68e9f1ca50b1e29282c71a4d21d672f83768aab21d46e143f18aaa0fc243ac17d1c3d219e66f8a368f2f129c3cb8d2890c311f46a0478b8b5e1e2a291c86710c2114c43a400b8a4624bc105800a92c3170c6de448f90ea115c3d54115891e258408a4e87894e3a1c2ad4f8b8a7234966928edc95ff0f4c57f8d988e63103c398470b881e1c2a70bc1f91c2e07ea7c4ccdf1f0f327c0934f858192031c49f4f8388ba24da7c0c5310f891efe29787be8fe3350c3a647c18fe206d43e04f7f8a5e1d123cbc17103091e363cb878c9efb3d3418948bd810a22f2471c21511c514a61538528875b025c1d64a83810a2a0a1e4c40d07913b3e04a8ece9eaf175425045cf8966173a081c1410205290600a8a40843b0a3c10e451584f614524d1c205134522f601488bc93ff08544ff48b1844e22c277ac0931ead029e09880a69dcb0cac77a443d88aa10f2767c1311dc91b0622f86c0830b3b3c0c28db08f3310343cc4f678a7213227b2c56b1e0d3d460088f508e7b1a1400140d59eca0d6c03e80d51ecd0be617d82f90e793db63aa84510eb51e8e228845d0f45369620184a11b11219e4308866908f322c0588ebc908716ec2de81f2907f114c41f423f83ca08fa3c5cda50f16118c22b88428f2f11443c747838f06211c7b6478b9b4a1e5c3c54f7b8b5626b27bcc4630f613dd67ba879d08ba21a27bac45908c21eb273ace751092118c3ce4eaf865e1f442774ea38196387a3cdc6af12dd03e61518015001a3abc75181bb01f202023c1c8470f351e063c1846108be1e02347c039003110e634784389e8f119c7a34f198a7a3162428c8510f2611543d3485188c6115c4284e7b8bb6127a73ac46108be))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa36034828d07ed088649b880112e61f2a034c3f700d6162406d82d308323c5c6178c650192031c13e856b0aea15e477382b1099a30ec2dd85c3087613dc2a2822112aa01a470944f79b22127221dce611c5e0aec7a042d381b60fdc3f283f701b60b442c686e30dbe1b24207843b05a611f46a083d312de03042c686db17aa1b743668dbd186e202221dc58d0dc61b2436f824708760b4a240c2471e7e0a62169c47d0e6234c4723887e81b710cc1fb806b0afe162427b870b0a760aac15885770ad212bc0c7827d0902056c5c980db05a5063e0c78bf08e1713dc03582d11c6e11f43ee893689ef0fdc03582d10b1213dc158827d14c61c2a27bc24709ee290441d47319c8e216a385c2a50c0a049c079805d127d13de23e8491126d13263fd8455100510a613e8bb087ef10a416884f708061c2c2c686dd07ee25ec6a087a109910fde201806b0b1214ac266857507ee09f47b0470b89ee100c21482d10e1625ec393c8511a811c2e295870b172230ba385c52f0e6113de21482d10b221b7427b870b00d61624295847d099a09f45318dc28e17328c35b44f785a210a427b8419185e25ec2ba82b108fa203a27bc70b08520b442c886dd0d9a1b6c5ea84f71266214442d8e531e8e373227bc70b0df212a42a184f710551c2e2c482d10b221b8c364870b1266118c38fce470f691c2e2958e18899714c43df44c996561e32240c27d0fa110ae398870b08c63502214c2d10b1a1b7437186c90852333435b8e470f0510a6204842886cb312468b42d3999e35a40f942b98b5e1e4206ac07f188d01ae035861f01a9061e0c8827881ab061c06a87e500d6035416882d3055a0adc15982b908560d942c586db17aa172c6908dfc86cb16241b2442b8baa10647a042d380d603540c382d10b120b4c6d18d7b059a132c21580e706ca01ac06a82d31b46061c6bd82cd099610ac146c2d118a6162c36e86df051910ae20c8ac51e790d9638f8f970e4d0b4e06a818705522db4166c5751f0a0fe2146c65701ce1f6c4b98e77100903560c3828d08562f440c3828d059a035421582a905a63dec15982d106c910ae29d857f0a020f8e2b782b081ab0a3416682b301a90b360c3828d0a7612045e8828d059a061c29d848108560b444eb82a905ae3dec1b2c5910dba1a4c0dc8937199a1be44ff8d61195e090c1f1836489030aa42bf85011ab23e62215c28d030e267c71d80ef141a03cc158856919490b360c3828d0a760aa40f981fb0b123cbc506855f084a3624518428d851a0acc168842b05720adc156806b05a22f746c7846713a50a36240818700d60b442c482cd1af6368c2c484c919fe0aa42c586dd1ab6314c2488eff148226bc06f87dd051a1f623eec45f0e89132674d8cad077a363a240c1871e5e1202166cd890599120616880e708570b343fe8f971ca10b3623e88d2830f01ac30f842b05660adc2bf87dd059e0b340c3853b0562133c6c285750ade15dc2b48d6b0991061e475842b05663e6c0c382d109011f76475842b05663e6c0c382d10902035629d82a701aa07ca3e8c5750ade3202215c06b11d6187c4d6840319f21f743e88e3108551f463ee806b11d626b4201897b0c3e061c16882d50fa2120429d82b1046a15d425783f70df62a3a240c4811bd11f461238e3b0fda1f423eec2d10fba37a2215c42b099926b6168806b0c3e061c2c886dd0fba328c4d68c530a76287c26749ad85a2164436e87dd05aa0b5c5c482b10ade26b25c4c2d1030e3e4a3eec06b0c3e2f8c1508b890fb92f8e475818705a215fc7cd84810a760a9c0fd81f3056215d42b785691ad601dc37d8dc2890312043bd8f970ed12e2630f8247054238ec3f68ce304f215a45b6cc9509991f464bd8e050fa209e250fc53b08560ac24d3c99f1c76283469148eb830e2f4421447dd848e267c5068b1c890311f435b418780d617543ee840311d61f7420185d500d6269c617897b0aea0ac4240806b030e269e21987dd8baa01ac21484190fba23ae15b82b91e811f760358429185e15d4158841912f617543ee84819b4635ec2408cca8fbb01ac2148187985e15d426685c3030d13265c9800d16d910a61688e7504b31e4449b41878baa0b7a06ac2b1095e333a035c40f0b12287c2c4806b099203540c38b890852026c034800f04b110a66bd80e71d7a041c009800d002a10a43ee44c9830e01ac2ea82a90afe3c6c264853b183e3dec5f187a580060b3c0a544c9830e368c4758d8f0f4a176c26447a580d6061c2c480d50baa0aa4168857f0b5629041e987a51db2269c49f8db7105e090464580c11a6a162a656ce3b01de2fb424040d58b12287c06a49ff9bca333206ac47d05a20354469c1b9126d03560c3858911d6175421384a080d701ac25582b101a91e466668f950e250fd63808db881ab03541fa44c99aea1202035c589143e01ac1688f9280d732b40358791030e16246d188eb0a22175424f84c905723e6c24044c985ba170c4ff84c88f23091c15082b3133e30ec58e406b995a175423e818705a2162c6d188eb0dc6127c3648cf100d63e6c3c8406b85a21624288818711d60b5403582471c761fe4671800f0026032c46981730e4527fe4ff815a9a4738141374cad8b12287c1fa4c5388fa24da4ebc4cd099e10ae6c2815a87eb11f416881d39cea24da0c3cf150956) (ReplayFast.packedGroup 6 0x1b7437386490cae0b140ec4179837205e40ea8d3b036a3a0c342821303963dd46358e830a7215fc2c385ab03ba214c7a2837683ab270c0da417982f23c142ef41b59eea084c0e580e71c8605e410981b5110e13e47cb41b5977605e422c885f17ad05e60bc880f1eea34ec2d5857f0552174c30081b882f3177c7ba8d3b055216ac0bc8987101d05e6407821302f2072c7ba80e71c86090c0da81d5055a205a0eac1d5044e09ec16d41d58486084c0bc834f03a9084e335828104263dd40dc8aa90ae63c1429142819eea190c0dc8aa900c614f41dc856311d6018c29e82a9046a08cc7988b2501e20a041a98f0887733dd455481b90a7a018c34b807f00fa0d4c1dc858e8d2f3dd43218aa9037214f403185ab0d2e179c47546978a7a0aa479887c701e234e2335caa90372190c43b8d3a8c872aa469d8f75055606e432180f71e61190e32181b881cb13bc1cf80e48c873dd44018e4305170aac14545df90da11644414431830208e459742c58862095c1228673058a3594097889908b222a22b3c5830b4101b62b7853b098e16ac036856703c2190a036c56f198e16dc2b9853b0bbe01b40fc45df8b56177c321cc2b11fd177e29d85df0b561a72311c60b0c35177e647866b0006188c3218d150a3e19a2140c165050211222b9c5731b620aac4cd8f3101620ba454745738fca266c1558f3100c614ec3c7888901ee234a2b3c5710ace15bc2b9882c85170abc03185df0cde195c6ad8d271c160a2a2efcd63044e3cc473e80df18510ee61dc816487e31a5c1f845378a6e177a3c2c08d0f0920b62bf84cd0b6a15ea3c4c82d01861e224c5c46d131639225c4c2e706da1f34461805096db25047104b55885a11da595c82502fd2c7615982a1048e2c72584ce11024d1fae0bb81730fd52b8e2c18e72958b39e4035416982d2349a4d4c1711f1526562c1899489771a4c32b8ed508c212ea290c22f0a411fb612387ed090126464d48be692e73d9c035452182e607542908972903f264440f41878af215ac0c34ab782ee1d72549c17d1e052a3e0be817b00311e7e2c2827c8f331e643cf494786c60ea4173894694df049c09180b11ccd0d262de85bb047235541a481f8947b140c51e47d582e61f52525ca7507f128865258a51086a2882206c40d1c5527862ea894291a313744f0420f80fa01d403d88d10676083a531c0cf156d29061c183630dd1287e011803f0a4e0234584471793fe1c5c117872293ff08bc39749d780fe342a0e1c1c3020230d24e9c315062601e454949b58b0a2d5214fc24719c60a7a034cedd00d126b669e80688f4315ac3d049a785a22f6a4cac5030b45264611787e89303222443f8c2e927f06f40e348eb855626d2472c41d189d234e29d8e16852f28345ba829690f311dc425887914dd20265b9801902fa3b723e3c2a71c9603ac3e382b71011222629d84af02f6133243fc5751bde2f3243bc5ab1c3520e641c857a909b16142e885a2908b397c76b837690773a0c72f8a7290470f4c41d435586aa208a41dc5ab0b02396c73f482b94ee131a269c24709a60a62413c11f07f1208e1ec8b3311ca112240ec2b3134e161c703480f91121164439480980b60202401c81d08b220523fecb9318e631b46a882728fbb15e433047db978e0efa3e9c5850afa3da413747cb8bc23c4a25ac95b096a037228ac2470566145471d47c98b8e2a7a3e3c1f703f6057c57147c18b76170c17147a18aea15e46ca42fd88be0bf22c7c68506f903e67ac80f889671e84259858f10991efe356837884e3333c6a282708f6b198466a83fa8f4f0c3c3e1839d1b1d1e463c18a868f1f384470e478d815e26ba3c1c0171bed1d9e6938ec505151d960a18ea48deb19d437a47438e86114422b87ac8e8721dc22e87a68d73265464286b88e6f01ac2618859044b130c0358f7905a2089225dc0c304ae12ec4c8473385a22722398c2d11a811c2e2168c2c8c9f1d0c3a582f70e6d0be617c87328c7f1d9c22f84610ec912ce3d0878c838f12cc0e3458f88a21e3a23ac5d508e913de61c8e4489af16cc2d5847709420edc4228003076a344a21dc24b1ec50a5668c82948857129c2ac43f788263e5216fc2d105bd0896035822485bf163436e86bb00d60b7c3ae436586ae18fa16fc1771a5108966d38d40844317540c682b31046267a0e2c22505bd01ae0348cbd00d5036e1558f7a80d701a430f806900d6036c25582d10b1209f423e81c5080608844c086610ae215e426685bb08750886201858904fa161c25585ad048e20bc7738191179a0fec064842a838b01a406d858900d609f423e84ab05a2164436e86df0cae0d941fb8221099a16d42dd843b0af2071221dc587095620bc77383d70326209c1398f8f01b90fde034858701b61624035827d095616b41238ee7105e0f545fe8c3b03220b4476884cd09ae170c61a80df07ee05cc32743f78b221b743528bf886cb01a416885910dba195c06d858709560f4c7af81c58482383a06dc0690c3e01ac2c4806905a211f439a85910db62f54255857f04fa314c24885ab01b6071426685bb0372109c5be83f706ca300a1fbc3f70f81036e2d587350b0e091c6ca80db0322163a1fbc45f0e550a3622f8413126d074e3e987c708a61f2206dc47d03a501a61fb80690fca036a034c0691e020a32169c173164d)) (q (ReplayFast.packedGroup 6 0x171c5788109171100260138a9b0132026c5a8805716c62c1c0298b5f014602245a6800903c21c62004c0271536026c5a8805716c62c1c098805316be12241c28009010601dc0b581c1051e2d641618ca8804f015c5b18b0700a62d7c24483850146020c10283a70d121a1c3468ce90c6a02947678051004e00740538b19146e038c5a8822b00a9029605b8ac7160e029403a8109021a040a05bc05316be015c5b18b0709120e140518083022602da052c057001215e422580a50212002403a80bd048e03fa052cb07014a2a6c0298b5f00ae2d8c1c280a30106122405bcb5b06de353c40840a580a62d7c02b8b63070a0024041809b16a22c1c052826916b20b0c1018ecf058a18ba052c05316be015c5b18b070912026451b80a301062ba4465863319fa287c5ad40578012028c0298b5f01062c1c1408b5b014a28dc50f80230bd617b42f8807119d218d40808af100ae20446e481511536120c04d8c2116a210b416180e916b202b410f4057816e2a6c583810115e2042c5638035001202cc02b80ca82032d6c0518053014a28dc50f85eb0cea015c0048b5f00ea02f40808ddb039d02de5ad80a300a6029451b8a1f0bd619d402b8b0700122d7c03a810d016e2bc45ae80bd020210b46c540a580ae2c1c004807501322a6c052810d02262bc45638a2b00623b2a052cb5b00a62d7c04c8a9b00ae00245838281102217d403880a504d235fc2ed8ae91d4e2bc2052c0090ada1aaa02bcb5b00122c1c14080a300a62d7c041810900ae029404f809916a22a6c771836f1022315c2fd85ff0c6a19b46098b6715da2d6407582c302a62034245833716c1029602b8af102122d6c0048b070502028c0298b5f010628dc50f8023118217ac2f88dc9153601c431a809b02a22d4424182c318422d64216826901d202b4574405782122d6c0048b07050215dc2b685790146014c5af808300ee26340528a37143e230467e8a9b0136015c02c8b51052a33045a68b5d07063402052c10916b62c1c051805316be020c04f809916a22a6c1b78811014a17f42ff85e50cda304c5b38aed16b20b0c0d94281825e04b45ac821f84d22ba205bc113016d07766128af0839f10b40ee40a5801215dc2b6857900ee26340e581cf014907766c58b5c814b0a545a6400996b602945b0821f146e077454d8b0700a62d7c245809b16a200240518a1f0be619b41d68a4116ce2d741748685114213741a141dd960e2d6c10f8a37014a2d8400e80a3112e17cc33685ed19d2014c5af848b001201d41b788111482352c0ee40b7816e2b1a10fc0a516c20024051805316be020c03a809915362c1c2458b5b06de087c0848113021a2b1c57880b70dfa2d7421683830dea362a10fc0991536014c5af8b5b06de02945b08b070916028c04188110bfe19b41d741038dfa2bc2052c00900f226344c7821f014a2a6c04c809b0a15029603c8b5b0146014c5af808306de02945a8809f146e040c3758b6717fe2d6c0298b5f06de00240518083131a263c27282ef16ba0e0c1d384831b9d040e3458cfd02050296029804b0146089c39c83370149087e19a8f8d11350026004805316be2d8c2448b06840b014c1098b5e811307fc600400996c60a040048b5d05d2022454d809901362d4410281ff16ce2d341cd805b043e1c62044cb6300a62d7c1c280a3011217e42ff8cfd0cda0b6c5a8809f05e502265b1828100122d741748369146e027c5a88b07040a07fc5b38b4d07360d8461580891a962c645638edb02be1a3a1b4c05316be0e140518083116e040e0518b428013014c5af838501460da4345868919fa19e40048ce902062d4404d809f15360bce5a18a368207014c5af8203040a07fc5ac8b4d05e62a6c5ad8d8b102210b421a810902062bc2179c227013228dc28580a300a62d7c2788b5b00460d8c173830303460bca1b4c0a300a62d7c04183a706d22a6c04d8f4316a10a060298b5f16c60e141408a9b01362d4416d8b0700a62d7c1a7c0a70d0d0b6e05180531e862d7a140c281160d0b163778ce315e10a060298b5f16c60e1405380a300a62d7c0418687074e084e1b78b5a8147014c5af80a316c20c6c5ad41dd958e02dc5ae40a380a62d7c0518b65063a2d6a051c31911a22d9c0298b5f070e0c64041807900ea1a145ad8b5d061e0c7c1b18015146e027c04c80dd160e2d4454d8ae9014608140968d82814702246188b1880a7014c5b380a1014628dc18c8b5b11a20c945b240b78212043457880b11abd028e05080a30e720cc4285405380a62d8405b8b630926373a05bcb070262027454d80a1146e0e340518b51040a014c5b08b5b03522d9419d87191e5a1a145ae8915039631aa029cb5b01462d4410280a1146e027454d801d160e020c19188970bd6014c5b1838d026219f2029c0830146028404e8a9b160e2d6c51b801d0646225c38c85ed19d22d4403b805315e20434541804f169a072c49a40538bda33a42f58b5b01462d4410280a1146e027454d801d160e020c0ee8ef50cfa2d640968ae9016e014c1b68b5d088a37fc582810915060a4c5a6405380a601440e7810913ca2d320eec07500ee0e2c5ae8cc1088a0eec61041d995e2338c574414d8e92053438641d5922624442e241b998d6249c1ee41799eea084c0e580e71c8605e41098521100506d611781730b5e) (ReplayFast.packedGroup 6 0x15e42b68a871459010e1998a370012009c05283b70df62a6c04285f10c6a17ac1c8802915d2120c5838a8515e238144858a7f03fa014c5b1804301da111c5ae40539142161c463404380522ba405280271c0a0edc7198448805300745b08027014a120c004898d131e02dc00a80b3016a02c4578804300a600a45af811d049a17c431a8103076e1bec5838a85153504761c88331183500a60298a37016e2d6c4c6898f00520e1c4708b66808702d4059801516b600745b0898d131e0c6418d8321008502de5ad801d16c2002405b83190646073a05bc027016e2bc408e8a370062032a08ecb0716b6009c0528483014e17c431a8a85036e2a6a086c0271686040678f8a9a816f02dc5b1801d07fa2d8205bc01d004e23f433080ce814f008c44b408988ea3552028c01d16c20ca45a185f30cda17c431a8085004e029424183a7070a0e0c5b18b5d1bb602dc578404396be2d941c88c1a803b2d6c0448009014a330c51b8051153600740428483131a263c0538b5f09260e445838b630262010c5ae838905ce0db40808af1023a31d4095868100e633f42ff810d0bdd04ae1608b5d004e0d4421686fd02822d641618c0b16a10476042801d06da04c4004898d131e18cc318862f19fa33a44f7810d9b6632740fe822916ca02041078b50820304345c4404380861a12053c04302a502260288a9b0012330c51b81cb014e2d7c044831904262ab2044c16b014e2d7c0048cc3146e0e0c04440a7839600240528027198628dc0288a9b003a120c4c68493092e0e441978b0716c6121c09888a51276043457886850f8602c4175810480a300240528027198628dc4c6898f18ee1bec29e80511632029c5af8d4d03d2068c5a840a7814a002401386fb18ee0e8c0538419138d029e01380ce80a3029400480270df631dc29e8cc3146e26344c781ed00a235345b18b5f070a02260148b5a80a312540f74043814a009c20c80ce8053009c0528483043e149c4e586e8804f02942418109004e2a6c01a8117160e2bc40958b5b00522d7c04a81510c6633f42938089146d00a65ad802715362c1c08b8af1025604740528109090600244c6898f005228dc011808d02a218cc67e803f06320c8c5b0839107860dd46a64029804e2a6c01a80090085009e5ad8269014a00240538b61004e2ba406b80290212120c0048a3711822d7c58388cb0c6618c467e8ce91b6601445b28361072234b2013c0a50212120c00480af1b222d8c6618a37160e04c40a8863319fa009c5a140a78012029c0e08af1014a120c1918b430be218d405bca85160d029e58380a715d200a408480a5090602dc1b080510bf618d40a8812f11262d6205bcb07005204240528483001202dc02885fb0c6a0544098812f16c62d641ce8cc114fa227463c40b786de0db45af80b716b9029e0148109014a120c1fe8b63014e2c1c465863119d201441b0836d19822d72053c02902120294241810106c2014405385fa82032bc401481090202014479285f882030db408040b7872204240048cc116c62c1c41480b70785029e31a88cb160d02960d98319040a2d6c05281e10212029c1b08371153600a406680b684d3021c58340cd9686021445c40a7840a029c052c205036602940048269015e330c1408b6106760a5414780cc852b2d6c0048cc3146e008c5ae81b30632042414a8a9b168602141b688b8852b09a40578d9116c62d7408b8af1089a10d43aa428196b600246618a37004606cc18c8281052a2a6c0048269198628dc5ad8b5d05ce17ac2f886750c6a0b140a3813f16c62c1c5788dab0f9a04241b086fa858b0a5454d80a504d20b14004820519860e4451b8b5b02122c1c414847f16c50b160578f1e852b0a545b28009014a09a466181b3146e2d6c5ae82e7063222f4042836d0212341425c8b190072302214ac205066206ca134c20503660cc41344281912e2c1a134c28104d22d82147c03914590a06102832f036509a65748205036602941fe8b6307260ccc134840301a6362436b831684d328dc2018b5d16b6029408488bd1536045c6c48ddd091a169a126ca371686142c5168ce5153508b6370822b82620254345868d069e33f431a8b431d9a31d454d822d163233945a8420596be00240e0820503c1087e004836106de1bec54d420596b6149c2f9866d0be218d42f58071160e02540d98319014a030408488c11536045c578812b02a212245b18d9715d23afc3a683a90d21078605280ce82a7054c39c41cf99de28da0d9c1b3014a09345b041b3814a108a081c3fd10322d8a05ec385090a2c5a052c0bd16c202945af8715160d02f60528b5f07be00241f98b5b017a040c1b081b30383330c51b41b382a626344c780910046149c2f685f30cee19b4180830705ca0b9c19a8b5d16ca397c37584b916ce2c6447084e9150d02f60d98361017906ce0528b5f16b6054c1ef800919de28dc01185270bda19dc18082e702d71a145ae415380120c7c06b8a36820702945af8b5b0e8a0d8c080ce3316b902f6052890716bd02de1998a36814f00241c783c4814b02941c88f4d001226344c786610ad615d42bc8f45062e3cb47578a7b0c061d3a052c009065e0f1a051c32b0e710226004804081070dbc36a4057866e0156004804880a70024661402796b6007418c831f0d0a2d7c3e18ce316ba))) (q (q (ReplayFast.packedGroup 6 0x263c0438089040608245a88dcb05b2050c58c8af10156042c0538f5316ca2d6c25c82e70eea0c1433d8614814f00745638b6300a62d9c004805716b2021c04482091b96050c578810b015604bc0258b6116be1fcc5ad408796c6012c5b0801d158e0254043809316be2a6c5a8802f017232e40fa814316ca235c58c84cf16b612e41fd83e90e9502265b1805316ce0e8402b8b59025e012c5b0801d158e002433e862f0112042c5788143010208645a882c302aa120c24586ad16bd02260978d7d19d219f431780a71536335c33c80430f722d445af8cb916ca02245ad40a7825e00745638113000e2464021814f03962d44160823680a7014c5ad40a58d06225a045c36d1131014e0128b5d00962d8402b8b59025e08440388a37003a2b1c029808b1536021c1b689f91af9022e18c8cde80a7012c5b0805716b204bc1088071146e007456383e900a60254043809316be2a6c5a8802f197207d45b283330cfe2c6426783fb106102260128b5d05ce007456383e900560c1418084b906c208fc58c4053804a2d74097821100e228dc173801d158e0fa40158cd7125219e4317830106c20db454d802f121e04240218b5113ce014a038c323011a1a0c053405796c6002444e8b67029200945ae839d136e014e28f8b4c8097012c5b14007803a2b1c0898006809700945ae800916b6012c5af809500a60c6419b8a370a4e17cc33683a880ab3d3c23b4053873a0c3c004801d00962a7c045404b873a124c2f14025803a2b1c0128b0700962a6c0898a09000d012e583805516c604c4025837116be0154029810900960dc45af8b0700aa2d8c2448385012a0d84012810f0d0a0e9c19b822b146d01565838025003a2b1c3428f3b06320cdc5788a3700ae3092029cb07012a2d8c029848902a1012e0258b07004a0074563810f185a1a14660842d066e2bc46128a3680972c1c0258b5f012a2d6c5b181310912014c0a88109121e28dc18f822c80a72d6c012863319fa149c0c58a3680972c1c0448024804f10b41af402596b6009c08482e9072e012c578805316c604dc00e8ac70156009454d8b610eea183403880e9085a0d641b88b5f0fe62c1a013c02515360294017805316c6012c5788b61003a2b1c004806706e20fec5af8b5b063612141f480bd082e162401380550f3102f600e8ac701561a8450380550ee902960298b63068a02f2029c01d158e012c578805300ab042c5834053804a2a6c029805500c6029202ac01d158e2d840128a9b00a62d6c1f4802b06e22d7c18d836100962bc40558009019a019408487750c2a19ec18384b7030200740128a9b00a62d6c0048ac700962bc4055836106e22d7c066806502122d843ba86130be2149c51b802b06360fa430a867b060e2c6425c8b6506720152066c01d158e2d841f4802b063600bc01b8a371632149c2f6867702ee0c1a029c05300222fba029cb5b08820e6400e8ac700962bc4055802515362d84004898d131e019c08487750c1a01c41ae82f1085a03a4099813515d209b45ac404b80963cec5b1404b80962d7c5b0848500a62c1c098809502a218dc336810f0dc102965b0801d158e2d6c1fd83e90f39014e0128a9b068a012c5af80bd005e2d842428385003a2b1c0048109121e0d845ad802b07d20c6c02983a70d1619e41fe830115d20b941cb890b1d6e214c463405380962d7c04a8b06809700945198a9a804b2d8400e8ac7009600945838087022603345b1805315e22d6c1f480a515d23a2c241876c814b11140528dfe80a72c1c00e8ac70226001c0298b60819b0d1405e801d158e044c7aa8006817b2d845ae801d158e28dc00f80cd017a2d7a069c01d158e04fc0ee8b06819b2d8451b8009071e034c1e2801d158e007c1b0837115362d6c19180cd02262c1a069cb61146e38cc1db8b5b016f0c8c39c4083874a1ce2003cb5f003a2b1c012804b16b620442fc8611000e0c640418685018a0de41ef80271489001e5af8b5b118228dc00e8ac7016e2d8400383df066e022e01384228107007456380a901560762003c8110bf2184404580250106001c06240b7902217e4308808b07d21dd40038082814b3ccc5824089871e00240448a37067a0f0a044c38f003a2b1c004808d011217c431a80a50212044c54d806700220d6a052c38f00120f14241849302a204c45b14089811a0074563801f071e002401f83190785015e2168c2a80a700745638f55146e0234028c60f16b5010e049891e804f120c5af801d158e2d6c01380430252014451b8527012217c431a8053070a2d8c0a18b0715e2042c0a8405396be28dc29385f30cda120c0148b5d063e1ba47a1836116a20224616405180fa00241324043804e2d6c2418b5f0012015c51b802916ba0e5c3428e5f01020cd4471850a8053149c4e58a40804f2d6c5b0801d158e0fa43a6401d814a009c00e8b5b00522ba4057804316be087c0298d9b146e0144080405392f6126c0a38c6080870074013898d131e0e4402180530cc215ac2bc83d517f622b479683190499014e0148ae9015e2d6c00e8b61004e366c51b83230219010e1c88043061e007401382eb0cc2034a021c5ed0cee2d6c00e8027014a002418c8333076e0cc451b86fb16ca16a40118a9b00860b94174830916ba0db4613830280870cc4199802915d202bc4c6898f0086) (ReplayFast.packedGroup 6 0xb440c283e51391061624884a7026e16bc16881bb0b1a2fac36e81710d9a06120ddc2d109e61f6209bcf05026d06de61582e0826f06dc20184090376115c431845710a204dc43e41bb8f3a214409b87b0836f103c201897b1e0a39d420481b71bc63a0c43841b785a2150c25486c50155062e0c58743080625ec0bc418b82f2100c4bd81790316100c0bc82d10ea211542c687410dba3d341fd865719ea030407381b39a4e20120c5c4030b1211444bd875682d7286450a81a3033a2aea0a9cb2916a6066c52e414d829a1cb20a8c5b10de2053e32f85568293347c40241438b061a8a09bc77919a200e43da405780ae0136106804d0eb9015e2c4848300ae175c0a181370afe0b44391853b029224ec3944057828604dc16886a50b121c8c0a487291c76015c06f8d6f0ea9052634a8e0902e203040358d3d0ae61fc202bcbed00ae1c4c785874482870b446f44137815614c435b86db17aa116c24181790d9a072c09b83d31b7a050c3ae87450ebe161c41189c282870b4429a41378a623db435b413588c2030c098c17704ae13041f8865c8257334403541298a66116c479411d9d0a14ec4df84cc823702241fc40fb8ac603ea021c12f008503b62b480ec822b160460f410f9e721e0a086c45311a9042e2558a3c820b1f5c7b9410380621c92080c2d50ff103ee2b88f6481db15843e840e991121552069cbed0566267c1108f2f1d1e06fc47388850475033617b8738818b140c76840bd9a3e371c0b884a3158902ae168858c814f05e41fb8868814b26ac240409d92f639c44b7406995a6167c56c40538d96137a015c02b083a1d82015c403013a02942d680a70eba0b442c586dd0dca18b435a824701561c4c029875507a625bc41780c1017a0454034806b0e5e0cec29c837f005638ea05ec713080603041f981150e5e0a8415986ae80a7162c36e86a500a60f245e5874506ce3e0a055c0a508060274053875d05a20a941668ac502e230fc4b7875519120bfa053c403013a0b442c586dd0d9a1a9435d80a506320f7c053899f1c7606c406f8c991a5235bc01681710eaa192c5f683610449029e201809d05a2162c37286b50832029c3898c4d08ba37d2053c403013a0b442c586dd0d9a1aec25b820d09e61c8c3cb8e8d0e89029620180a70eba02944a240a78e52100c1688c11186e05c4060861f13590296394840305a2164421586da813b10643ad40958a06159a049c2a309f9022e78b841900723aea044c56b0af20f5c3fe4087856a33ca039c4611f2901c615181fb108601840de801880cf0b34382406588da0f3420289bb129610bc37988570bd204bc04a869f070e0844791840080a3048c3db809d00a1015e2bf853910d638ec4cf82b301fa03ec0dd805706aa3c0a02bc5390022018466388090f5e12ac288405385a20f2420683a3068a1aca025c7c9061d00be201897a805700d40588117019500a628b8025855e269a00ec181003a1fa413e8024803b00a400e81771be6341a014c2d10039009611c881f05a5007611c87ef03021fac13e8b268013170c2dd88f50f81001e5838b5b003a00240038a9b00962d7c244802516ba00a4433401d809600245af8489012a00945ae8389003a2b1c18c8b5b00560b9c1b18029074e28dc34583370cf237e45b0400980ae0cbc5ad804b026200945ae801d158e014c0048a9b08d20222004c02f0012015a029c02f00ae00945ae8b5b003a2b1c025838900ca2a6c004c025001226344c7805280cb0b9c1b68d4b11860d42029c7c305d6004400a839100a235742de811b020a24ec032405186ea121c4bb402f805e00945ae8b5b05ce012c00e8ac715e210d4590862b00e61f341b682f715363094433402f803a2b1c5ad802b009600945ae802f15e202ac085843500a60312017c05716b6012c098802516ba0074563898d131e021c2418089153601440468093146e2d4401781f51a9a07a40384051803a2b1c0128b5d009604c45ad80870906022454d805700ce2ba46ce805081130db44544051890601440128b5d00960e240988467146e1e140848e0508920f643e1406780ae021c24b8483003a2b1c5ad802b004a2d74004898d01523a2c045810915361f0c00a801105d6041403389b300c9021e00483c680e3046c6754057804a2d745ad804b071204c40288b6100e228dc1998b61003a2b1c0128b5d00962d6c0438af1071204c40288071146e015c09f8467004a26344c783910f860c5417589b10892151a043c0ab021610d43ba80538c4e2c82028c00900a2343c51b405183fa012c029831900120cbc1c88b6107fa2ba4028808080a72d6c4c6898f0e720c945b28391062a13742708b67115a08441058b59043a2d32028c02516ba04fc71f80d280972d6c025802516ba01441c58b6700a62d8400e8ac7010e28dc00f88970bda19dc1f482e7068e0c02043cb63009600945ae805107062d7c1c58b6700a62d8400e8ac706662d6c1f4889b0f86234436b8cdb16ca0b4441a4057803a2b1c5b083e9004a2d7457480a919be022c54d405396c20c6402b8b5a80a32d6c0298b6700962d84028831900af0c844688b6480a3014c5b3805716b204bc0258b6116c600745638009010e28dc00f808d014a08246e5814315e2042c028408780a62d9c02b8b5900962d845b1802516ba00745638009131a)) (q (ReplayFast.packedGroup 6 0x2bfa0bec2cd1589010e09782031956010a092c4ef12d2256a074c5871c760acc4cf8bed07fd02962c380ab0dba195c2bf84ab01d216b4123857b035e04940e580a502fa01ac0b88257018206e467b80ab0dbe0b4473a85370f2601cc424417d83d2029625580a50e0a04940e58186814b03a42558587048e3d7c09281cb014a0b4412087a30e4d049607485ad0afe12ac2c382470af605f409281bb837621fa092c0e90956161c123817d1ebe0b442c480a503a6090411d852b024909062558ac50b120a9413e829b03222caa11dc7691a81049609284c682fb05f40f4c0bf03a71f5c0c3c58701d202942c4812584fa04920bec0bf030e161c07481af0b5a15fc25582470af602ac36e86930cae0b44035817104ae03040be89331d8e01cc635892707ba33dc3b1417d8c7e33dc0e9412589c60a6a052c0a51ba502fe2c384ab02fa03a42bf8247037624e4151853b035e16b42bd8187017e15cc09282b103d20af415d8bd30776308c6c0837e83d30a8c123823b05aa38d20ddc17b127d049629d85ad0ae60b0c12382a3015604942b982d1037611b405381e8837716b42bf82470af60f2c4a6412588ee16242108179106e2b841118788817f02fc2c384ab01d215fc12385ad0a7615ec4b284e300d636042c384ab02fa03a42bf824702f624e415181af05a206ec2408587048e24e42d6857b052604947088c0c837716243c58258817f161c25580e9048e15fc2d6817d00d605ec2bd829d017e3bea0d7c403095602ac36e8657035e06ec56241af830e1cd2074c0e90a7212ac05586dd0cae06bc7018d1e835f03a40d785730f7605cc05586dd0cae0b12074c0ab0dba195c074806b02e2347c3fd40e981561b7432b806b02e2347c07481870d261ffc5c58738835f03a405586dd0cae09040358171035d01b60368abc84931fc469342418a7212ac70180e901561b7432b81af9a3e254a074c4ab0b0e02ac36e8657158a05c407481af04a2095c12080c11ebe1de405586dd0cae05c468f82d119060b6a0d7c4ab158a05ec074817101561b7432b887f049216ac03680ef81561b7432b8d1f0eee32bc39840e98b12061c12a84ab158a05ec05586dd0cae05c4371864105a221fc124800101d2089c0d740e981d232d439e40e982f621fc66f8625029603a4754827d1e5e188c0778d150bb10926255857f0b0e09242bd4255830e02ac36e865709562b140b88255049237142c3882309561c142bf83f90ae230ac74f86b284ab002c05586dd0cae12ac56281711a3e161c6418255099224ca12acf5f049315e41208254830f12ac2c380ab0dba195c1688e83158a325c16c8c690a560b9417381870af209244a0817e830f31a42e185b50956141474185871ebe29641eb8bc10192061a173cac502e2347c12882411ebe0b6e3bb8d4085b3325c16c84ab158a0244741858705b616b4123882f014a31ac49383dd05ce1b4407b878101561b7426586b685cf170c63442e58b0e024464b8d77014b091c15982a101490b6e05586dd0cae05c416242d9858235dc048418798d61414255857f0b0e05fc4ec85cf061625a466e895b030d0b566c0837c82fb05f4663806a85a7255449142c59a3e1ca2161c57f07e90ad620a8868812312ac28284c7012216ec4ca80b985a21d82048c505056a13ac1858091066e142c471854e8123141436b8091056a3a0c7198ba701722eb45d0836310b902e6275850509560ccc737850b1af602e215ac5870a0a12ac2778e831c6614142558e6f18762dfa048c5051d060c2c18482b5175a002c18c84b717620cdc5d08a5306b6008c0488947174d0ad6197800b17610a6e2c384ab048e16b42bf8d9485332bcc5bb828517010a5603c8c7112450a3e29d806d1f310a060da8d4084db0a9470641d18c3a22c40e88b26845308a46f042698abe0a9c78d86390f8207ea12fce790a1900be6358927005d04861c98f9081df346c2ea84a1093e036c63d853b12a215bc21b80031922131c2a082cf04be14a41a089171a65021e154807b056a03bc04381210246310c4f6829a84cb175475e87650e11047608e8c6a849b096c4d54245819e1604764423b8b5a15ec14c8cc5017e0f7211bc5ad05422782116c2b71e6d07ce4fa81f2845714f47a842299b1a07ea112c0191d322c7a110cd390f81087e72c8182843b1fdc39c421383322d02108c5b1182e197c121825702e61ef2107cd4705c5082e48089030b8908260ae8da8840b1d7c27a875c83fb29945b7819d171907d6193873883db0ce46b841e988da2a520f0c819073a228428386d883bb033c0ecc55f14dd073e34287c306f1070603b8d92837f327c1fd418b9f12198a0c2c4070e7105d66dd89be826f2ce40cc8a50805f0d6c74a400b9e02100c219800b025605c4168858d0dba195c2078dc51e2d002e3ae852d0e6210cc017800a805b349c394400b8016061420185af094e0fec0608652801706140c5800b079e103a005c18508060b44005812b07f605c40608f0c8017002c22a88588017062c0c2813700160f3c0df82d10b1a1b7436686bb0b5e1e5c0ba84fa801706fc16881850e66163436e84030db63a1c35d8d29005a129c36681750e7e1564122836b001506fe0c282d10ea6163436e8657080604ac0ddc171103506161d9845508a621240c2818b0b12378c41d816c830b) (ReplayFast.packedGroup 6 0x6b40e241d5835a010428681c580560d0a0e1c02b1e9906b62af8c2b06f101067888c9b07aa06b4018855f0082389c1bc41ad99360f5447284f7083a0f3c1a185071142050e0c082390e762adc38b8b2c824b007c0928c9b083a16142b88579191a0ddc2dd81430a91049609284dd0a9104960928c2b0d660072092c125035a00c447c8040835b007c092834307e630ac1cf837706f2249457385bb006a23840dc854d09622a247ae4125803e0fe454f856b0ae215d451a830b09d633740928d0c83571ea4782848e82ab036413c40ff87a631440aa8d991db603fa06cc5e101b203720c4c3910095018e2c783911d21008600f85d5054e14f40108bf300c63cd46ac8f51176a060c70b416d8b0a168a0aac21b0282112a0a7c2ab1f1104be20f89b4825705cc117899117ed0406073880081e714cc378814f1dd1011615980e70a363cbc1528247133e38ec080804501e6034c1f340b985f61ce2053c5090b0a390204bc2d10256315469e403f82be249c0e140219366007e2c0801f0afa33fa00fc57f0afa025c00f8021107a2812010ceed003f00fc19c80970afa28142bf888f0042007c4e08a05007e15842ae84ef0f2a06944be4097812e0cdc01f40978afa1604213402180423bda046c2d107d50086168802108ce15041f540218042160401f85c103b1008601f808d066602e42be8581084a0082021c70f10d1008605c85810a82007c0538021025e27044ae8a0313ee025c1c2895f10d2030c0218956825f16041f4895910d1008609785810afe15f44868f0f0041029e4f48959014d04be2c080ce814f16045e7408d8172160439c8259011a355c4f4858104b215fc4fb895f063a21a417d80a6811b023401f40b9807e16e424f88e9093902360508394810f0c6c39c403f82da04bc046808702aa00fc05c88bb1146229c10080970afe06040e584d1115e0b0465d8d090ca208c205cc57f0afa06a40ce8997133a144c18c899d0afe15f42c089930a4e17cc33684dd066a26844cc8c13075a002c43986c1111900fe0b6801f0afe023409780870afa22ac4d289891de602e44e285131372008c18c84d1007e17ac30c8cba82db021c00f857f02da06046c081cb031226f445588df035626e20c4c16d0afe06040e58d81011a021c0c4819d132e23644c981ab86de0c7c5564189810e05b46c0857f0302072c097808d0afa22ec4518891116a02e4477836f118a17fc289866d0632304c26e88c882db02340aac15502da227c0ce896682db068c7584155803e22ac4b68199131104be046801f0afe15f4286888f118a27140ce899c811b007c2bf857d025e14344478a0d118a27140aa801f0afe17042df815d011904be0b6812f010e15fc27184eb118a27f450581a313aa260c772820904ba098c4f588ed13c624b41b78139134505b6097801f09c62712097c087003e15fc2df816d137a062410489b906fe04bc46f4189803e05b40c488aa82db06a404388bb0afe16fc0d2889f04120dfc44888b5025f0dbc16882d8810f007c043812f02da22ac0d2889e82db04bc043801f02da06260d3896c82db06a409741558346260a097c087035a23144c1801f0346271205cc01f0342067c4554087817204bc043832f117e007c0d489c0825f021c198832f140a02e62be858119fd02367a58180810f15fc1c88783061d007e043808d003e15fc2be8f1b107a2312046c087003e1ce42be858102da109c4f483251409021e00f8eec80431d6435e401f8b82160401081d90042021c046810909e20c64113855d0aca15f40aa827d05820b3c0e28949113e25d409781ab1b92062400f8279017223ea0e2c57f156d05562bf8ab712e102362e085811dde2c92010c0870042160406787f10b7215f42c08895013e0d043148da5121900862c080cf010e13c418c82270afe15f4046818900421c440bb81aa804315f43b08189044e15fc2e085b90b0216fc47b820b1de2098c16081ab11e205dc0108eb91bc60712046c581019e0c642e085b90afa16fc0ea8483058623dc1058909011a008c01f827d0be20b04167863502aa04bc48242c38b021fc20eac5810afa1d84067857f0aba17042128d8913a22434388827d059e30542408728835b15fc2be8ac2817317042c08ce30f19021e77b82c3010e3bdc05c857d063215742b285c104fa0b3c16880ab12c61b7437186570c82075413c81ad1b5e00b418587ec83ab15fc13180dd133a00346dd8c331306066446240878b023bdc18c85c10b7216fc16182d1010e033c3f881d4835b089c2ae8565125a09e42ee81890359021e05586e30c821b7432b82d112c6355416782270aba15942e085b90b02021c16a89af027e24b413c8189005a17740d642d585a215fc6dd8ab713050b0e16889d4817315f403b807500f2026c05c82c30ec216fc16a40b98afa09f405c89d485b315f442e42d58f5e0b7a161c57f1a7206020d5c761035602aa15ac247087109b62d6826c80cf1444033423f80da175406d8c7b1e5e08fc14740a7814e1eaa14dc00b1c01096620982b484ab02ac36e81790d6d0946168846b126d09063ec84530fbd08ee68f8cae8433109c2144203920e07467318b82839b18740e881cd154507a674484111d81074e3f18148838b01cc43641b9843207120d7c589030f0294288402f87a631ac493802f0fce)))) (q (q (q (ReplayFast.packedGroup 6 0x1b74366828d0126216a0dac04d00d605c416886950b1a1b7432b823b0ff60a346a087ff013a132205fc1bb017d0436022804d1302019c035817105a2002c34a80d30e8a04347958114821b3bfc49940d385560b442c686dd0cae16bc6578257048e030411181b0808b0114033c04d0456019c6158a7280cf01342b9822b0eaa019c29c836105a216340da810d03aa06e40698ec105022052069c53101a506e612382a50eaa15cc0338241044506d6168804d0b1226a434a410d9906034c3ff4045809a0b442c686df00d611f40b88695021a1d540228d310f9d01163aa847d05a2163436f8d411a6206d4264804510250436168804d00d605c434a858d0dbe02740dc87fb1dfe14dc3dd408d85a2163436e86a5011a04346fd422b845620ec026426182e20b4471286950fe206e4394425f809a12bc2c4823904fa1c640768c3b16ea338c14f87290e2e0a62115c04d013a16240c3c187009a14e42d582d10b12002c10c89e104563c7411fc04d05a21624052842715810276026822d009a01ac0b882d1013900a60148288846716241198736837303dc0dc40979a3e05c404b423584be25ca119c539003a3492116c01d041f14e4052884483730a9438d871c80cf162400e8066812f025c03541ab92de1d52090ca4b00a5040e2b882cc81ff11243aa40f19b321d52069c4530e6100862ea80210a762af42b980db03aa034c132823f19be186c30580ff03ca3ad431285d9056e03c207fc02107c62af2069c5d50042036c2b98abd0a763aac0698a4700d629ac14740d38042260455e82db0abe079407f40218baa034c010855f108e322c0818031119900860108f2f0242034c0d58121073a00844fd822d1e5d06ae1c983bd0459048606980211e5e363c1de83b5045903fe75a8f2f0baa0aa430d860b0c4a17640dc80f195da34446c7402181a6008407880ff02420cbc6c741218b5625443d240ff89ae2fa2078c233046a0aa407f81eb024603c47ab812117d103c6069823504660aa407f81eb024603c43aa80df03ce3aac010840308320b7c446887307da2172078c0f106ca2f742218d8e81a70aa47c480d3035609ec1548f8901a61754130820f147601842898a2884c3034c1548f8903d628ec11541ab9d6a052c0f580fe81a70aa401085d502461d9415885d5055206ac423812318c6322c0698cb316f20d5c1108d391e5e098415b82c304b10ac66458e110f4d0a5e0098e1e836333dc3aa417b8eba04563a6853b054616b40dd817b05620b9c4cf82b30a2a38ec08a81b10a22037c6508a8f152602c469f829685cf06ec29d82a30b5a0b9c706851110550b9e12381bb0b5a0b9c29d82a30b5a175c62c42b18b5a13dc4c082b105de175c23b873b1d0a09f46268b0e85df14ec15185d71dbd0ac64c084f7003a06ec151817b133e0acc71d81b101be0ac414bc7550e760a5c42e884b08790a5e39d8755048e02ac36d86df17aa0a5c729834b10b50ba615982b197da1e6a14bc7550e761a9c727417b83760a8c0bd899f056628341588569090105ee29d81bb02f60a8c123829705de07ec174855f04fa1c62177c53b17c206ec4eb8316837b0a8c72e834c82f714ec151824702f606f474b899f031d0ba627b82470b5a0b9e2c282628377091c2d681bb105d0b965cf8b99086a2bd2028c5c300a10b86511843514a90b6e1558b2485b3106c3f84067814a019a16bc01d00cd07ce6958754803f007c0f942d5803e3d12167c01f10710b3600f87a08597007c25a4167803e059a161c01f0f210b0600f8d5882df007c0b74263803e199a12cc01f14c108c600f8c188457007c2804211803e256a105c01f05e9082600f8a86840f007c6b54201803e283a0f7c01f1235076600f88ac83ab007c435406f803e01ba0e3c01f09d9071600f8ec28387007c5f941b7803e359a0d6c01f12d506ae00f8c4082c7007c3804143803e2f6209ec01f13e104ee00f8a88824b007c49d4105803e179a07fc01f183d03e600f88dc81d3007c4d84061803e07ba02fc01f02c5016e00f85c480a7007c2bd40419ca61df200ec05b00a6018402089db00390106029804109ee09f402f404180b601041db805308ee050a029c05b00820edc472806100a625ec0c08761156e11dc39d800b16950186020806119a20cec76e406180820ec4741805b0279017e7418041020a0cec330808919a1016e020832f12f6016c7a68cf480b708ac3da4053865e0106020853d10ea014c0db804080a7007c2c38e83008214f41bf805b00c20b8468d85ab12f625bc1e989db16660d4c49784191512006405780f91b76014c13e80ff0875014e153822d1e3209cc13c82d71a8a210a020c01f008216ac4bd896f07a6276c1e7840300be3a0c1848a89003a03a45b68df307a625bc02982d1015624dc36e865703a611742a5809c80a72d5c1a28df301821fac40582570422196c3b980530f6503a612380e880bf01041e783d31cbe24f402cc39d00a9010600f81c3035a010409283cf00b23a0c29c86b306be01fc03e80d900be31b409d83f90ae21e8468682cb04f904ee1af81711b46030443c892b0155017e29c8e791a7a0b341034059985601041e7837706f216ec0ea81c509e20764185801d030217dc0d5805900be08b45e681c718b604ea0d5cdf303561cc43f584bf111907660158660838b) (ReplayFast.packedGroup 6 0x312a040c3cd0ab5016e15785b10cbe19943b3403b88be04aa00cc53b12c90026627859f1d42141c0048093119e386c30b87c100c500260c585070a06024c0078c4f0b3e3a842e9858309c613643428009054e3c645dc82dd042e00ec1f9816300b608c400c85c71afe20640a44019854e032409182910282020405f839d061a054400c403b8ba6313c2cf85830a0e024c7508503001e062c27184d900120a9c5dc83f9130e016c2bc81e703be00ec0b740098d0a002479383770096368c1014149816205220c5c5070a06024c0078c4f0b3e174c03a80790d0a012c1548f270442016c1bc853e816302c4075c2e502022882007cc4f0b3e3a842e9847b0abe09a464f80491af218e402387c101d601d403c82e3001e003479382a10a320fe461e8a91007e07343b5854b08f22c02049c5070316052c23d80930091062e2b8859f0cc1061e7a5815d108505fe342837700c7018c1df417d8aee15b41cf84ee82930524055417b95fa2f2421a8bc482232aac57b811115a505ae52f843514c9054604c80ff027625e20a4cbef00ad045669b83e902a1041601f8660816304145d1409b81623aca045c08b0c9d016e0a582e300b6026c0f58008821b15c42bc82d4820f29b41968a26820b2eac21a8af682030c7c39c40fd89fe1ce207bc31d0e7103d6192873881df0ca439c40db88161ce2069c42d07b902fe2168106817b11343aa40ab889e1d52052c0f70ea902761ed8754813316ac3aa40978b6e062a049c0990529019622c8064811b092c167408b896e0be2039c405131501c629c884480db157c0248c9f00ea209a02fc05f043d01ae02584228017002c3b040678526385202bc44b0ea9013607a87548083150c445403f87a61d52017c5ad048e014a014c05d024d009666f867f0451002e02680a500ae02743aa804d00ae002c0be8171005e00942c482d701561b7432b81490dbe08ec459402580ae002c1ef802f098605ec073400b80ae009402680290016267c71d80fd0466396c0af8ea2801702ac36e865700ae00bc02682d1045a08cc046800b02e205246088ef90ef601b2014c755004a00a422b803f054201aa01fc02901561b7432b8057005e0134168823302e20524790808d10de095a014c75501561b6c5ea802f008200a401f80ab0dba195c36f8531116605cc0a4403f804a0134123899f054238ec159881d1356381413c8569007e2b12020c0ab0db62f5402b83df005e013416884c30466002c6f88171182205ec0204057809a02940128057133e0a842d68067009a162450680cf0fe22c74045873700e614e42b484ad0c423b742888943020a01c40b58ceb067d022e3f880ab0dba195c6f540738b1208d439b405780e6002c02b407381561b74033865704921ffa02bc02f00ce0b4403980570f5901b66f386b680cf01340178179004a002c1288067055205e45f6875500d7091c11180aa80cf02ac36e865702f215cc035817104761ada014c76b1cda1dba012c589005e01342eb8025005201b404580670e61022e29d806b02e202ac36e8c0f0d6e04943bd406d8a7616242eb80ab0dba195c36f80db0ae61d54035817104aa063445981488053009405586dd0cae00bc026808b00da14bc3fa8813012e15cc01488148117009405586dd0cae00bc026806d011615cc046c06b02e208ea045c04d005e009403680ab0dce19cc36e8d5b0cae00a406982c7009a00bc012806d022900a6026802f004a01b40148c5f1bda2012036c5890bae02ac36d8bd509860a8c05f817b00da14bc2c485ad0bae022c4a1885481170f7c168841112860ae2036c52f0402036c37c88551cda1d52012c02f01163e0403681e91d8238040128c8301ce14c43b8402585a2009428b8c4480db022c036847c81170134168802f1a82022c05586db0dba195c046817907f225bc1e584b3017a0402046c04d05a23504045806b02e202ac36e86571b89022e017817900db08b40264067845a05e2022c0790b5a0b4a017c2d1008a019c017806d08fa1c9a036c02f0eaa01340368e83076e1acc00e834508de0232036c20f009900be022806d0e6e01342c4802f0466061a017c06d00ce011402687370a72154c6758a47158a00bc12f406d809a01b40d780450116019c005826080db019c022804d0126396c01c806d008a002c11f4093805e019c022804d05a21624049800b043201340228067005e024c0bf815d04720b44411879f0c721f82049cdbf00db0b4441d8e7510c100be033804505a2163436e8657009a00bc12b817102e61cdc11b8e9c805f01b40338045009a03043f88779046600bc42882a105d101b603382d108d63502017c5af05a201340358e75005e1c9a033c04d0a76019c0ea804d00ce01b403581710a760a9c160804501dd019e0228067012616bc086802918be253a014c2d10b1a1b746ad8657196e090c0148786821b013402282d10b1a1b9c33986dd1ab6195c069810d009a045608a8cae81270134022806705a2163437386730dba356c32b8d410126034c231810d0ff6045611687fe821b025c163881481a71dfc04b879c81270b446a0858d0dba356c76a87870efe38242928025188a0f8428e828680cf013408a804505a2163405f86e30d920a6c38f4045809a0b44033806b02e2011408687390d2a06d408a80bf01a60b442c686db17aa)) (q (ReplayFast.packedGroup 6 0x31a47b5803780fe050a00dc00b0a1205d2002c00b00d202ac28380051cbe2b5a002c085159a037406f8a1d000a05740ce8ac8800b002c03480ab0a12037406f8a1d010a2b34047834501ae072c0c1801b006e2b540028f29009a273206fc069067202aa042c0dd010a038c50e408581ba035c0f2800500d233640428ca70012002c03480ab0a1203743c185071caa2b7c06b81db1596079400289d7039617b4674851f139a377c56b40dd957e0374566800b001201a405585070a1239540bb804115bd03760058227157e035c03480ab0a0e068c0cb8a1d159228342af81f081af002400580690156142411c8acd103e06040bb8abe817700240bb881e815b002462640ab80160024034801301561e7c72040ab81562b6c236875a8157002456e80931b9e08f4566819f035206945648a1d0f2a2afa034c00b01562b740348ad5016e2874023800b015a2b340558add00d22b5405b8a1d0c7a2b240198197157d02b6005800915aa02ac56e8069016e28746ec801113ae0c3a055c0ab159a2b5407a8f1b143902ae0d28abf15aa03d431c8a1c813b002c2e8809d18f502a600584f11c8203f204ec14f0c9902360278b71034e069451c80579aa6054a027c19b0332065c5338d53171d0066735800a8027002c06b8013166a00642848ab680332eb40048013166a06940d3819b170629346a480068027002c00980d70032141c36b8091175a046c671841d1b76072c57589bf15a60cdc52681a91706079448e8aaa8033004c671800b01ae00645d6850915d6002c2c287831b7605c400980df01ae273c3fe8579048e214c0db81c50e52006c01b8a4d15a625fc5558085015204e45008ca68033002c00989cf09e216140b6811b19c608142dd80ed0032301c02940438012063a009c00b01ae004c08d81cb0546010c284875d02ee2cd40b081830066006c01b8039149a2aac0888085009e01366b98ca68087010c0268bad00260a8c14e8a0d000e067c0cd8b831b3e2cd2026cbad0aee046c73782048087004c123800b0b06035c28386a915ee04b408d801304fe339c14e80430aea03941358aeb015a04cc63f404380ae02ac1cc821a8027002c57b80d7139e1ca406e8585020a092c0468b83017604b4009809d012607bc5d580f1009a02bc236804315a5004e00580090496004c2c2819504ea219438140bb8016035c2838091175a36ec0d28b34811b002400585850496273c6aa8d69172a09cc0468703050a02ec10a8b7b0392059a06ec0d7020a04b400480d7020a046c58580dd18990416097800a81bb002c15589af083a0412012c0250301035e06e80d713a6293206bc0d702622ea206ec00b01ba035c5d485830b4a16f47c48a4d026302dc5cd40dd8016002406b8b0b01ba160c2d285d1189903760048b0b01ae2ea406e8f7d019e053456984050e1d03760058e6b01af04c406b80dc8263108c06bc00b0836035c0d5812d88de054206bc00b02622eb409b841b025a1a145cd858301ea168c52685bb19be035c1bb8aa71b9e1d042368baa826f002c0988e110626160c2d185d1084504c60058009139e16645cd8c9f0262033c4198137062a01fc03c8609047a074209bc00b0a06046c0e1808a8263002c64f8593139e0fcc096850309c6071441f412d80161a1420d889b19262eaa089c9b500150376005811b02262b4c06e89b48237002438b8d028227002c0678e110ba2273c63d81c31736022c20f86a91142126206ec00b083e03745c18f1b02350376004848313fe03745268e63026206a40d1807f175a334c59a40dd99be011c0248aab1616003400d80750226229406e812d15d504c65268e6303522eb427183148237002400580c1084608e4098800b0ba219343f88c7b023504c64cd82d880b31a1402c80c8805b327c0d5402180121fc40dd4009801609ec01080090fe2002c09883cd189e100c004813702f20fbc34c865f0a2a00b209bc00b004200240678137189e3aac4e98a1b13ba2b440808ad2826f002c427875d001604c400480210fe2033c4ef80b915a104c6004874c814302e40984021801602840048c4f026e008421141378016028400482a90ba60b8c6d182dd190e2c24187411b81162e6a058cb5508de04da050c00b189e0cd4637400f8b6a052c4e78cdf01421f6a004c00b189e10740ea8009016216dc007800b0162075462780091862107464f89608163002c62781d5001235e42cf85d305c500260058203035607540048c4f0b3e077c20e8ea116aa046c3428315062601f400a8eb30161046e0058c4f03aa167c10180090236002c62781d50b3e10740a58ea1040600242e9850f077e258460e42038016313c0ea841d0012077c2e3831283d73a4c1df41e788de079a0f4cb49145e03d45a041df8016077c637416b8c0e18ec07b864c820f08041df40a3820e05ec05181e901ea05ac51241e9976e10d457c40a3814603dc170417b82f6028c07b8a5a82f7299407a8bbc820f041c57d810102f5079e5de8bc901ea29920efc00b189e107415485d30b3e077c004831505c6368c742850e83bf002c1548c4f083a3e240a541d598de002a0e6c0a51ba106ee6268a6283732adc69b41b5801613dc1df41af993e07d20c6c5cd08ce062e23780f082df15e47178e4d184505465aa8baa829300fc10481aa819300fc07f409380f6) (ReplayFast.packedGroup 6 0x2345d884671cbe039402b85bb014e0c5c04e801716ea2c32053cb9d174a0e44009837706c611b442a409d862a0c5c04283390f0621ea046c4f10117039403040838126154203bc077010e03bc5244077973a0404527405380fa3aca027c2af01a500e63d680830f25006608881bb02310016047871880030004002803900a6013c00c80130376044464f84e30cc203ec32680a7035200fc23781fc80a7004c0008039000a327c32681bb009e01a41f98053003204ec2bb80b3008a31f40be804b00ee02340f44077823a087a029c68501d20764029881900fa032453a809b014500e6000809d084600e2022c25b038d00e600280130002327c32681bb009e0064088809509b2058c271817509e200e40458045145e28e40cb8a43029a01da027c001000a013c0098005000201a444d831312f2327c00a801105da0bac0688315026e032403e80bf014502760008005015e008c7088313000a000405780231066033c05b80c5013a1b3a05bc013000202bc03480050046033c0858c9f02ea07a40b9874d019a02e405b40cd94ae069c5df40b78c9a03343f481c310b102be0008005015e3df40858e1106221262057cc9f0c9a038c0578153014f029c33040af821612647088818814f0e742bc81d880ef327c0ba898500720dfc045404f9efa38441894045816e285c03b403994ae084c5b4401980020014009810f006e06ba004c5bd03b9000600080390056002400c802b008a397c00d839d19262992022c02b014a0d0a00dcf4d062d002601c802b000a000400d80131986354c2af81bb00f200243ee804512421b4c0c0815f055607dc2dd812f028501160228013000a06ec01c827700561f7413c8cc30abe00640188d53014e0524152804e814f00ac3da404f8246019c0f880e68073029c0028039019e157c1528a6e8073029c02280050002013c51c827f0036290c0cb8a2f007224843c18dbb030236b4112815702be295c0848117147e191c508404f808a0014000801b009e02940d48bff14d205d451781770081013e51c801b009e05d451740a7808a001400080a71472006c0ba8e11145e02340cb8a430352029418b40a7808a001466180e51cce02bc059814904f101de0098b4900d22d12022c0050002006c0098ee1008a330c6a980310abe01dc00480a7019e399c0dd8e111066058c12e81951532072409c81f102f237cc0dc40a7802600140228cc30abe002403c80e504b6050c002802b006206447114045800a000400d8ee1156e28ba004c0090089002e053800a837b00240de416d82da002a0edc26d0015035600480d483ab00247b840678012019a04ac09500150316062800a83a300241a441bb80121e7a0dbc009050506ae0048430835300244eb41a580121c5a0d1c0091aa90686571800a833b00246eb419b909a002a0ccc9950015063e3e9800a82cf13dc00541619cd2002a0aec0091ad1054e53c800a82a33b4c005414f9c82002a0a6c0091c710526004895482731aa400541379cae002a099ca8b001504c600486f6825f1bb4005412d8dae002a08dc41f00150466602800a82231684005410f8b36002a085c5d1001504162cb800a81eb165400540e58b0a002a071c58300150386004881481bf002415f40dd801208f206bc0090e55034e004872e816b002441040ab8a06002a052c5070015023e0048238810b142400540698b3e002a030c5a70015015e2d2800a809b00243e2403d8b32002a01bc59d0015008e20d800a8037002c28484f70036008c0ae89f30f2a14ec533810f006d008e004800b0046299c51781a51486085411c828316e6042c65840238012330c2af8045198601dc7338833016a02cc697401b8016142400d808d16362d24517819f00ad006e005800909ee142400d8239124e399c01e401b8016006c15584f70a12008c0ee803d94ce28e40cf8a428047354c030401b810a002a000c00b000a00f401180010036013403480610da6021627b80ce80c3002c0f282ab010a01840ba4085801613dc5924069811a2c6c0d08b48809b002411c801b803600045a9802303422e3a000c00b0046006c01e8005009a085400081951066018620e83428003004c00280230036013412e81910002002c2e185bd03c6291c37680cf054a04645408ab70e522bbc59f8285164500060118005003601340098001007a002400585851c82096c10a823905060d0c2ce841d0612139c0e380cf02f2058c7bb8bf501a6369c5f28123014a1ca2026cb8f034e2ca4770815d13e6043c29d803798d23d22011c00b003600142848507004600dc770804d156e2ca2026c00913ae08540ca8017062d00de00580090026141c2ca8b5313ae00dc0008579028500de00580130a12165400081c5156e2c6a011c19909e2008c12b865b0d7e34a2011c00b0a121d7200dc19d000a006c01b800b09ee004c770892102be2d3c0ff8181039610746dd8783003a023c1138001007a06a45b885950b36141c0a4806116d21c2c54e81e1062e008c5b5836d03fa0e0423880e0806f006c0d481a31692013400b8036809b002c009859b083a1984005841d007e07842378b468037006c02680378016000400981a903462d2458d85950a0e065412d8036809b20cc002401b800a089c0d4800b0026000401e801b06862dc42cb8ee113e6033c29d825b0556))) (q (q (ReplayFast.packedGroup 6 0x7c54f8313061e01f406a80030146338c05f806f049610fa019c0330d0a0322019c483007e0e7434280548023036c0df802d01ca0444331801100fe01e403e80d51efa025406e84e309b228c41088d0d00bd00460df866301ca076418780fb049600446708a9e804700b401184a0805b00b400e85bb021605fa016c02d0eba00a408585bb0036059c7b781b503e900b60bb87450a66006c016402f8eba1d6c0948744805b0fec33080c1007e115469b4005808a0012014c10f000900960828004804303d4002401f80d2001200dc0370009005e331864d010e18ea009c22f0fb1003e00282a50499003602881ea80132ae45098ab50f2a067c55940078e261d340b981cb08d6361a002c005033607b400b80050236066c003850f0296039427184d909ba040c017800902661e0c38c81a302ba0232004c0e5020600bc03e80d50119001e0a58005002e046c08580e50332001c18a826300fa091c1088038800f042c0cc8017023629da002c017000e00ac0024007800e003c25580130012052c006803c800f004c0198005000e338c1358ced0e522adc0098ce31a3e19545ea804f031900160028020800f040c00380130012052c0728ce300be02c438c80f10352068c23f4013800a00240078013003e09bc71e8dd502ba00b46bf80a500360eac0c58880803f003c271801f003600940b685bb02fd007e00280568027001400b8043001b01f4002806b002d001600280090296003c0068029002635b400f803d09b605b42de87ca8027005c0098061027e051c21180f10d0a03aa030c14b003e139c01ec0e50421007e072801e80530034002800f04de138c0144033811e00ca014c26f032605b42dd801708461a14031802506f6059435981b7006500360028009001e039400b8091005602940bc816d0b7616f4269800d0052338c137854504e6064c18488531cca00f404780dd155e03043948da717c900f60b685bd104a052c072803300ba0962014c00f014a05b400b802b000a16f407289af00c2092c139401f82b60842002c00f002e0014052816d0b7a007c3e5802d1c7a064415d85bb00560244014806701ce3d2c0de81b7164900a60078017000a02940b685bd003e1f2c0168e3d005600240a589af17be00a2016c0df0262064c67d8dd4803f003c00280a502da16f400b802b0122039403d81411dd60af44d781231066092c6dd81b704e2210c019400d865e005a002c005001a16ec03140058012052c007800502da16f41d5801f005200f46ea8e3d19f60754016403d828a1f2a014c267038d007e002816d0b7a00240a5800f01ca005c2ba857902060bac0c8842303b20fcc7ad80d50052039a002c00f000a138c0814005800a005c1fc8422800b003c00484e30206005c05584e3007a052c07281c5000a070c00f400d877e07046b6820101bd0026007800d0012337c00b88e9193e004c5cb89068013005c01580a5001205b2006c0170086005c0068422807301fc06a818e801f039400b8039096e003c015817900e205c46dd87fd048e1ca4106865880e3003c00b8039066a12dc0bb8205167501862de878d1081015e00b804380560082007c017084600e425b800f0a1e05b42de821d1f120032007c01708460e8c00781c11ada00e425b80e508060364287818f01da05b406f85bb0b7a091c09b827501122834021815902dd011e12382628073005c01c84230eba01c401240398eb6005c0158179004233243a6807300ca0e8c2358d1b1efd00b63428027814602f2004c55f00122a5a006c0170056337c64f8049008e23a4016807500f2003400880131d662a4401c802706f100ce0c08ab7034a2c9a012c01700560efc00fc9070025006e21180178066022c00b80e3025a029404f8056802f00cc009801701ca044c0308025010a06042a4801b073a029c3f18dfd1679006e72f80e500c202142788113002e01dc00d831705d6007c07f407781ca015c2d981130126020a00fcdf308de05e442b88f30081005e00b807d01ca0184019808500ee015c2d9809d003e035412382cb04e9007e0728057002e06a403f8061006602142de85b30b7602746e0874f040e007a00bc0e500c200cc0578331002d02be01980e50672018200bc017006601dc04e80af062d005e07280610066021403b80570b7a16cc2dd809d0346397c18b814306ee005c0088783048e385c0ae8efd0f9609ba019c113006502be2858719010a1e0a053c48b090a2c3a04ec0a7013a068c0d48db4813b02bc07280570b7a16ec0308113013a061a057c0e500c2044c50680a50065029e072805700c216ec2de80a709c62832053c1f903ee0854669409f821600ca04ec0850065022e198808a811b06b475640838436029c23f4077814a04b2019c033004a01dc1df8cdf0d0a2a9c06d885480ef00cc66f86850f7d00ce0198ed700ee004a019c0e300ae16ec03b808c804b00cc0418024811b018c009402581c6015c2de85bb025a02940d0802509c62e1a012cb8519be009459b81fb0175020e019812d014a038c02b81a9033a004c03b809f0cfe337c0e84033811a2ebc6e7809301ba020c5d9803316fa02bc059851f174900ce5c28a0d000e02745c38cbf033e00cc0af8bb1010a060a059c3990e8d02be0468baf01062ecc2a180b4814f051c0c7409d970e119465f408d8a92) (ReplayFast.packedGroup 5 0x23c00381730ce21ca40068247054a11f401d87448023000406980110e46069400381730ce2039c3944011800200243ad874d002215cc7bf8064802300043ad874d015a1fc4358400980021d343ae817700121d146d0845f01e50026000875d001205dc07280d30e9a00440d2808f1be606040d5867101521ca40bc820117ee045400d8b02802300043ae800902ee034c29e828b0e52076c0bc899b0182083469b400980061c4c23080c30eba12ec337800101a6000c06780e502ee00140a780ad05922ac41138008801f14ec0858124801b0a947c48e81001e0604514400581fa0282001c74d00030054000802d001a04bc00b85c70d0a0c3c40c80c900fa026a000c02d001a04bc00b804b001a00b400080e3000a170c00182a3025e005c0a8807919de31dc3ed8010800b00b4000800d01c605440978005000616b400c824f027a3c641df801d00f233bc008401d805a003409780170095006600b802d001a04bc06580310b8e1f0c008c02d001a04bc00b800101c6171c0a886851032028c00840178006091c00680e3000600142d68120801b000c2d68017001a00940234017800200ac0168018802b00141fc400d8cc2001601680010ad60444015800d03120034002803f000215ac0a88b55005a044401583d70af2000c2d6868503b2014c013400d800a00fc000856b02a22d5401681110056000c1008107120e079a002c005005a00042b581110056236a002c02d000215ac088802b19be0fcc08f804b005a00042b58111005601e4024400180020cc401180048003007c1fd800d000616b400f8f7d048e008416a802301f213640608245000200d40e78906801b000c12385ad00420b54011802d001a080406089070001003600f83fa800700b407280030056044427881670e522a343ae4005803a059c278802e8007000c0028015001a00cc32a869b005a039400b403381ca05440d981d3018234fc0da400d801a039400a8151000a00cc0c482ab1336181409383c100ba0a5c05f40338006039400a8151018206cc32a869b005a005e088840307a2003200ac01f0cc203940868004801b00340728151002100160028023002300fc02c400d807e007c330400580462d54072846f000a007c0df8661002e15e47be81d909c601f406a8154800b00140068bc8800b0014006cd7102f500165e181011ae229b2001c4830022007c0198b550006062423780ad16262c5407b8b1080071a14001848300660e443e18015001a35b405f4003802201b4241803316aa007c342800307e6031c0b58027017e01ec03a807d062a0374237800502f624c2001c685002201b4241803316aa)) (q (ReplayFast.packedGroup 4 0x54714800110d9005602d86b718ce201c37f82b4801700540058185000500560038013002e002400f800b0e26025c63d40138002042406780110eba00043a680c30016002400f84d10a8606142a48ae4800f0004009800700261dc400080150016004c3a68009003e023c06180cf034a075c567401580221c82009c0170026150c0698015034a1c1c15682af0e523a04152824703e611f4229812b0e450056008875c8027000400c80150ffe005c00080e10a8600442688e8103021f5404780131661006600080e1055e2a843ec4015802a006c00c80011d8d006e0008644803300040708543154a004c38382ad0ffe1f641528247025611540e6401580022122008c003002e13d400a801104160bf43a240118022150c0bb8729058a2a9432d8c5d0099004600a80110182266c2a1817709ea006439482c5154a196c06b86bf0979006600a854302ee13d4123801903b614ac35c84bf055a114c0e64019800205e471640178052002200acd43002313d40bb8d1d094a1b1c26a400f8a1e0022006c0a50011002e04280098002004406980090e9a002c007872904860abc006825302d219545ea80810a3a172a006c00101a60044004800b001e1ca415780c10fe2266c0b08745013214bc2e4400b80021c8c3a680110216034c004800b034a) (ReplayFast.packedGroup 2 0x400680028003000400480ab0007001c3af40018eba000c000800909e202e40bb80050b5e114c26283730d86197c12b80c103621ca2002c00909e2001423988f280031d74000874d001213c405c81350e25001e069800b0026001c00887b109a20aac004800f0a92010400a8017038629c433440159b4e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28800 : (runProg 6 (evenMask 217) (s28800,get4 s28800 0) p28800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h56 h64 h76 h80 h84 h90 h91 h98 h99 h107 h110 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4037 u12 12) u56 56) u76 76) u120 120)
  have u67 := (R (R (R (R Z4038 u12 12) u56 56) u76 76) u120 120)
  have u5 := (R (R (R (R Z4039 u12 12) u56 56) u76 76) u120 120)
  have u69 := (R (R (R (R Z4040 u12 12) u56 56) u76 76) u120 120)
  have u20 := (R (R (R (R (R Z4765 u12 12) u56 56) u76 76) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z4796 u12 12) u56 56) u76 76) u90 90) u120 120)
  have u43 := (R (R (R (R (R Z4873 u12 12) u56 56) u76 76) u107 107) u120 120)
  have u53 := (R (R (R (R (R Z4898 u12 12) u56 56) u76 76) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z4902 u12 12) u56 56) u76 76) u120 120) u127 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28800 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5559,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1135 7),Z6688,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R u43 Z2212 43) u59 59),Z3382⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5835 u56 56) u120 120),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1458,Z6892,Z1458,Z1458⟩,(R (R Z2453 u107 107) u127 127),Z3665⟩,⟨⟨(R Z647 u69 69),(R Z6130 u28 28),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1734,(R (R Z7401 u28 28) u80 80),Z1734,Z1734⟩,(R u20 Z2686 20),Z3883⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6392,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1977,(R Z7688 u28 28),Z1977,Z1977⟩,(R u126 (R u121 Z2997 121) 126),Z4980⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5644 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1172 71),(R Z6769 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2289 u107 107),Z3430⟩,⟨⟨(R u71 Z367 71),Z5976,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1530 126),Z6978,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R Z2506 u80 80) u110 110),Z3726⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z6192,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1832,(R Z7502 u28 28),Z1832,Z1832⟩,(R u53 Z2738 53),(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R u20 Z980 20),Z6446,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2023 71),(R (R Z7746 u28 28) u98 98),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3118,Z5029⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z5705 u56 56) u120 120),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1235,(R Z6829 u28 28),Z1235,Z1235⟩,Z2332,Z3512⟩,⟨⟨Z440,Z6016,Z440,Z440⟩,⟨Z1606,Z7091,Z1606,Z1606⟩,(R Z2584 u58 58),Z3782⟩,⟨⟨(R u71 Z745 71),Z6276,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1864,(R Z7541 u98 98),Z1864,Z1864⟩,Z2825,(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R Z1070 u69 69),Z6518,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2078,(R Z7813 u98 98),Z2078,Z2078⟩,(R u126 Z3206 126),Z5237⟩⟩,⟨⟨⟨Z292,Z5762,Z292,Z292⟩,⟨(R u91 Z1374 91),Z6872,(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R u62 Z2367 62),Z3589⟩,⟨⟨Z606,Z6060,Z606,Z606⟩,⟨(R Z1657 u80 80),Z7167,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u99 Z2647 99),Z3861⟩,⟨⟨(R u65 Z845 65),(R Z6340 u80 80),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,(R Z7593 u28 28),Z1924,Z1924⟩,(R u121 Z2951 121),(R (R (R (R Z4901 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1108,Z6592,Z1108,Z1108⟩,Z2143,Z3322,Z5290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5578 u56 56) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1143 7),Z6708,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u43 Z2245 43),Z3388⟩,⟨⟨(R u7 Z337 7),(R (R Z5850 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6897,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2463,Z3690⟩,⟨⟨Z652,(R Z6138 u98 98),Z652,Z652⟩,⟨(R u99 Z1794 99),(R Z7418 u80 80),(R u99 Z1794 99),(R u99 Z1794 99)⟩,Z2706,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z917,Z6406,Z917,Z917⟩,⟨(R u7 Z1992 7),(R Z7695 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3071,Z4994⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5657,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1183 20),Z6793,(R u20 Z1183 20),(R u20 Z1183 20)⟩,(R (R Z2293 u76 76) u107 107),Z3446⟩,⟨⟨(R u1 Z389 1),Z5984,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1542 126),(R Z6995 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u57 (R u53 Z2518 53) 57),Z3738⟩,⟨⟨Z705,Z6216,Z705,Z705⟩,⟨Z1836,Z7517,Z1836,Z1836⟩,(R (R u53 Z2744 53) u61 61),(R (R (R (R Z4823 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u20 Z989 20),(R Z6456 u28 28),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z2053 u56 56),(R Z7759 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3123,Z5034⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z5714 u56 56) u120 120),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z6840 u28 28) u98 98),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R Z2342 u110 110),Z3528⟩,⟨⟨Z484,Z6026,Z484,Z484⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7102,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2608,Z3789⟩,⟨⟨(R u71 Z751 71),(R Z6294 u80 80),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1876,Z7559,Z1876,Z1876⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z6532,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R Z2082 u120 120),Z7846,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z5260⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5771 u56 56) u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u91 Z1379 91),Z6877,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u43 Z2402 43),Z3610⟩,⟨⟨(R Z621 u5 5),Z6084,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z7217 u28 28),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u99 Z2656 99),Z3866⟩,⟨⟨(R u65 Z853 65),Z6352,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,(R Z7607 u98 98),Z1928,Z1928⟩,(R u121 Z2955 121),Z4929⟩,⟨⟨Z1116,(R Z6614 u98 98),Z1116,Z1116⟩,Z2151,Z3341,(R (R Z5300 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5601,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1149 7),Z6726,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2254,Z3415⟩,⟨⟨(R u7 Z341 7),Z5954,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1485,(R Z6922 u28 28),Z1485,Z1485⟩,(R Z2478 u64 64),Z3707⟩,⟨⟨Z657,Z6162,Z657,Z657⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z7465 u80 80) u98 98),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R (R Z2717 u84 84) u120 120),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u91 Z958 91),Z6416,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z7730,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z5007⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5666,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1206 u56 56),Z6802,(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2304,Z3470⟩,⟨⟨(R u65 Z418 65),(R Z5992 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1574 u27 27),(R Z7068 u80 80),(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R u121 Z2547 121),Z3759⟩,⟨⟨(R u7 Z714 7),(R Z6236 u80 80),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u99 Z1850 99),Z7521,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u62 (R u53 Z2781 53) 62),(R (R Z4838 u12 12) u76 76)⟩,⟨⟨Z1023,Z6484,Z1023,Z1023⟩,⟨Z2057,(R Z7764 u28 28),Z2057,Z2057⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5044 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5729 u56 56) u120 120),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6845 u28 28),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R u62 Z2351 62),Z3547⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6036,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1639,(R (R Z7129 u28 28) u98 98),Z1639,Z1639⟩,Z2613,Z3823⟩,⟨⟨(R Z780 u12 12),(R Z6308 u80 80),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1893 u5 5),(R Z7578 u28 28),(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4876 u12 12) u76 76)⟩,⟨⟨Z1082,(R Z6554 u28 28),Z1082,Z1082⟩,(R u57 (R u43 Z2095 43) 57),(R u126 Z3302 126),Z5266⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5780 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1389 91),Z6884,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u43 Z2414 43),Z3616⟩,⟨⟨Z629,Z6102,Z629,Z629⟩,⟨(R u65 Z1704 65),(R Z7322 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2666,Z3875⟩,⟨⟨Z864,(R Z6362 u28 28),Z864,Z864⟩,⟨Z1954,Z7625,Z1954,Z1954⟩,(R u121 Z2959 121),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨Z1123,Z6664,Z1123,Z1123⟩,(R Z2161 u58 58),Z3355,Z5511⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5629 u56 56) u120 120),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z1165 71),Z6737,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2279,Z3424⟩,⟨⟨(R u71 Z361 71),Z5964,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1496,Z6957,Z1496,Z1496⟩,(R Z2501 u110 110),Z3715⟩,⟨⟨Z684,(R Z6176 u80 80),Z684,Z684⟩,⟨Z1818,(R Z7491 u28 28),Z1818,Z1818⟩,(R u53 Z2729 53),(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R u20 Z973 20),Z6434,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2018 71),(R (R Z7742 u28 28) u98 98),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3114,Z5014⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5684 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6813,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R Z2316 u61 61),Z3498⟩,⟨⟨(R u65 Z427 65),Z6008,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1585 91),(R Z7080 u80 80),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2576,Z3775⟩,⟨⟨(R u7 Z722 7),Z6252,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 Z1854 99),(R Z7528 u28 28),(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u126 Z2815 126),(R (R (R (R Z4846 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R Z1044 u5 5),(R Z6502 u98 98),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2069,(R Z7806 u98 98),Z2069,Z2069⟩,(R u126 Z3200 126),Z5227⟩⟩,⟨⟨⟨Z288,(R (R Z5740 u56 56) u120 120),Z288,Z288⟩,⟨(R u91 Z1368 91),(R Z6859 u98 98),(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u62 Z2360 62),Z3566⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),Z6050,(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,⟨(R Z1653 u80 80),Z7163,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u99 Z2642 99),Z3854⟩,⟨⟨(R u1 Z817 1),(R Z6330 u80 80),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1919 u69 69),(R Z7588 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u57 Z2947 57),(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R Z1102 u30 30),(R Z6568 u28 28),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u121 Z2126 121),Z3318,(R (R Z5274 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5821,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1393 91),Z6888,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2449 u107 107),Z3635⟩,⟨⟨Z637,(R Z6112 u80 80),Z637,Z637⟩,⟨Z1724,(R Z7372 u98 98),Z1724,Z1724⟩,(R u20 Z2675 20),Z3879⟩,⟨⟨(R u26 Z882 26),Z6380,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z1972 u98 98) u110 110),Z7639,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,(R u121 Z2963 121),Z4971⟩,⟨⟨Z1127,Z6678,Z1127,Z1127⟩,(R (R Z2187 u98 98) u110 110),Z3375,Z5535⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5563 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1137 7),Z6690,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2242,Z3384⟩,⟨⟨Z334,(R (R Z5840 u56 56) u120 120),Z334,Z334⟩,⟨Z1459,(R Z6893 u98 98),Z1459,Z1459⟩,Z2454,Z3666⟩,⟨⟨(R Z649 u69 69),(R Z6132 u28 28),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1735,(R Z7407 u80 80),Z1735,Z1735⟩,Z2694,Z3884⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6394,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z7692 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3046 121),Z4981⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5650 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1174 71),(R Z6771 u98 98),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2290 u76 76) u107 107),Z3441⟩,⟨⟨(R u71 Z370 71),Z5978,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1535 126),(R Z6982 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2507,Z3733⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z6196 u28 28),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1833,Z7507,Z1833,Z1833⟩,(R (R u53 Z2740 53) u61 61),(R (R (R (R Z4781 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u20 Z982 20),Z6448,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2030,(R Z7754 u28 28),Z2030,Z2030⟩,Z3119,Z5030⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z5709,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6834,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z2334,Z3519⟩,⟨⟨(R u26 Z459 26),Z6020,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1614,Z7093,Z1614,Z1614⟩,(R Z2585 u58 58),Z3783⟩,⟨⟨(R u71 Z746 71),Z6284,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1870 u98 98),Z7555,(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R u63 (R u53 Z2836 53) 63),(R (R Z4853 u12 12) u76 76)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6524,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R Z2079 u120 120),(R Z7815 u98 98),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u126 Z3208 126),Z5239⟩⟩,⟨⟨⟨Z293,(R (R Z5765 u56 56) u120 120),Z293,Z293⟩,⟨(R u91 Z1375 91),Z6874,(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u62 Z2368 62),Z3591⟩,⟨⟨Z609,(R Z6064 u28 28),Z609,Z609⟩,⟨(R Z1658 u80 80),Z7168,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u99 Z2649 99),Z3862⟩,⟨⟨(R u65 Z847 65),(R Z6342 u80 80),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,(R Z7594 u28 28),Z1925,Z1925⟩,(R u121 Z2952 121),Z4925⟩,⟨⟨Z1113,Z6594,Z1113,Z1113⟩,Z2145,Z3324,Z5292⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5584 u56 56) u120 120),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1145 7),Z6710,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u43 Z2247 43),Z3390⟩,⟨⟨(R u7 Z338 7),(R (R Z5854 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6898,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2472,Z3691⟩,⟨⟨Z653,Z6148,Z653,Z653⟩,⟨(R u99 Z1797 99),(R (R Z7448 u28 28) u80 80),(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R Z2713 u120 120),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R u20 Z924 20),Z6408,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u7 Z1993 7),(R Z7708 u98 98),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3092 u58 58) u59 59) u64 64),Z5002⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5660 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1184,Z6795,Z1184,Z1184⟩,(R Z2294 u76 76),Z3449⟩,⟨⟨(R u1 Z392 1),Z5986,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1546 126),(R Z6996 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2535 121),Z3739⟩,⟨⟨(R u7 Z707 7),Z6224,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1837,Z7518,Z1837,Z1837⟩,Z2772,(R (R Z4827 u12 12) u76 76)⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z6460,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z2054 u56 56),(R Z7760 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u126 (R u121 Z3156 121) 126),Z5036⟩⟩,⟨⟨⟨Z247,Z5715,Z247,Z247⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6842 u28 28),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R Z2344 u110 110),Z3530⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6028,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1633,Z7113,Z1633,Z1633⟩,(R Z2610 u98 98),Z3801⟩,⟨⟨(R Z754 u80 80),(R Z6296 u80 80),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u53 Z1879 53),Z7561,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨Z1076,(R Z6536 u28 28),Z1076,Z1076⟩,Z2083,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z5261⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5772,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u91 Z1384 91),Z6879,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u63 Z2404 63),Z3611⟩,⟨⟨(R Z623 u5 5),Z6092,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z7252 u28 28),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u99 Z2658 99),Z3868⟩,⟨⟨(R u65 Z854 65),Z6356,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1929,Z7618,Z1929,Z1929⟩,(R u121 Z2956 121),Z4930⟩,⟨⟨Z1118,(R Z6622 u98 98),Z1118,Z1118⟩,Z2154,Z3351,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5605 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1158 71),(R Z6733 u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2256,Z3417⟩,⟨⟨(R u7 Z342 7),Z5956,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1487,(R (R Z6936 u28 28) u80 80),Z1487,Z1487⟩,Z2485,Z3708⟩,⟨⟨Z663,Z6164,Z663,Z663⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R Z7480 u80 80),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,(R (R Z2718 u84 84) u120 120),(R (R (R (R Z4748 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u91 Z961 91),(R Z6418 u98 98),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u71 Z2012 71),Z7731,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3105,(R (R Z5009 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5669 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1210,Z6804,Z1210,Z1210⟩,Z2306,Z3471⟩,⟨⟨(R u65 Z421 65),Z5996,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1580 91),(R Z7069 u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2548 121),Z3760⟩,⟨⟨(R u7 Z716 7),Z6240,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 Z1851 99),(R Z7525 u28 28),(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u62 Z2789 62),(R (R Z4839 u12 12) u76 76)⟩,⟨⟨(R u53 Z1027 53),Z6492,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2058,(R Z7765 u28 28),Z2058,Z2058⟩,(R u126 Z3195 126),Z5045⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5730,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z6846 u28 28),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R u62 Z2354 62),Z3550⟩,⟨⟨(R Z491 u90 90),Z6040,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1641,(R Z7132 u28 28),Z1641,Z1641⟩,Z2620,Z3830⟩,⟨⟨Z782,(R (R Z6312 u28 28) u80 80),Z782,Z782⟩,⟨Z1899,Z7583,Z1899,Z1899⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4877 u12 12) u76 76)⟩,⟨⟨Z1088,(R Z6560 u28 28),Z1088,Z1088⟩,(R u121 Z2115 121),(R u126 Z3303 126),Z5269⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5786 u56 56) u120 120),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u91 Z1390 91),Z6885,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2429,Z3619⟩,⟨⟨Z631,Z6104,Z631,Z631⟩,⟨Z1718,(R Z7343 u28 28),Z1718,Z1718⟩,Z2668,Z3876⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z6364 u28 28),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1960,Z7630,Z1960,Z1960⟩,(R u121 Z2960 121),Z4935⟩,⟨⟨Z1124,Z6668,Z1124,Z1124⟩,Z2166,Z3359,Z5513⟩⟩⟩,⟨⟨⟨⟨Z35,Z5630,Z35,Z35⟩,⟨(R u71 Z1167 71),(R Z6738 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2280,Z3425⟩,⟨⟨(R u71 Z363 71),Z5968,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1497,(R Z6961 u28 28),Z1497,Z1497⟩,(R (R Z2502 u80 80) u110 110),Z3716⟩,⟨⟨Z686,Z6180,Z686,Z686⟩,⟨Z1829,Z7496,Z1829,Z1829⟩,(R u53 Z2731 53),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R u20 Z974 20),Z6440,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2019 71),(R (R Z7743 u28 28) u98 98),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3115,Z5016⟩⟩,⟨⟨⟨(R Z87 u98 98),Z5688,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6814,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R Z2318 u61 61),Z3501⟩,⟨⟨(R u65 Z428 65),Z6010,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1590 91),Z7082,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2579,Z3776⟩,⟨⟨(R u7 Z723 7),(R Z6256 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1861,(R Z7529 u28 28),Z1861,Z1861⟩,(R u126 Z2816 126),(R (R Z4847 u12 12) u76 76)⟩,⟨⟨Z1051,Z6512,Z1051,Z1051⟩,⟨Z2071,(R Z7808 u98 98),Z2071,Z2071⟩,(R u126 Z3201 126),(R (R Z5232 u56 56) u120 120)⟩⟩,⟨⟨⟨Z289,(R (R Z5744 u56 56) u120 120),Z289,Z289⟩,⟨(R u91 Z1369 91),(R Z6860 u98 98),(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u62 Z2362 62),Z3568⟩,⟨⟨(R u91 Z531 91),Z6052,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1654,Z7164,Z1654,Z1654⟩,Z2643,Z3858⟩,⟨⟨(R u1 Z823 1),(R Z6332 u80 80),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z7589 u28 28) u98 98),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R (R Z4886 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1103,(R Z6572 u98 98),Z1103,Z1103⟩,(R u121 Z2128 121),Z3319,Z5285⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5823,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1427 91),Z6889,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R (R Z2450 u107 107) u127 127),Z3641⟩,⟨⟨Z641,Z6114,Z641,Z641⟩,⟨Z1726,(R Z7375 u98 98),Z1726,Z1726⟩,Z2680,Z3880⟩,⟨⟨Z897,Z6384,Z897,Z897⟩,⟨(R Z1974 u110 110),(R Z7647 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z2964 121),Z4972⟩,⟨⟨Z1128,Z6680,Z1128,Z1128⟩,(R (R Z2188 u98 98) u110 110),Z3376,(R (R Z5539 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5569 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1139 7),Z6694,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u43 Z2243 43),Z3385⟩,⟨⟨(R u7 Z335 7),Z5841,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1461,Z6895,Z1461,Z1461⟩,Z2459,Z3670⟩,⟨⟨(R Z650 u69 69),Z6134,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1736,(R Z7409 u80 80),Z1736,Z1736⟩,Z2695,Z3885⟩,⟨⟨(R Z915 u90 90),Z6400,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1986 7),(R Z7693 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 (R u91 Z3048 91) 121),Z4983⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5653,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1175 71),Z6774,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2291 u76 76) u107 107),Z3443⟩,⟨⟨(R Z386 u80 80),Z5980,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u126 Z1536 126),Z6988,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u57 Z2509 57),Z3735⟩,⟨⟨(R Z703 u110 110),Z6200,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1834,Z7508,Z1834,Z1834⟩,(R (R u53 Z2741 53) u61 61),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R u20 Z983 20),Z6450,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2041,(R Z7755 u28 28),Z2041,Z2041⟩,Z3120,Z5031⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z5710,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6835,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,Z2336,Z3521⟩,⟨⟨(R Z462 u12 12),Z6022,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7096,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2586 u58 58),Z3784⟩,⟨⟨(R u71 Z748 71),Z6288,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1871,Z7557,Z1871,Z1871⟩,(R u63 (R u53 Z2839 53) 63),(R (R (R (R Z4856 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R (R Z1073 u69 69) u117 117),Z6526,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R Z2080 u120 120),Z7835,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 (R Z3210 u110 110) 126),(R (R Z5244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5766,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z1376 91),Z6875,(R u91 Z1376 91),(R u91 Z1376 91)⟩,Z2370,Z3596⟩,⟨⟨Z618,Z6068,Z618,Z618⟩,⟨Z1659,Z7169,Z1659,Z1659⟩,(R u99 Z2651 99),Z3863⟩,⟨⟨(R u65 Z849 65),(R Z6348 u80 80),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1926,(R Z7595 u28 28),Z1926,Z1926⟩,(R u121 Z2953 121),Z4926⟩,⟨⟨Z1114,Z6596,Z1114,Z1114⟩,Z2147,Z3326,(R (R Z5295 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5587,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1146 7),Z6712,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u43 Z2248 43),Z3412⟩,⟨⟨(R u7 Z339 7),(R (R Z5860 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6899,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2475 u64 64),Z3692⟩,⟨⟨Z654,Z6154,Z654,Z654⟩,⟨(R u99 Z1803 99),(R (R Z7449 u28 28) u80 80),(R u99 Z1803 99),(R u99 Z1803 99)⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R (R Z943 u3 3) u27 27),(R Z6410 u28 28),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R u7 Z1997 7),Z7724,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z5004⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5664,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1187 20),(R Z6796 u28 28),(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2295,Z3452⟩,⟨⟨(R u1 Z398 1),Z5988,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,(R Z7012 u98 98),Z1553,Z1553⟩,(R u121 Z2541 121),Z3742⟩,⟨⟨(R u7 Z710 7),Z6226,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1838,Z7519,Z1838,Z1838⟩,(R u62 (R u53 Z2777 53) 62),(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R (R u20 Z995 20) u28 28),Z6472,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R Z2055 u56 56),(R Z7761 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z5039 u56 56) u120 120)⟩⟩,⟨⟨⟨Z267,Z5725,Z267,Z267⟩,⟨(R u121 Z1279 121),(R Z6843 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2345 u110 110),Z3531⟩,⟨⟨(R Z488 u76 76),Z6030,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1634,Z7123,Z1634,Z1634⟩,(R Z2611 u98 98),Z3803⟩,⟨⟨Z774,(R Z6300 u80 80),Z774,Z774⟩,⟨(R u53 Z1885 53),(R Z7568 u28 28),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R (R Z2874 u117 117) u120 120),(R (R (R (R Z4865 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1077,(R Z6548 u28 28),Z1077,Z1077⟩,(R u57 (R u43 Z2086 43) 57),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z5262⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5776 u56 56) u120 120),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z1386 91),Z6881,(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R u63 (R u43 Z2407 43) 63),Z3613⟩,⟨⟨(R Z625 u5 5),Z6094,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z7297 u28 28) u80 80),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u99 Z2659 99),Z3873⟩,⟨⟨(R u65 Z856 65),Z6358,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,Z7623,Z1931,Z1931⟩,(R u121 Z2957 121),Z4931⟩,⟨⟨Z1119,(R Z6628 u98 98),Z1119,Z1119⟩,(R Z2157 u58 58),Z3352,(R (R Z5304 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5614 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1161 71),Z6734,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2259,Z3420⟩,⟨⟨(R u7 Z343 7),Z5958,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1490,(R Z6949 u28 28),Z1490,Z1490⟩,Z2486,Z3710⟩,⟨⟨(R Z675 u30 30),Z6168,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R Z7486 u80 80),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,(R u53 Z2722 53),(R (R Z4770 u12 12) u76 76)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6428,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2013 71),(R Z7736 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3106,Z5010⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5670,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1222,Z6807,Z1222,Z1222⟩,Z2310,Z3472⟩,⟨⟨(R u65 Z422 65),(R Z5998 u98 98),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1582,(R Z7071 u80 80),Z1582,Z1582⟩,(R Z2556 u117 117),Z3762⟩,⟨⟨(R u7 Z719 7),Z6244,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 Z1852 99),(R Z7526 u28 28),(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u62 Z2790 62),(R (R Z4842 u12 12) u76 76)⟩,⟨⟨(R u53 Z1032 53),(R Z6496 u28 28),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2061,(R Z7768 u28 28),Z2061,Z2061⟩,(R u126 Z3197 126),(R (R Z5048 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R Z5735 u56 56) u120 120),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z6857 u98 98),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R u62 Z2356 62),Z3563⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z6044 u80 80),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1643,(R Z7147 u98 98),Z1643,Z1643⟩,(R (R Z2634 u35 35) u59 59),Z3833⟩,⟨⟨(R Z783 u12 12),(R Z6316 u80 80),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1902,Z7584,Z1902,Z1902⟩,(R u57 Z2945 57),(R (R (R (R Z4880 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R Z1098 u30 30),(R Z6562 u28 28),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u121 Z2117 121),(R u126 Z3306 126),Z5271⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5817,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1391 91),(R Z6886 u80 80),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2431,Z3620⟩,⟨⟨Z632,Z6108,Z632,Z632⟩,⟨Z1720,(R (R Z7354 u28 28) u98 98),Z1720,Z1720⟩,(R u20 Z2670 20),Z3877⟩,⟨⟨(R u20 Z877 20),Z6366,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1966,Z7631,Z1966,Z1966⟩,(R u121 Z2961 121),Z4966⟩,⟨⟨Z1125,Z6672,Z1125,Z1125⟩,(R (R Z2183 u98 98) u110 110),Z3372,(R (R Z5518 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5635 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1169 71),Z6743,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2282,Z3427⟩,⟨⟨(R u71 Z364 71),(R Z5972 u80 80),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1498,Z6966,Z1498,Z1498⟩,(R (R Z2503 u80 80) u110 110),Z3719⟩,⟨⟨Z695,Z6184,Z695,Z695⟩,⟨Z1830,Z7497,Z1830,Z1830⟩,(R u53 Z2732 53),(R (R Z4776 u12 12) u76 76)⟩,⟨⟨(R u20 Z976 20),Z6442,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z7744 u28 28) u98 98),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3116,(R (R Z5018 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z5695 u56 56) u120 120),Z141,Z141⟩,⟨(R (R Z1233 u84 84) u120 120),Z6816,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R Z2319 u61 61),Z3503⟩,⟨⟨(R u65 Z430 65),Z6012,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1591 91),Z7084,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2581 u58 58),Z3778⟩,⟨⟨(R u7 Z725 7),Z6260,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1862,(R Z7530 u28 28),Z1862,Z1862⟩,(R u126 Z2818 126),(R (R Z4849 u12 12) u76 76)⟩,⟨⟨Z1054,Z6514,Z1054,Z1054⟩,⟨Z2074,(R Z7809 u98 98),Z2074,Z2074⟩,(R u126 Z3203 126),Z5233⟩⟩,⟨⟨⟨Z290,(R (R Z5750 u56 56) u120 120),Z290,Z290⟩,⟨(R u91 Z1372 91),(R Z6861 u98 98),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u62 Z2364 62),Z3569⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z6056,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R Z1655 u80 80),Z7165,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u99 Z2645 99),Z3859⟩,⟨⟨(R u65 Z840 65),(R Z6334 u80 80),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z7591 u28 28),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R u121 Z2949 121),(R (R (R (R Z4891 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1105,Z6580,Z1105,Z1105⟩,(R Z2131 u107 107),Z3320,Z5286⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5825 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6890,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R Z2451 u127 127),Z3661⟩,⟨⟨Z644,Z6120,Z644,Z644⟩,⟨Z1729,Z7390,Z1729,Z1729⟩,(R u20 Z2681 20),Z3881⟩,⟨⟨Z909,Z6386,Z909,Z909⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z7648 u28 28),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,(R u126 (R u121 Z2992 121) 126),Z4974⟩,⟨⟨Z1129,Z6682,Z1129,Z1129⟩,(R u43 Z2196 43),Z3378,Z5544⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5574 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1141 7),Z6700,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u43 Z2244 43),Z3386⟩,⟨⟨(R u7 Z336 7),(R (R Z5844 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1464,Z6896,Z1464,Z1464⟩,Z2461,Z3689⟩,⟨⟨(R Z651 u69 69),Z6136,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1738,(R (R Z7413 u28 28) u80 80),Z1738,Z1738⟩,Z2700,Z3886⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6404,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R Z7694 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 (R u91 Z3059 91) 121),(R (R Z4988 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5656,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1182,Z6777,Z1182,Z1182⟩,(R (R Z2292 u76 76) u107 107),Z3445⟩,⟨⟨Z387,Z5982,Z387,Z387⟩,⟨(R u126 Z1541 126),(R (R Z6993 u28 28) u98 98),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 (R u53 Z2512 53) 57),Z3737⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z6212,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1835,(R Z7512 u28 28),Z1835,Z1835⟩,(R (R u53 Z2743 53) u61 61),(R (R Z4819 u12 12) u76 76)⟩,⟨⟨(R u20 Z986 20),Z6452,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2052,(R Z7757 u28 28),Z2052,Z2052⟩,Z3121,(R (R Z5033 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z5712,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6837,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2339,Z3524⟩,⟨⟨Z473,Z6024,Z473,Z473⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7097 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2607 u98 98),Z3786⟩,⟨⟨(R u71 Z749 71),Z6292,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u53 Z1874 53),Z7558,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u63 Z2842 63),(R (R Z4860 u12 12) u76 76)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z6528,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z2081 u120 120),Z7844,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u63 Z3231 63),Z5258⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5768,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z1378 91),Z6876,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2401,Z3606⟩,⟨⟨(R Z620 u5 5),Z6080,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u1 Z1666 1),Z7213,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u99 Z2655 99),Z3864⟩,⟨⟨(R u65 Z851 65),Z6350,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1927,(R Z7596 u28 28),Z1927,Z1927⟩,(R u121 Z2954 121),Z4927⟩,⟨⟨Z1115,Z6600,Z1115,Z1115⟩,Z2149,Z3328,Z5296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5598,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1148 7),Z6713,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u43 Z2250 43),Z3413⟩,⟨⟨(R u7 Z340 7),(R (R Z5866 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1484,Z6900,Z1484,Z1484⟩,(R Z2477 u64 64),Z3696⟩,⟨⟨Z656,Z6160,Z656,Z656⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R Z7450 u28 28) u80 80),(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R u91 Z954 91),(R Z6412 u28 28),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u71 Z2007 71),Z7725,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z5005⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5665,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1193 20),Z6801,(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2297,Z3469⟩,⟨⟨(R u65 Z415 65),(R Z5990 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u63 Z1557 63),(R Z7058 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u121 Z2542 121),Z3756⟩,⟨⟨(R u7 Z713 7),Z6232,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u99 Z1849 99),Z7520,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R u62 (R u53 Z2780 53) 62),(R (R (R (R Z4835 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z6476,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z2056 u56 56),(R Z7763 u28 28),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u62 Z3191 62),Z5040⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5727,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u121 Z1280 121),(R Z6844 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2346 u110 110),Z3534⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6032,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1637,Z7124,Z1637,Z1637⟩,(R Z2612 u98 98),Z3806⟩,⟨⟨(R Z779 u12 12),(R Z6304 u80 80),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u53 Z1888 53),Z7573,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨Z1079,(R Z6552 u28 28),Z1079,Z1079⟩,(R u57 Z2089 57),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z5265 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5777,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1388 91),Z6882,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u63 (R u43 Z2413 43) 63),Z3615⟩,⟨⟨Z628,Z6100,Z628,Z628⟩,⟨(R u65 Z1703 65),Z7315,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2661,Z3874⟩,⟨⟨Z859,Z6360,Z859,Z859⟩,⟨Z1937,Z7624,Z1937,Z1937⟩,(R u121 Z2958 121),Z4932⟩,⟨⟨Z1121,Z6656,Z1121,Z1121⟩,(R Z2159 u58 58),Z3353,(R (R Z5310 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5625,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1163 71),Z6735,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2268 u12 12),Z3422⟩,⟨⟨(R u7 Z344 7),Z5960,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1495,Z6955,Z1495,Z1495⟩,Z2497,Z3713⟩,⟨⟨Z683,Z6172,Z683,Z683⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),Z7490,(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,(R u53 Z2723 53),(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R u20 Z971 20),Z6430,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z7737 u28 28),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3107,Z5013⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5680,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1229 u84 84),(R Z6808 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2313,Z3475⟩,⟨⟨(R u65 Z424 65),(R Z6000 u98 98),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1584 91),(R (R Z7072 u28 28) u80 80),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2560,Z3763⟩,⟨⟨(R u7 Z720 7),Z6248,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 Z1853 99),(R Z7527 u28 28),(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u62 Z2792 62),(R (R Z4843 u12 12) u76 76)⟩,⟨⟨(R u53 Z1038 53),Z6500,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2067,(R Z7803 u98 98),Z2067,Z2067⟩,(R u126 Z3199 126),Z5222⟩⟩,⟨⟨⟨Z287,Z5736,Z287,Z287⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6858 u98 98),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u62 Z2358 62),Z3564⟩,⟨⟨Z493,Z6048,Z493,Z493⟩,⟨Z1650,Z7158,Z1650,Z1650⟩,Z2640,Z3835⟩,⟨⟨Z811,(R Z6328 u80 80),Z811,Z811⟩,⟨Z1908,Z7586,Z1908,Z1908⟩,(R u57 Z2946 57),(R (R Z4881 u12 12) u76 76)⟩,⟨⟨(R Z1101 u30 30),(R Z6564 u28 28),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u121 Z2119 121),(R (R Z3315 u120 120) u127 127),Z5272⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5820 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1392 91),Z6887,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R (R Z2448 u107 107) u127 127),Z3633⟩,⟨⟨Z635,(R Z6110 u80 80),Z635,Z635⟩,⟨Z1723,(R Z7357 u28 28),Z1723,Z1723⟩,Z2674,Z3878⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z6368,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R (R Z1971 u98 98) u110 110),(R Z7633 u28 28),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,(R u121 Z2962 121),Z4968⟩,⟨⟨Z1126,Z6674,Z1126,Z1126⟩,(R Z2186 u98 98),Z3373,Z5534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5640 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1171 71),Z6744,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2285,Z3428⟩,⟨⟨(R u71 Z366 71),Z5974,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1499,(R Z6972 u28 28),Z1499,Z1499⟩,(R (R Z2504 u80 80) u110 110),Z3722⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z6188,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1831,Z7499,Z1831,Z1831⟩,(R u53 Z2735 53),(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R u20 Z977 20),Z6444,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z7745 u28 28) u98 98),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3117,Z5019⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z5699 u56 56) u120 120),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6824,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R Z2320 u61 61),Z3505⟩,⟨⟨(R u65 Z431 65),Z6014,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1603 u127 127),Z7090,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R Z2582 u58 58),Z3780⟩,⟨⟨(R u71 Z742 71),Z6272,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1863,Z7534,Z1863,Z1863⟩,(R (R Z2821 u117 117) u120 120),(R (R Z4851 u12 12) u76 76)⟩,⟨⟨Z1060,Z6516,Z1060,Z1060⟩,⟨(R Z2077 u120 120),(R Z7810 u98 98),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u126 Z3204 126),Z5236⟩⟩,⟨⟨⟨Z291,Z5761,Z291,Z291⟩,⟨(R u91 Z1373 91),Z6869,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u62 Z2365 62),Z3570⟩,⟨⟨Z599,Z6058,Z599,Z599⟩,⟨(R Z1656 u80 80),Z7166,(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2646,Z3860⟩,⟨⟨(R u65 Z843 65),(R Z6338 u80 80),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z7592 u28 28),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u121 Z2950 121),(R (R (R (R Z4895 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1106,Z6584,Z1106,Z1106⟩,Z2136,Z3321,(R (R Z5289 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5829 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1447,(R Z6891 u28 28),Z1447,Z1447⟩,(R (R Z2452 u107 107) u127 127),Z3663⟩,⟨⟨(R Z646 u69 69),Z6124,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1732,Z7396,Z1732,Z1732⟩,(R u20 Z2682 20),Z3882⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6388,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1976 u98 98) u110 110),(R Z7650 u28 28),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4976 u56 56) u120 120)⟩,⟨⟨(R u7 Z1132 7),Z6684,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R u43 (R Z2210 u35 35) 43) u59 59),Z3380,(R (R Z5548 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28800 ok28800)
