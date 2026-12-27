import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s33282 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359103) (lf 90117) (lf 90117)) (node (lf 95668720124038) (lf 11543429164) (lf 95668720124038) (lf 95668720124038)) (node (lf 7449862223) (lf 14630764634) (lf 7449862223) (lf 7449862223)) (node (lf 1007715) (lf 1044936278015803404) (lf 1007715) (lf 1007715))) (node (node (lf 81000834017446539126980612) (lf 5771804683) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 1117018059967332404) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151174) (lf 134701180551200) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007277) (lf 8191102050933888303130) (lf 2007277) (lf 2007277))) (node (node (lf 10182836931262867980292) (lf 704523) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953559227) (lf 102260353368122) (lf 12953559227) (lf 12953559227)) (node (lf 105785658228184424664121374) (lf 1103500668712976446) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359011) (lf 8191264186018032074788) (lf 3359011) (lf 3359011))) (node (node (lf 846763051944411276) (lf 8412580074508629049372) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14295802051) (lf 14630469708) (lf 14295802051) (lf 14295802051)) (node (lf 108203214782563847118798886) (lf 972874282441244680) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260753) (lf 999910180299456586) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1335431) (lf 10470088732) (lf 1335431) (lf 1335431)) (node (lf 1333122666856742920) (lf 125351036895284) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 15101206735) (lf 15436071014) (lf 15101206735) (lf 15101206735)) (node (lf 1728691) (lf 828753600833699860) (lf 1728691) (lf 1728691))) (node (node (lf 1302673) (lf 102263641784378) (lf 1302673) (lf 1302673)) (node (lf 4362477615) (lf 105558217064502) (lf 4362477615) (lf 4362477615)) (node (lf 1777877) (lf 134702523777060) (lf 1777877) (lf 1777877)) (node (lf 3162371) (lf 792724797103849504) (lf 3162371) (lf 3162371))) (node (node (lf 10256777044239291965446) (lf 1117015861950873696) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 96114251527134608588390430) (lf 9150593969139103825978) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12986944728738600517664) (lf 1103509466953613406) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3506477) (lf 999900283486847014) (lf 3506477) (lf 3506477))) (node (node (lf 6375858207) (lf 123155772080156) (lf 6375858207) (lf 6375858207)) (node (lf 15503843527) (lf 1035944469373567060) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266394278) (lf 999917870841004040) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440987) (lf 7969930293024530235454) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483200005) (lf 9060139060) (lf 2483200005) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 12885426228) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1744981) (lf 134703328296968) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 6494001593950499291158) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 1116998269764829248) (lf 3288473613) (lf 3288473613)) (node (lf 3691405347) (lf 1008922871206674486) (lf 3691405347) (lf 3691405347)) (node (lf 122610245066907) (lf 101166210834470) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 972888576092618784) (lf 3195149) (lf 3195149))) (node (node (lf 50031738740763) (lf 1106046) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389105) (lf 954868679890862144) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 747678904554258440) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 8781650069469870669862) (lf 3440955) (lf 3440955))) (node (node (lf 3422871587) (lf 94566456131628) (lf 3422871587) (lf 3422871587)) (node (lf 127557846040774) (lf 126458065109076) (lf 127557846040774) (lf 127557846040774)) (node (lf 16040960203) (lf 8191020978444014092300) (lf 16040960203) (lf 16040960203)) (node (lf 3408231) (lf 8781695136252470034526) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1368199) (lf 123154631229492) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 116556688949300) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510330671253) (lf 1103475377126588436) (lf 121510330671253) (lf 121510330671253)) (node (lf 136904835801273) (lf 8191210135125922136086) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1812127763) (lf 116554004594699) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503480342) (lf 15301640246) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241820701) (lf 1103490772168654896) (lf 6241820701) (lf 6241820701)) (node (lf 3293463) (lf 7305703376888051138596) (lf 3293463) (lf 3293463))) (node (node (lf 8043618172539877081226) (lf 1116978477548339228) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5570617411) (lf 12885934144) (lf 5570617411) (lf 5570617411)) (node (lf 107598678076771388835266596) (lf 792723697592205320) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211591) (lf 8191327243009885143088) (lf 3211591) (lf 3211591))) (node (node (lf 6778363941) (lf 954857684640301100) (lf 6778363941) (lf 6778363941)) (node (lf 44535388872717) (lf 1117018059967332438) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941677) (lf 855760899175350284) (lf 1941677) (lf 1941677)) (lf 3375481)))) (node (node (node (node (lf 286731) (lf 3473791) (lf 286731) (lf 286731)) (node (lf 1035923583015338118) (lf 123156845821996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040730831) (lf 9150612004428334268512) (lf 16040730831) (lf 16040730831)) (node (lf 811059) (lf 6051225691885624573972) (lf 811059) (lf 811059))) (node (node (lf 6346382602072256233604) (lf 123151745204235) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 16643981364) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882133) (lf 134702925594656) (lf 66526426882133) (lf 66526426882133)) (node (lf 1941693) (lf 7231979445490303877146) (lf 1941693) (lf 1941693))) (node (node (lf 117108525670547) (lf 1008926172627337306) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559197) (lf 12482871354) (lf 12953559197) (lf 12953559197)) (node (lf 1008928926708908190) (lf 1103509465208782916) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309863) (lf 828755801064947750) (lf 3309863) (lf 3309863))) (node (node (lf 8117414155484147122316) (lf 1008892084881031196) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14295801989) (lf 15033172044) (lf 14295801989) (lf 14295801989)) (node (lf 128108608643239) (lf 114361557975048) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424597) (lf 1044949475108126800) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597579) (lf 85770967695388) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 864793387331960884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839167571) (lf 134701181263908) (lf 5839167571) (lf 5839167571)) (node (lf 958565) (lf 8191246162823429537812) (lf 958565) (lf 958565))) (node (node (lf 1433739) (lf 12482723851) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 1026926274868150326) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950553) (lf 1103490771363348516) (lf 16711950553) (lf 16711950553)) (node (lf 3285391) (lf 999890383049900064) (lf 3285391) (lf 3285391))) (node (node (lf 12416376981) (lf 15301927012) (lf 12416376981) (lf 12416376981)) (node (lf 105565935583406) (lf 1026922978078392378) (lf 105565935583406) (lf 105565935583406)) (node (lf 9445746397716005191888) (lf 76967961526280) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3391797) (lf 7969849215037097885734) (lf 3391797) (lf 3391797))) (node (node (lf 12819095703) (lf 126454307012636) (lf 12819095703) (lf 12819095703)) (node (lf 15637995717) (lf 8265123246295321624660) (lf 15637995717) (lf 15637995717)) (node (lf 9076870067985174806694) (lf 666609712812425228) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 8560289153779092930622) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 105557411659787) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 123151745384500) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133264076821) (lf 134705073340424) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986667575) (lf 828759098526138390) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957257) (lf 116557561364556) (lf 5435957257) (lf 5435957257)) (node (lf 102266595197074) (lf 1117009263874179126) (lf 102266595197074) (lf 102266595197074)) (node (lf 999920078253867162) (lf 1103500667102363686) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162383) (lf 828753601907441700) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897477251082) (lf 774704901304713244) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 141300197695665) (lf 954868682575216704) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859779) (lf 747680004065902600) (lf 1859779) (lf 1859779)) (node (lf 3309887) (lf 855785096081817648) (lf 3309887) (lf 3309887))) (node (node (lf 11476967587) (lf 1116987273641377836) (lf 11476967587) (lf 11476967587)) (node (lf 12175202411205714526218) (lf 1117009264277127252) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040681643) (lf 6051225687487578062860) (lf 16040681643) (lf 16040681643)) (lf 3260783))) (node (node (node (lf 106507) (lf 425995) (lf 106507) (lf 106507)) (node (lf 8707709976289488486564) (lf 704564) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002017000365523092) (lf 1103509461987557396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445854496202495295672) (lf 8191291199919214952470) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12013707411) (lf 1026937269984591883) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 16643981366) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853149) (lf 1103512762401538096) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 8191147092427720228900) (lf 3277083) (lf 3277083))) (node (node (lf 15944730714125) (lf 85767007682588) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 1026937269984591948) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132901) (lf 972867685371379720) (lf 130307766132901) (lf 130307766132901)) (node (lf 3342663) (lf 936853188446388286) (lf 3342663) (lf 3342663))) (node (node (lf 125905692565637) (lf 11543347244) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344827939107644646129676) (lf 16643981398) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826438291503) (lf 7453223273088327909388) (lf 69826438291503) (lf 69826438291503)) (lf 3473785)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523915) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288653833) (lf 1026915281496997932) (lf 3288653833) (lf 3288653833)) (node (lf 14966972615) (lf 136354475212896) (lf 14966972615) (lf 14966972615)) (node (lf 2007267) (lf 738671705165398036) (lf 2007267) (lf 2007267))) (node (node (lf 253969) (lf 442379) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 954865381221548086) (lf 11745452199) (lf 11745452199)) (node (lf 1549291054346977364) (lf 134704670638112) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 14093884496544902529118) (lf 747687700647411744) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 117108525670533) (lf 14630871130) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356244527) (lf 116560715481146) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610177917086) (lf 1103509465343000646) (lf 122610177917086) (lf 122610177917086)) (node (lf 3162411) (lf 7969786164642314584102) (lf 3162411) (lf 3162411))) (node (node (lf 2214846487) (lf 8412670146501176623132) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 15301640268) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 130854232637448) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408215) (lf 1071975470918910040) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7158066364012550996100) (lf 94563100622859) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 12482723892) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107619411) (lf 134700509380616) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 738672804677025814) (lf 2007269) (lf 2007269))) (node (node (lf 1695879) (lf 954868683179196480) (lf 1695879) (lf 1695879)) (node (lf 97318457409680) (lf 116553870311478) (lf 97318457409680) (lf 97318457409680)) (node (lf 104576584825608357357961290) (lf 999889285082234916) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3514795) (lf 111063023042592) (lf 3514795) (lf 3514795))) (node (node (lf 12349259924) (lf 125353386295396) (lf 12349259924) (lf 12349259924)) (node (lf 105015844126878) (lf 12483280954) (lf 105015844126878) (lf 105015844126878)) (node (lf 1153045214564909264) (lf 792710503452475400) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522869) (lf 8191237165519779430438) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293661) (lf 94561624293420) (lf 53330676293661) (lf 53330676293661)) (node (lf 14564335813) (lf 981901275455766612) (lf 14564335813) (lf 14564335813)) (node (lf 8121032807) (lf 6493920523659648335884) (lf 8121032807) (lf 8121032807)) (node (lf 3490145) (lf 8191327255104513048646) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221798021) (lf 116553870114827) (lf 13221798021) (lf 13221798021)) (node (lf 11068532857727317475340) (lf 136347495530548) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 102762974726246480931749908) (lf 134699569905676) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13872496543863466164312) (lf 8191147084731138834454) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11879456909) (lf 123151745384459) (lf 11879456909) (lf 11879456909)) (node (lf 11363716796102272647188) (lf 704566) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321755) (lf 1103489672254357546) (lf 6510321755) (lf 6510321755)) (node (lf 3293455) (lf 7674593222366639472676) (lf 3293455) (lf 3293455))) (node (node (lf 102814874558611) (lf 85765531271196) (lf 102814874558611) (lf 102814874558611)) (node (lf 1153027620231119024) (lf 123158187999296) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 59930162520101) (lf 999881586956746760) (lf 59930162520101) (lf 59930162520101)) (node (lf 3440961) (lf 972878686393663536) (lf 3440961) (lf 3440961))) (node (node (lf 12013854883) (lf 9150422824656682041388) (lf 12013854883) (lf 12013854883)) (node (lf 14698504387) (lf 1117012562409111638) (lf 14698504387) (lf 14698504387)) (node (lf 130857723052202) (lf 7010456379322219577356) (lf 130857723052202) (lf 130857723052202)) (lf 3482023))) (node (node (node (lf 1155211) (lf 8456142859) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488437388) (lf 14630469684) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 65427317923927) (lf 1103478675795738646) (lf 65427317923927) (lf 65427317923927)) (node (lf 1007725) (lf 747682203089240090) (lf 1007725) (lf 1007725))) (node (node (lf 14161207443) (lf 1117009264881107028) (lf 14161207443) (lf 14161207443)) (node (lf 11585104749883086422042) (lf 7822284280641524072506) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1826911) (lf 134704134553680) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 936849888569327652) (lf 3440925) (lf 3440925))) (node (node (lf 10478164982626875817996) (lf 10469425180) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14161633475) (lf 123151745466444) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 855775192826560520) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342667) (lf 891820490707484740) (lf 3342667) (lf 3342667))) (node (node (lf 125355399856260) (lf 8265096202707324796972) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465223) (lf 8486511200076538052698) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538181550126) (lf 7674593209172499939340) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 85767007469579) (lf 1335429) (lf 1335429)) (node (lf 7046832165) (lf 11543756844) (lf 7046832165) (lf 7046832165)) (node (lf 53331750395921) (lf 1035953267077333092) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023635) (lf 999880487445200916) (lf 2023635) (lf 2023635))) (node (node (lf 647215) (lf 864793387331960843) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 1035930175722176566) (lf 16040452263) (lf 16040452263)) (node (lf 15101272277) (lf 747687706351681572) (lf 15101272277) (lf 15101272277)) (node (lf 17249018081) (lf 891802890870751264) (lf 17249018081) (lf 17249018081))) (node (node (lf 47832446984211) (lf 1026943867054456843) (lf 47832446984211) (lf 47832446984211)) (node (lf 69823350956087) (lf 12482953274) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332689952801) (lf 1103512764549021776) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326251) (lf 891813892429758502) (lf 3326251) (lf 3326251))) (node (node (lf 4228112411) (lf 10469687324) (lf 4228112411) (lf 4228112411)) (node (lf 12027736550504854511622) (lf 1032268) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 135805726941383) (lf 909834881834975240) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277145) (lf 7969885257028256448574) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483101701) (lf 1008900880973791243) (lf 2483101701) (lf 2483101701)) (node (lf 12550774955) (lf 954868679756480564) (lf 12550774955) (lf 12550774955)) (node (lf 14295916691) (lf 134701583253512) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 6125057705276382412822) (lf 8121147495) (lf 8121147495))) (node (node (lf 7600842271574581133446) (lf 1008911876090232843) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691421747) (lf 125351037075510) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825607806998102042) (lf 1103475378334548006) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211529) (lf 972881979022753824) (lf 3211529) (lf 3211529))) (node (node (lf 14497022102) (lf 16643981319) (lf 14497022102) (lf 14497022102)) (node (lf 175926223028256) (lf 981890277923455040) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913024035) (lf 1044912086343319560) (lf 6913024035) (lf 6913024035)) (node (lf 3473719) (lf 8191291208715307974694) (lf 3473719) (lf 3473719))) (node (node (lf 1335331) (lf 94563771777068) (lf 1335331) (lf 1335331)) (node (lf 1044953874766020804) (lf 8486529211176512684116) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16712016103) (lf 7305577262904345001996) (lf 16712016103) (lf 16712016103)) (node (lf 3424613) (lf 8191327257303536304202) (lf 3424613) (lf 3424613)))) (node (node (node (lf 188423) (lf 119855827861556) (lf 188423) (lf 188423)) (node (lf 130304007577771) (lf 1026937269984591924) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510330785941) (lf 1103475376589717516) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303956299961) (lf 999900282413105174) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1204243) (lf 1105996) (lf 1204243) (lf 1204243)) (node (lf 11437260579116744491030) (lf 1035951066443415606) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510321749) (lf 1103509463463952426) (lf 6510321749) (lf 6510321749)) (node (lf 3227925) (lf 7010528450110397169700) (lf 3227925) (lf 3227925))) (node (node (lf 120409073868947) (lf 954848888547082268) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033730115) (lf 1026926276613275712) (lf 5033730115) (lf 5033730115)) (node (lf 59930162274341) (lf 91262015504392) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195205) (lf 7969849220534656024624) (lf 3195205) (lf 3195205))) (node (node (lf 8338730055520019054755) (lf 8043645201829859950636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 1117015860944044118) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 8781343810401557757964) (lf 7315693645) (lf 7315693645)) (lf 3473779))) (node (node (node (lf 1155085) (lf 5100716043) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 15033172020) (lf 4228259887) (lf 4228259887)) (node (lf 52232641470487) (lf 1103509462121775126) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105589) (lf 6272631660065350516762) (lf 2105589) (lf 2105589))) (node (node (lf 1220629) (lf 123154362794070) (lf 1220629) (lf 1220629)) (node (lf 855787295844221098) (lf 8486367067296275890234) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825498701903) (lf 134706147819630) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211553) (lf 1071957877390688292) (lf 3211553) (lf 3211553))) (node (node (lf 103914386186389) (lf 8412553052910864777244) (lf 103914386186389) (lf 103914386186389)) (node (lf 55531042086981) (lf 136347495612492) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 1044926379994693640) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539277) (lf 972886383511928902) (lf 3539277) (lf 3539277))) (node (node (lf 3691372583) (lf 954857687458938924) (lf 3691372583) (lf 3691372583)) (node (lf 6375989323) (lf 1026940570264436826) (lf 6375989323) (lf 6375989323)) (node (lf 1007735) (lf 855785093665898508) (lf 1007735) (lf 1007735)) (lf 3441021))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 119858310889516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448523) (lf 1117012562812010586) (lf 14027448523) (lf 14027448523)) (node (lf 1007699) (lf 8191327223218675843084) (lf 1007699) (lf 1007699))) (node (node (lf 95117487743109) (lf 119855827861558) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228243495) (lf 125352782102580) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 134701314785312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007261) (lf 6494019610548032061466) (lf 2007261) (lf 2007261))) (node (node (lf 10182981046450943836164) (lf 136348502523990) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685107373) (lf 981886979388571706) (lf 12685107373) (lf 12685107373)) (node (lf 123710025195727) (lf 1103509464806129726) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211559) (lf 8191291207615796346916) (lf 3211559) (lf 3211559))) (node (node (lf 990878240020267148) (lf 105563585773596) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369543875) (lf 1117012562409111628) (lf 15369543875) (lf 15369543875)) (node (lf 108203214755541699262988326) (lf 1044931877552914440) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342673) (lf 1071967774337515594) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597575) (lf 10469212171) (lf 1597575) (lf 1597575)) (node (lf 1333122667527831560) (lf 442420) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 15101206673) (lf 16644030584) (lf 15101206673) (lf 15101206673)) (node (lf 1108019663920054450) (lf 8191102047635353419796) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1433745) (lf 102260353220619) (lf 1433745) (lf 1433745)) (node (lf 4362477613) (lf 954868679756480566) (lf 4362477613) (lf 4362477613)) (node (lf 16711885013) (lf 101166076616740) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 101166210138144) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546408279781031942) (lf 123154363039840) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691405487) (lf 1008908579568877626) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025212113) (lf 1103512766159634536) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522861) (lf 1044936279760633894) (lf 3522861) (lf 3522861))) (node (node (lf 10671579287) (lf 8486529180390187106332) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 14227783764) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8781695141208057757862) (lf 1071978764487606280) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490139) (lf 8191291221909447508030) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630683653) (lf 3624304651) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 105561572507700) (lf 1417261) (lf 1417261)) (node (lf 51132995625029) (lf 134703462531080) (lf 51132995625029) (lf 51132995625029)) (node (lf 8523800631) (lf 828753600967917590) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957261) (lf 105562176995392) (lf 5435957261) (lf 5435957261)) (node (lf 3691405331) (lf 1026937269984591926) (lf 3691405331) (lf 3691405331)) (node (lf 122610245001371) (lf 1103489671985922086) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 999910174259494944) (lf 3244301) (lf 3244301))) (node (node (lf 50031738707987) (lf 1032203) (lf 50031738707987) (lf 50031738707987)) (node (lf 141300197744825) (lf 8043735284817523802176) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892579) (lf 792714901499052040) (lf 1892579) (lf 1892579)) (node (lf 3506491) (lf 936849888971980842) (lf 3506491) (lf 3506491))) (node (node (lf 6644097059) (lf 94563100704812) (lf 6644097059) (lf 6644097059)) (node (lf 127557846040772) (lf 1035944470984310868) (lf 127557846040772) (lf 127557846040772)) (node (lf 15906463915) (lf 8559955859918876213260) (lf 15906463915) (lf 15906463915)) (lf 3424615))) (node (node (node (lf 1630343) (lf 125351036878859) (lf 1630343) (lf 1630343)) (node (lf 103915460010125) (lf 119852807929908) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834406084) (lf 1103478675661520916) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445854497302812360920) (lf 8560145016600784257046) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5570224147) (lf 981901276059746388) (lf 5570224147) (lf 5570224147)) (node (lf 16711688377) (lf 125352782102582) (lf 16711688377) (lf 16711688377)) (node (lf 6241755165) (lf 1103496269726875696) (lf 6241755165) (lf 6241755165)) (node (lf 3162395) (lf 7453277329477995986980) (lf 3162395) (lf 3162395))) (node (node (lf 1286173) (lf 85770363109404) (lf 1286173) (lf 1286173)) (node (lf 6644359235) (lf 1116998269160849472) (lf 6644359235) (lf 6644359235)) (node (lf 107598678076773038304034852) (lf 101166075904008) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3227975) (lf 8560262124484747264048) (lf 3227975) (lf 3227975))) (node (node (lf 6778429477) (lf 94563771973676) (lf 6778429477) (lf 6778429477)) (node (lf 59928820162573) (lf 125352782102614) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676909) (lf 909804095509102604) (lf 15906676909) (lf 15906676909)) (lf 3408249)))) (node (node (node (node (lf 548875) (lf 3506559) (lf 548875) (lf 548875)) (node (lf 3288653861) (lf 1008900882987483180) (lf 3288653861) (lf 3288653861)) (node (lf 13893198023) (lf 1026943868799320160) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 6125012668180596998164) (lf 679987) (lf 679987))) (node (node (lf 702640716170477700) (lf 125351036895243) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11879702695) (lf 1032244) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769431) (lf 134703328296992) (lf 66526963769431) (lf 66526963769431)) (node (lf 1810621) (lf 7969849208440028119066) (lf 1810621) (lf 1810621))) (node (node (lf 10537312389) (lf 1026940568519524363) (lf 10537312389) (lf 10537312389)) (node (lf 12684992669) (lf 1116994970222952506) (lf 12684992669) (lf 12684992669)) (node (lf 123160269373598) (lf 1103496271203270726) (lf 123160269373598) (lf 123160269373598)) (node (lf 3408169) (lf 828759099599880230) (lf 3408169) (lf 3408169))) (node (node (lf 990895282651824268) (lf 1026906483658948636) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 15369543813) (lf 1117015860944044108) (lf 15369543813) (lf 15369543813)) (node (lf 135805726957799) (lf 118759604551688) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490133) (lf 1071971072872398928) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335443) (lf 85770362912779) (lf 1335443) (lf 1335443)) (node (lf 10994466657705893576714) (lf 102259682132020) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6107603027) (lf 134699569741832) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 7674755343157132083220) (lf 958549) (lf 958549))) (node (node (lf 1695883) (lf 12483387450) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 1035933474257109046) (lf 106114751766673) (lf 106114751766673)) (node (lf 2040025) (lf 1103492970386636836) (lf 2040025) (lf 2040025)) (node (lf 3318163) (lf 101166881308704) (lf 3318163) (lf 3318163))) (node (node (lf 14563860629) (lf 15301640203) (lf 14563860629) (lf 14563860629)) (node (lf 105565935583390) (lf 126456320278586) (lf 105565935583390) (lf 105565935583390)) (node (lf 1013431976714764496) (lf 738667307118723080) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424565) (lf 8191210143922015158310) (lf 3424565) (lf 3424565))) (node (node (lf 14966579351) (lf 1035913684658733084) (lf 14966579351) (lf 14966579351)) (node (lf 14564335815) (lf 8412697198885266473044) (lf 14564335815) (lf 14564335815)) (node (lf 1908841) (lf 6051198665889813790732) (lf 1908841) (lf 1908841)) (node (lf 3375457) (lf 8781695118660283990078) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221601413) (lf 5100699659) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 125351037075508) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 134705744510984) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 7010555464011580047382) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288604689) (lf 9060401228) (lf 3288604689) (lf 3288604689)) (node (lf 1387137825643986964) (lf 116556688949302) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999920078253801626) (lf 1103509463195516966) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211535) (lf 7010510435711887654948) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897410068490) (lf 8412490002516081475612) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 869299194305118384) (lf 1008911876090413120) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1859747) (lf 792716001010696200) (lf 1859747) (lf 1859747)) (node (lf 3350935) (lf 891813893100847152) (lf 3350935) (lf 3350935))) (node (node (lf 12013838499) (lf 94566456148012) (lf 12013838499) (lf 12013838499)) (node (lf 12175256455500754599946) (lf 1026940568519524438) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15235375275) (lf 6125012663782550487052) (lf 15235375275) (lf 15235375275)) (lf 3285391))) (node (node (node (lf 221195) (lf 1138740) (lf 221195) (lf 221195)) (node (lf 8707655931444491223180) (lf 136347495612468) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002018649834291348) (lf 134700240994326) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1040507) (lf 8191327228716233981974) (lf 1040507) (lf 1040507))) (node (node (lf 14161191059) (lf 1035944471588290644) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909034) (lf 1032246) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305045) (lf 134702926594110) (lf 15101305045) (lf 15101305045)) (node (lf 3326235) (lf 8560081973902582349860) (lf 3326235) (lf 3326235))) (node (node (lf 18143888187405) (lf 954848888547098652) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 14227767372) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 1044925280483049480) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162443) (lf 972881985465417790) (lf 3162443) (lf 3162443))) (node (node (lf 94569074278532) (lf 94566456328236) (lf 94569074278532) (lf 94569074278532)) (node (lf 100344827939109294114897932) (lf 1032278) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648386740300070990) (lf 6272640659568023879692) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 3506553)))) (node (node (node (node (lf 1106053) (lf 85770967105564) (lf 1106053) (lf 1106053)) (node (lf 7046832167) (lf 126455380754476) (lf 7046832167) (lf 7046832167)) (node (lf 16040714439) (lf 15033417824) (lf 16040714439) (lf 16040714439)) (node (lf 2007251) (lf 747678904554356756) (lf 2007251) (lf 2007251))) (node (node (lf 385041) (lf 1138742) (lf 385041) (lf 385041)) (node (lf 12819226795) (lf 981886979388424246) (lf 12819226795) (lf 12819226795)) (node (lf 1549304248486510676) (lf 134705073340448) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 14093884496544902529086) (lf 792723697592205344) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 954848892909928580) (lf 1117012563415990362) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823350956091) (lf 954865384040333370) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 1103512763877933126) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 8560081975002093977638) (lf 3195179) (lf 3195179))) (node (node (lf 4228128799) (lf 116558702215196) (lf 4228128799) (lf 4228128799)) (node (lf 12027664488512300269574) (lf 125352782102604) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 135805324288167) (lf 972881979022753800) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490135) (lf 1044957171689521246) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1089541) (lf 954857688062918700) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 1116994970222805044) (lf 11745468587) (lf 11745468587)) (node (lf 5839151171) (lf 16441933832) (lf 5839151171) (lf 5839151171)) (node (lf 2007253) (lf 101165136347158) (lf 2007253) (lf 2007253))) (node (node (lf 1433759) (lf 954868679756480523) (lf 1433759) (lf 1433759)) (node (lf 105564995960976) (lf 5771984950) (lf 105564995960976) (lf 105564995960976)) (node (lf 104576584825608357357961242) (lf 1103503965503078436) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3547567) (lf 118759604551712) (lf 3547567) (lf 3547567))) (node (node (lf 14496743572) (lf 15436144742) (lf 14496743572) (lf 14496743572)) (node (lf 1581121) (lf 1116994970625966138) (lf 1581121) (lf 1581121)) (node (lf 1153045214430691536) (lf 882782497342062600) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3359031) (lf 7969885243834116915238) (lf 3359031) (lf 3359031))) (node (node (lf 10625612834976808796176) (lf 864785690750517292) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15638077637) (lf 8412724220483030745172) (lf 15638077637) (lf 15638077637)) (node (lf 8121032805) (lf 828743704692031500) (lf 8121032805) (lf 8121032805)) (node (lf 3514795) (lf 8560289158177139441734) (lf 3514795) (lf 3514795)))) (node (node (node (lf 882795696851353733) (lf 116557561364532) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11068532859376786243596) (lf 8456339508) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 102762974726248130400518164) (lf 1103472078054785036) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988264583272) (lf 855785094336987158) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14026940557) (lf 123154631229516) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461588500) (lf 136347495612470) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241869909) (lf 1103490771766001706) (lf 6241869909) (lf 6241869909)) (node (lf 3326223) (lf 7969741127546529169444) (lf 3326223) (lf 3326223))) (node (node (lf 120407060603027) (lf 837755296490618908) (lf 120407060603027) (lf 120407060603027)) (node (lf 1153027620096901296) (lf 1008911878103760960) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 55531981545509) (lf 84664543035400) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473729) (lf 999900284157935664) (lf 3473729) (lf 3473729))) (node (node (lf 15235080355) (lf 864785691555921964) (lf 15235080355) (lf 15235080355)) (node (lf 981897982089117834) (lf 1026943867054456918) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 129757540335786) (lf 7305604284502109274124) (lf 129757540335786) (lf 129757540335786)) (lf 3359091))) (node (node (node (lf 1269899) (lf 102263641554998) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 119855223881780) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 134702523662358) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007709) (lf 765696601867157530) (lf 1007709) (lf 1007709))) (node (node (lf 12013756563) (lf 116557293273172) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 8043645209526441345082) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034775) (lf 118759604838488) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490077) (lf 972878685588357156) (lf 3490077) (lf 3490077))) (node (node (lf 10478164980977407000588) (lf 1116978477548355612) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15235375299) (lf 125351037157452) (lf 15235375299) (lf 15235375299)) (node (lf 9003074085041038983332) (lf 891803990382395400) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391821) (lf 936856486981271620) (lf 3391821) (lf 3391821))) (node (node (lf 1026915284114751620) (lf 8412670155297269645356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 123159932829786) (lf 6376005711) (lf 6376005711)) (node (lf 16040911055) (lf 8560036924712169029644) (lf 16040911055) (lf 16040911055)) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 85771235721244) (lf 1597573) (lf 1597573)) (node (lf 7046733833) (lf 1116987274044571692) (lf 7046733833) (lf 7046733833)) (node (lf 12396644407632502292496) (lf 136354743648356) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023603) (lf 6125057704176870785044) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 102259682131979) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 12482723894) (lf 16040583343) (lf 16040583343)) (node (lf 136904298930389) (lf 792723702222815268) (lf 136904298930389) (lf 136904298930389)) (node (lf 17249018049) (lf 909817289648668704) (lf 17249018049) (lf 17249018049))) (node (node (lf 47832447049751) (lf 15033171975) (lf 47832447049751) (lf 47832447049751)) (node (lf 69823216705591) (lf 119859250413626) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332555735073) (lf 1103503968992739416) (lf 53332555735073) (lf 53332555735073)) (node (lf 3391789) (lf 909828290939273254) (lf 3391789) (lf 3391789))) (node (node (lf 6375596059) (lf 8412697168098940895260) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 136347898544204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 936856480001851400) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342681) (lf 8191246185913173721150) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4630585349) (lf 11543085067) (lf 4630585349) (lf 4630585349)) (node (lf 11745452195) (lf 1008911876090232884) (lf 11745452195) (lf 11745452195)) (node (lf 14698569923) (lf 134701985955848) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 6272631657866327261206) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 1008911878976176192) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 622646) (lf 3959857203) (lf 3959857203)) (node (lf 122610379350219) (lf 1103478676869480486) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227913) (lf 999903577189629984) (lf 3227913) (lf 3227913))) (node (node (lf 14497022100) (lf 16644104312) (lf 14497022100) (lf 14497022100)) (node (lf 175926222913568) (lf 1008911876090331200) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504023779) (lf 693635708220506120) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 8191327237512327004198) (lf 3522871) (lf 3522871))) (node (node (lf 2617548835) (lf 1008900880973856812) (lf 2617548835) (lf 2617548835)) (node (lf 118761216065732) (lf 125358553464916) (lf 118761216065732) (lf 118761216065732)) (node (lf 16712016101) (lf 7453151215494289850380) (lf 16712016101) (lf 16712016101)) (node (lf 3457381) (lf 8191327260602071187536) (lf 3457381) (lf 3457381)))) (node (node (node (lf 319495) (lf 119852807651339) (lf 319495) (lf 319495)) (node (lf 103915460059301) (lf 1035944469373550644) (lf 103915460059301) (lf 103915460059301)) (node (lf 117112149942421) (lf 1103478675124649996) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775456441) (lf 1071957876451164182) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1543675923) (lf 622603) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 15033172022) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321741) (lf 1103512761998884906) (lf 6510321741) (lf 6510321741)) (node (lf 3162391) (lf 828759099465662500) (lf 3162391) (lf 3162391))) (node (node (lf 6862900449933387776138) (lf 1008892084880834588) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5570601027) (lf 126456722931776) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076773038304280644) (lf 96760244731912) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227973) (lf 8560145030894435418160) (lf 3227973) (lf 3227973))) (node (node (lf 1351717) (lf 8265006130714777223212) (lf 1351717) (lf 1351717)) (node (lf 59928551710789) (lf 123153758814294) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315693613) (lf 738667307118886924) (lf 7315693613) (lf 7315693613)) (lf 3506547))) (node (node (node (lf 42334217805837) (lf 116557292929078) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 123153758814260) (lf 7449485359) (lf 7449485359)) (node (lf 47834326425623) (lf 134700509429786) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105581) (lf 6493992588950267789338) (lf 2105581) (lf 2105581))) (node (node (lf 46732801122323) (lf 125353386082390) (lf 46732801122323) (lf 46732801122323)) (node (lf 855787295844221082) (lf 105565599039546) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364451415) (lf 1103489673596534846) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244321) (lf 7969849213937586257956) (lf 3244321) (lf 3244321))) (node (node (lf 103914386186381) (lf 102265050841116) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042021381) (lf 8456421452) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731273252903) (lf 101166881308680) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 999907981276201030) (lf 3178833) (lf 3178833))) (node (node (lf 6912663591) (lf 1008900880974135340) (lf 6912663591) (lf 6912663591)) (node (lf 7449731147) (lf 126458467762266) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 891813890684928012) (lf 974947) (lf 974947)) (lf 3473789))))) (node (node (node (node (node (lf 548869) (lf 3408255) (lf 548869) (lf 548869)) (node (lf 126455045701766) (lf 8412724198492798189612) (lf 126455045701766) (lf 126455045701766)) (node (lf 14027448519) (lf 8486529217773582450784) (lf 14027448519) (lf 14027448519)) (node (lf 1007667) (lf 8781650055176219508748) (lf 1007667) (lf 1007667))) (node (node (lf 95118293082253) (lf 119852807667723) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 15435874356) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 134701985955872) (lf 1777753) (lf 1777753)) (node (lf 2007229) (lf 936849887898239002) (lf 2007229) (lf 2007229))) (node (node (lf 10537312403) (lf 9060728918) (lf 10537312403) (lf 10537312403)) (node (lf 12685107357) (lf 1008908577555447866) (lf 12685107357) (lf 12685107357)) (node (lf 123710025195679) (lf 1103496271069052996) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227943) (lf 8191327236412815376420) (lf 3227943) (lf 3227943))) (node (node (lf 990895282651873428) (lf 864776898818342940) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125908377182403) (lf 119855223881804) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777123) (lf 104465953177608) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375445) (lf 972891881070067792) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1204363) (lf 10470121500) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 136347495350324) (lf 1400875) (lf 1400875)) (node (lf 123159329751184) (lf 16442679304) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007157) (lf 936849887495585812) (lf 2007157) (lf 2007157))) (node (node (lf 1695889) (lf 1026922976333217803) (lf 1695889) (lf 1695889)) (node (lf 4362477585) (lf 105558888153142) (lf 4362477585) (lf 4362477585)) (node (lf 16711950553) (lf 1103486373316771876) (lf 16711950553) (lf 16711950553)) (node (lf 3195139) (lf 936839987327189024) (lf 3195139) (lf 3195139))) (node (node (lf 10671546515) (lf 123153758814219) (lf 10671546515) (lf 10671546515)) (node (lf 106115691405471) (lf 125356808634426) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025179345) (lf 666609712007053320) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309873) (lf 1071957877524906022) (lf 3309873) (lf 3309873))) (node (node (lf 12819095707) (lf 125354795368476) (lf 12819095707) (lf 12819095707)) (node (lf 14027382981) (lf 1117009263874195540) (lf 14027382981) (lf 14027382981)) (node (lf 9076843046387410583718) (lf 5534689831825006821388) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539291) (lf 8191327250706466537534) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630814725) (lf 102258474123275) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 116553870311476) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734814781461) (lf 134704133701640) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798679) (lf 7969741119849947774998) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731785) (lf 105561572507659) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 1035944469373550646) (lf 12550824099) (lf 12550824099)) (node (lf 120410684874907) (lf 1103490771497566246) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 6272640672762163413028) (lf 3293453) (lf 3293453))) (node (node (lf 85231410240267290920763402) (lf 136348502573176) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197744817) (lf 8265096213702441074752) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007363) (lf 999880487445102600) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 999900283755282474) (lf 3522875) (lf 3522875))) (node (node (lf 87650737709102135901454371) (lf 1026915279751790636) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1663051) (lf 136353669906516) (lf 1663051) (lf 1663051)) (node (lf 16040878283) (lf 8781316788803793485836) (lf 16040878283) (lf 16040878283)) (lf 3457383))) (node (node (node (lf 1188959098322862084) (lf 125353654517812) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 130303739076749) (lf 123151745466420) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406036) (lf 1103490770289606676) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445854497302812229816) (lf 8781505945485701529622) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10134659219) (lf 1008922873824018516) (lf 10134659219) (lf 10134659219)) (node (lf 16644571321) (lf 15435874358) (lf 16644571321) (lf 16644571321)) (node (lf 15101305051) (lf 1103500667773452336) (lf 15101305051) (lf 15101305051)) (node (lf 3195163) (lf 7674638258362913259556) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236565) (lf 837755296490635292) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 981901273039798348) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425509) (lf 855774093314916360) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260743) (lf 882809992917844030) (lf 3260743) (lf 3260743))) (node (node (lf 55528894341157) (lf 1008900880974053420) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132458639373) (lf 15435874390) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 6272631652368769122316) (lf 1957999) (lf 1957999)) (lf 3424633)))) (node (node (node (node (lf 286739) (lf 3539327) (lf 286739) (lf 286739)) (node (lf 2617548809) (lf 125355869110316) (lf 2617548809) (lf 2617548809)) (node (lf 14966972619) (lf 126458870415456) (lf 14966972619) (lf 14966972619)) (node (lf 111830139851395718072385586) (lf 6272586620770541846548) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 774698310208405636) (lf 126452897726518) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819243183) (lf 136347898544180) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769429) (lf 134703462531104) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153055660864929980) (lf 8191210137324945391642) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 14295474325) (lf 14630838362) (lf 14295474325) (lf 14295474325)) (node (lf 1564735) (lf 102263037722682) (lf 1564735) (lf 1564735)) (node (lf 1008928926708908190) (lf 1103500669249847366) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457321) (lf 7010555472807673069606) (lf 3457321) (lf 3457321))) (node (node (lf 1302559) (lf 10469605404) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 123153758814284) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777095) (lf 122058139484168) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539285) (lf 999917876880851032) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597587) (lf 94561490010123) (lf 1597587) (lf 1597587)) (node (lf 10994520702001000833034) (lf 954865381221548084) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 5704933443) (lf 134700106678280) (lf 5704933443) (lf 5704933443)) (node (lf 958517) (lf 693636808134836246) (lf 958517) (lf 958517))) (node (node (lf 1302663) (lf 102263642112058) (lf 1302663) (lf 1302663)) (node (lf 864788446912544912) (lf 12885426230) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794139) (lf 1103496268921569316) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 104465953177632) (lf 3350935) (lf 3350935))) (node (node (lf 14564139159) (lf 15301959780) (lf 14564139159) (lf 14564139159)) (node (lf 864796144299262110) (lf 1035930177333149754) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1153045214564942040) (lf 747674506507681800) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473717) (lf 8560145025396877279270) (lf 3473717) (lf 3473717))) (node (node (lf 14966841503) (lf 136349911810076) (lf 14966841503) (lf 14966841503)) (node (lf 15638077639) (lf 119860995244116) (lf 15638077639) (lf 15638077639)) (node (lf 66527500755045) (lf 6124985642184786214924) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408225) (lf 8781650085962545086532) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074183301) (lf 9328754740) (lf 11074183301) (lf 11074183301)) (node (lf 11068262641749675245580) (lf 126450682921012) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 102762974726248130400632900) (lf 134706147213320) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16645021926) (lf 7305703369191469744150) (lf 16645021926) (lf 16645021926))) (node (node (lf 5436088337) (lf 119852807847947) (lf 5436088337) (lf 5436088337)) (node (lf 1387172460461703204) (lf 123151745466422) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 990912328639266970) (lf 1103512761730449446) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244303) (lf 7231871364596804927524) (lf 3244303) (lf 3244303))) (node (node (lf 102815008792731) (lf 94568469331996) (lf 102815008792731) (lf 102815008792731)) (node (lf 1153027620231151800) (lf 12885606464) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 101165136265224) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 909828291610361904) (lf 3375425) (lf 3375425))) (node (node (lf 15235063971) (lf 837764093791649836) (lf 15235063971) (lf 15235063971)) (node (lf 13893198019) (lf 1035947767908483158) (lf 13893198019) (lf 13893198019)) (node (lf 130857723248842) (lf 6272586616372495335436) (lf 130857723248842) (lf 130857723248842)) (lf 3309935))) (node (node (node (lf 352267) (lf 136348502523956) (lf 352267) (lf 352267)) (node (lf 8707709976289488486540) (lf 8456421428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48934106587207) (lf 1103472078725873686) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007707) (lf 8560262110191096102934) (lf 1007707) (lf 1007707))) (node (node (lf 10403111059) (lf 14228185172) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909018) (lf 136347898544182) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101304989) (lf 134703329247300) (lf 15101304989) (lf 15101304989)) (node (lf 3375389) (lf 855785095276511268) (lf 3375389) (lf 3375389))) (node (node (lf 51129505521677) (lf 981870486713974812) (lf 51129505521677) (lf 51129505521677)) (node (lf 14161600707) (lf 1117009263874179148) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229124) (lf 792724797103849480) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195211) (lf 999903583229689918) (lf 3195211) (lf 3195211))) (node (node (lf 125355869642914) (lf 954857684774584364) (lf 125355869642914) (lf 125355869642914)) (node (lf 1695823) (lf 136347898544214) (lf 1695823) (lf 1695823)) (node (lf 1648378493358686254) (lf 6494001588452941152268) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3539321)))) (node (node (node (node (lf 1138821) (lf 85765531074571) (lf 1138821) (lf 1138821)) (node (lf 7046750217) (lf 1035922480751755308) (lf 7046750217) (lf 7046750217)) (node (lf 16040845519) (lf 1117015861346893920) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 765693303332274196) (lf 2007219) (lf 2007219))) (node (node (lf 647185) (lf 136348502523958) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 1008908577555300406) (lf 16040452267) (lf 16040452267)) (node (lf 1549304248956297302) (lf 134705744511008) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 14093884496544902398014) (lf 855774093314916384) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1237015) (lf 119855828156506) (lf 1237015) (lf 1237015)) (node (lf 35738356211759) (lf 1026922976333447226) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690018385) (lf 1103500669920936016) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244331) (lf 855785095410728998) (lf 3244331) (lf 3244331))) (node (node (lf 6375612447) (lf 1026906483659030556) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106338197510) (lf 15435874380) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608413863) (lf 999903577189629960) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178841) (lf 1071978769453793374) (lf 3178841) (lf 3178841)))) (node (node (node (lf 872488965) (lf 954857684640038923) (lf 872488965) (lf 872488965)) (node (lf 102815948431523) (lf 102263037575220) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698586323) (lf 134701180551176) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 855766396733489174) (lf 2023543) (lf 2023543))) (node (node (lf 1695903) (lf 105562176667712) (lf 1695903) (lf 1695903)) (node (lf 105564995944592) (lf 119852807847990) (lf 105564995944592) (lf 105564995944592)) (node (lf 104576584825608357357895706) (lf 1103509463061299236) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3383707) (lf 122058139484192) (lf 3383707) (lf 3383707))) (node (node (lf 118759605059732) (lf 15435874315) (lf 118759605059732) (lf 118759605059732)) (node (lf 35738356162593) (lf 954868679756578880) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 909804095508938760) (lf 1859683) (lf 1859683)) (node (lf 3408183) (lf 8191246172719034187814) (lf 3408183) (lf 3408183))) (node (node (lf 10625756950164884652048) (lf 94563100688428) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15638143173) (lf 8486511196778003169364) (lf 15638143173) (lf 15638143173)) (node (lf 136904835916005) (lf 7010429357724455305228) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375461) (lf 8781650087062056714310) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1105927) (lf 9060401204) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 981901273039798324) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530437) (lf 1103473177566429196) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693419988264583256) (lf 936849887629803542) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14027202705) (lf 125351037075467) (lf 14027202705) (lf 14027202705)) (node (lf 34638307680279) (lf 14630469686) (lf 34638307680279) (lf 34638307680279)) (node (lf 6241869901) (lf 1103492970789290026) (lf 6241869901) (lf 6241869901)) (node (lf 3178773) (lf 8191102056431446442020) (lf 3178773) (lf 3178773))) (node (node (lf 120409073885339) (lf 864776894657495068) (lf 120409073885339) (lf 120409073885339)) (node (lf 1597507) (lf 8486529200181396406336) (lf 1597507) (lf 1597507)) (node (lf 59930430971973) (lf 855768595756695560) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522881) (lf 1044936280431722544) (lf 3522881) (lf 3522881))) (node (node (lf 12013887651) (lf 7822284272944942678060) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 1035951066443415638) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857051963562) (lf 7453178237092054122508) (lf 130857051963562) (lf 130857051963562)) (lf 3391859))) (node (node (node (lf 1400971) (lf 102258474139659) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 1026943867054456884) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 1103490770423824406) (lf 48934106488855) (lf 48934106488855)) (node (lf 893021) (lf 101165404782618) (lf 893021) (lf 893021))) (node (node (lf 14161240211) (lf 116556688949259) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 8265006138411358617658) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701915) (lf 134705074077790) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522845) (lf 999900283352629284) (lf 3522845) (lf 3522845))) (node (node (lf 10478164982626875768844) (lf 85770363125788) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 8338874188302428700867) (lf 126450683002956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 972868784883023880) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 909835988728627270) (lf 3457357) (lf 3457357))) (node (node (lf 125355869642884) (lf 8486457131592242069548) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449747535) (lf 9150593986731289870426) (lf 7449747535) (lf 7449747535)) (node (lf 16040911023) (lf 7674638245168773726220) (lf 16040911023) (lf 16040911023)) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 1008892084880637963) (lf 1138823) (lf 1138823)) (node (lf 7046832137) (lf 105557411676212) (lf 7046832137) (lf 7046832137)) (node (lf 1513254010252525584) (lf 15301853284) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1859795) (lf 6493992585651732906004) (lf 1859795) (lf 1859795))) (node (node (lf 1187979) (lf 954865384644313146) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 1116994970222805046) (lf 1450033) (lf 1450033)) (node (lf 15101272277) (lf 1103478676735262756) (lf 15101272277) (lf 15101272277)) (node (lf 17248821441) (lf 936838887815544864) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256632915856606773254) (lf 15033491552) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823216672799) (lf 8412724206189379584058) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332287299617) (lf 1103509466550960216) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440941) (lf 936849888703545382) (lf 3440941) (lf 3440941))) (node (node (lf 4228112407) (lf 119857237147676) (lf 4228112407) (lf 4228112407)) (node (lf 13893165251) (lf 1008922871206690900) (lf 13893165251) (lf 13893165251)) (node (lf 131407143297191) (lf 999907975236206600) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359067) (lf 8560181067388035842110) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409392645) (lf 11543863340) (lf 1409392645) (lf 1409392645)) (node (lf 12550791339) (lf 1026926274868150324) (lf 12550791339) (lf 12550791339)) (node (lf 14698569875) (lf 16443179016) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 6493992586751244533782) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 12886007872) (lf 1140957193) (lf 1140957193)) (node (lf 3557187603) (lf 136347495530550) (lf 3557187603) (lf 3557187603)) (node (lf 121510733373595) (lf 101166210785318) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260681) (lf 1044939574134423584) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 16643981323) (lf 1269787) (lf 1269787)) (node (lf 106115691421881) (lf 12885524544) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876195) (lf 81366008102920) (lf 1876195) (lf 1876195)) (node (lf 3359035) (lf 8560262118987189125158) (lf 3359035) (lf 3359035))) (node (node (lf 2885984291) (lf 11543150636) (lf 2885984291) (lf 2885984291)) (node (lf 127557309087940) (lf 9150611997831264501844) (lf 127557309087940) (lf 127557309087940)) (node (lf 136355080093924) (lf 7674512144379207122956) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506533) (lf 8781650092559614853200) (lf 3506533) (lf 3506533)))) (node (node (node (lf 581639) (lf 119856096297012) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 14227767348) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237781) (lf 1103509461450686476) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303956185273) (lf 7305766419586253045782) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1812111379) (lf 136348502523980) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 123153758814262) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321693) (lf 134702523875376) (lf 6510321693) (lf 6510321693)) (node (lf 3227927) (lf 7010555471708161441828) (lf 3227927) (lf 3227927))) (node (node (lf 8043492070650799079562) (lf 1026906483658752028) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6644342851) (lf 1035933475868033088) (lf 6644342851) (lf 6644342851)) (node (lf 107598678076773038304280612) (lf 122052099178504) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342661) (lf 7969885249331675054128) (lf 3342661) (lf 3342661))) (node (node (lf 3557072931) (lf 8412580083304722071596) (lf 3557072931) (lf 3557072931)) (node (lf 42336231399437) (lf 1035953265466703958) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 747674506507845644) (lf 7315497005) (lf 7315497005)) (lf 3539315))) (node (node (node (lf 80999653353768227677749252) (lf 116553870131211) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 1035953265466703924) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 1103472078994309146) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105565) (lf 7969732114849716273178) (lf 2105565) (lf 2105565))) (node (node (lf 46732801187861) (lf 126452897726550) (lf 46732801187861) (lf 46732801187861)) (node (lf 855787295844155546) (lf 9150449853951027707962) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825364418639) (lf 1103490773108179006) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277089) (lf 8191210142822503530532) (lf 3277089) (lf 3277089))) (node (node (lf 121506572230797) (lf 9150422815860589019164) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953868503918561476612) (lf 1008926169741606988) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61029808365639) (lf 855780690384781320) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211601) (lf 1044943977549987910) (lf 3211601) (lf 3211601))) (node (node (lf 56628540203047) (lf 1026915279752052780) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989319) (lf 1035947769519194202) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 936849886958714892) (lf 974931) (lf 974931)) (lf 3506557))))) (node (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 126455515504774) (lf 8486511174787770613804) (lf 126455515504774) (lf 126455515504774)) (node (lf 14966989007) (lf 125359358771296) (lf 14966989007) (lf 14966989007)) (node (lf 811091) (lf 5682272796012252938260) (lf 811091) (lf 811091))) (node (node (lf 95118293049477) (lf 119856096297014) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 126452293746740) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348821) (lf 16443179040) (lf 53332287348821) (lf 53332287348821)) (node (lf 1941725) (lf 999900282681540634) (lf 1941725) (lf 1941725))) (node (node (lf 14295408787) (lf 8456421387) (lf 14295408787) (lf 14295408787)) (node (lf 12953559213) (lf 1026922976333365306) (lf 12953559213) (lf 12953559213)) (node (lf 123160269373646) (lf 1103500669115629636) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260711) (lf 8560289139485441769508) (lf 3260711) (lf 3260711))) (node (node (lf 990895282651873420) (lf 954848888547278876) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15369674949) (lf 1026943867054456908) (lf 15369674949) (lf 15369674949)) (node (lf 128108608643271) (lf 108863999754248) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391829) (lf 999913478834339920) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335435) (lf 1116978478555529244) (lf 1335435) (lf 1335435)) (node (lf 32438747504683) (lf 8456159284) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 134699570651148) (lf 1728595) (lf 1728595)) (node (lf 991349) (lf 8191237155624174780436) (lf 991349) (lf 991349))) (node (node (lf 1302667) (lf 12482723847) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681342992) (lf 1008911876090232886) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1843417) (lf 1103489671851704356) (lf 1843417) (lf 1843417)) (node (lf 3260675) (lf 972868784883023904) (lf 3260675) (lf 3260675))) (node (node (lf 86871553228934) (lf 15301640199) (lf 86871553228934) (lf 86871553228934)) (node (lf 864796144299262110) (lf 9150611983537613340730) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345490641) (lf 693631310173929480) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375413) (lf 7305766428382346068006) (lf 3375413) (lf 3375413))) (node (node (lf 14966579355) (lf 1026906485403975708) (lf 14966579355) (lf 14966579355)) (node (lf 14564253893) (lf 116556688965716) (lf 14564253893) (lf 14564253893)) (node (lf 9076870068535266164902) (lf 5682263784414951669772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277151) (lf 8560262132181328658494) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000375941) (lf 105562176487476) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 5771984948) (lf 26941055131661) (lf 26941055131661)) (node (lf 51133264076869) (lf 134704670638088) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986798647) (lf 8191102048734865047574) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473609) (lf 116553870311435) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 14227767350) (lf 12550824083) (lf 12550824083)) (node (lf 999920078253867210) (lf 1103496269055787046) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326221) (lf 6494001601647080685604) (lf 3326221) (lf 3326221))) (node (node (lf 85232590831888008332066826) (lf 136348771008632) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557171377) (lf 116561118134336) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007331) (lf 738672804676943880) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 1044936280029069354) (lf 3244351) (lf 3244351))) (node (node (lf 11208532131) (lf 11543167020) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 14228111444) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040878251) (lf 5682272791614206427148) (lf 16040878251) (lf 16040878251)) (lf 3244399))) (node (node (node (lf 1138699) (lf 1105972) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 125351037157428) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9002984002601856041108) (lf 1103496267847827476) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9187586568371679461560) (lf 8191246163922941165590) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10403094675) (lf 1026937272333533268) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 126452293746742) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 1103509463866605616) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 7969786163542802956324) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236557) (lf 864776894657511452) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 1008922871206674508) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 891802890870751240) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293511) (lf 891817192172601406) (lf 3293511) (lf 3293511))) (node (node (lf 125905692565667) (lf 1026915279751970860) (lf 125905692565667) (lf 125905692565667)) (node (lf 100344827939109294114947084) (lf 126452293746774) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438291535) (lf 6493992581253686394892) (lf 69826438291535) (lf 69826438291535)) (lf 3449251)))) (node (node (node (node (lf 548883) (lf 9060401163) (lf 548883) (lf 548883)) (node (lf 7046750245) (lf 9150611975841031946284) (lf 7046750245) (lf 7046750245)) (node (lf 16040714443) (lf 1035951068054077536) (lf 16040714443) (lf 16040714443)) (node (lf 2023669) (lf 7010456383720266088468) (lf 2023669) (lf 2023669))) (node (node (lf 774704907278172292) (lf 1105974) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040468655) (lf 102259682132022) (lf 16040468655) (lf 16040468655)) (node (lf 12691900407449987498068) (lf 134704133701664) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 69826438225983) (lf 8191327230915257237530) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14295408773) (lf 14630469643) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244535) (lf 8412670162993851039802) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269275294) (lf 1103503967784779846) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522857) (lf 7305703377987562766374) (lf 3522857) (lf 3522857))) (node (node (lf 2214846491) (lf 8265096193911231774748) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276495052932) (lf 1035953265466703948) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407277777063) (lf 127555697704968) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359063) (lf 1044953873154637912) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597603) (lf 94561624227851) (lf 1597603) (lf 1597603)) (node (lf 10994520702000933650442) (lf 1008908577555300404) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5704933395) (lf 134700240912392) (lf 5704933395) (lf 5704933395)) (node (lf 2040053) (lf 7010456384819777716246) (lf 2040053) (lf 2040053))) (node (node (lf 1433735) (lf 105558217064459) (lf 1433735) (lf 1433735)) (node (lf 105564995961004) (lf 1116998268757737526) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232909840411) (lf 1103500666968145956) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 108863999754272) (lf 3449251) (lf 3449251))) (node (node (lf 14564139157) (lf 1117018060974129252) (lf 14564139157) (lf 14564139157)) (node (lf 105565935485086) (lf 136351925076026) (lf 105565935485086) (lf 105565935485086)) (node (lf 1153045214564942032) (lf 765688905285599240) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506485) (lf 8781505954281794551846) (lf 3506485) (lf 3506485))) (node (node (lf 53328528777233) (lf 10470015004) (lf 53328528777233) (lf 53328528777233)) (node (lf 15638143175) (lf 9150566961834990714964) (lf 15638143175) (lf 15638143175)) (node (lf 7047274597) (lf 6272559594774731063308) (lf 7047274597) (lf 7047274597)) (node (lf 3440993) (lf 8191291226307494019142) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221666949) (lf 116557292929076) (lf 13221666949) (lf 13221666949)) (node (lf 11068532859376786292772) (lf 622644) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726248130400632852) (lf 1103463281961631756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 7969786155846221561878) (lf 2039929) (lf 2039929))) (node (node (lf 5436219409) (lf 119856096297036) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460461703188) (lf 125351037157430) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1810525) (lf 1103478677137915946) (lf 1810525) (lf 1810525)) (node (lf 3260687) (lf 7305658340891777351716) (lf 3260687) (lf 3260687))) (node (node (lf 120407194837147) (lf 774704906270769180) (lf 120407194837147) (lf 120407194837147)) (node (lf 1153027620231151792) (lf 119859653066816) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 59930162520133) (lf 891795194289242120) (lf 59930162520133) (lf 59930162520133)) (node (lf 3408193) (lf 936849889374634032) (lf 3408193) (lf 3408193))) (node (node (lf 11476983971) (lf 102266124582956) (lf 11476983971) (lf 11476983971)) (node (lf 14698537163) (lf 14630469718) (lf 14698537163) (lf 14698537163)) (node (lf 130857723248810) (lf 6493947545257412608012) (lf 130857723248810) (lf 130857723248810)) (lf 3342703))) (node (node (node (lf 614411) (lf 9060728884) (lf 614411) (lf 614411)) (node (lf 8707709974640019669132) (lf 1008926169741606964) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775721031) (lf 1103473178237517846) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007675) (lf 738675003700281370) (lf 1007675) (lf 1007675))) (node (node (lf 12013723795) (lf 14227767307) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957843482) (lf 864793388137316410) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832803997) (lf 134703463465030) (lf 14832803997) (lf 14832803997)) (node (lf 3391773) (lf 891813892295540772) (lf 3391773) (lf 3391773))) (node (node (lf 10478164982626875818004) (lf 1026906483658768412) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15235342531) (lf 116556688949324) (lf 15235342531) (lf 15235342531)) (node (lf 9003074085041039229092) (lf 101166210138120) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244363) (lf 1071961177267748926) (lf 3244363) (lf 3244363))) (node (node (lf 1026915284114751620) (lf 8043735273822407524396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465227) (lf 8412724223781565628506) (lf 5436465227) (lf 5436465227)) (node (lf 13503584176538181550126) (lf 828753600296828940) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 864776894657298443) (lf 1204357) (lf 1204357)) (node (lf 3288637449) (lf 136350985551916) (lf 3288637449) (lf 3288637449)) (node (lf 1712209) (lf 126459138850916) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 855765297221861396) (lf 2023651) (lf 2023651))) (node (node (lf 253963) (lf 9060728886) (lf 253963) (lf 253963)) (node (lf 12819226791) (lf 1026922976333217846) (lf 12819226791) (lf 12819226791)) (node (lf 1549304248956297300) (lf 1103473179177041956) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 14093884496544365527102) (lf 882795691481792544) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 47830836371475) (lf 119855223881739) (lf 47830836371475) (lf 47830836371475)) (node (lf 35738356211743) (lf 1035930175722405946) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690018337) (lf 1103509466014089296) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309867) (lf 882806693175001126) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 1035913683047989276) (lf 2080595991) (lf 2080595991)) (node (lf 12027736550504384708614) (lf 16643981388) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407143526599) (lf 1044939574134423560) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227993) (lf 8191237178713918963774) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1409359877) (lf 981879282806915083) (lf 1409359877) (lf 1409359877)) (node (lf 11611234467) (lf 105558217064500) (lf 11611234467) (lf 11611234467)) (node (lf 14295916739) (lf 134701314785288) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 999881586956828694) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695919) (lf 105562445103168) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 123151745384502) (lf 1466419) (lf 1466419)) (node (lf 104576584816600607743361050) (lf 1103512761596231716) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178761) (lf 936853181466918944) (lf 3178761) (lf 3178761))) (node (node (lf 118759605059732) (lf 126452897923174) (lf 118759605059732) (lf 118759605059732)) (node (lf 175926223028272) (lf 105558888251456) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 936825693675814920) (lf 6913040483) (lf 6913040483)) (node (lf 3424567) (lf 7969930279830390702118) (lf 3424567) (lf 3424567))) (node (node (lf 10625756967207516225552) (lf 954857684640104492) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15638143185) (lf 123159530176596) (lf 15638143185) (lf 15638143185)) (node (lf 15638257893) (lf 7231790286609372577804) (lf 15638257893) (lf 15638257893)) (node (lf 3391845) (lf 7969930299621600002122) (lf 3391845) (lf 3391845)))) (node (node (node (lf 73735) (lf 5771788299) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 1008922871206674484) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330785989) (lf 747674512212148236) (lf 121510330785989) (lf 121510330785989)) (node (lf 1693419988130267224) (lf 972878684648833046) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 114361021636748) (lf 622599) (lf 114361021636748) (lf 114361021636748)) (node (lf 34638307581975) (lf 1026943867054456886) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869853) (lf 1103503965905731626) (lf 6241869853) (lf 6241869853)) (node (lf 3195157) (lf 8560036937906308562980) (lf 3195157) (lf 3195157))) (node (node (lf 120409073901723) (lf 85767007666204) (lf 120409073901723) (lf 120409073901723)) (node (lf 4765294659) (lf 125357211287616) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 90162369658888) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 1071957878195994672) (lf 3547567) (lf 3547567))) (node (node (lf 15235113123) (lf 864785692227010604) (lf 15235113123) (lf 15235113123)) (node (lf 59928820162635) (lf 15033172054) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941613) (lf 8559982881516640485388) (lf 1941613) (lf 1941613)) (lf 3424627))) (node (node (node (lf 1663115) (lf 105562176487478) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 1035951066443415604) (lf 3288719399) (lf 3288719399)) (node (lf 52232641470535) (lf 1103496267982045206) (lf 52232641470535) (lf 52232641470535)) (node (lf 1711434936395595868) (lf 855768595756744730) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 7748434236364146507923) (lf 119855827861590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 8412580091001303466042) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701911) (lf 134705745166440) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178785) (lf 1044936279626416164) (lf 3178785) (lf 3178785))) (node (node (lf 86322065875085) (lf 7084387479601361141788) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 704588) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 999890383049900040) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490125) (lf 936857586492899398) (lf 3490125) (lf 3490125))) (node (node (lf 3691307043) (lf 116559775957036) (lf 3691307043) (lf 3691307043)) (node (lf 5302214727) (lf 125358956118106) (lf 5302214727) (lf 5302214727)) (node (lf 131407076245678) (lf 8560081960708442816524) (lf 131407076245678) (lf 131407076245678)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 1026906483658555403) (lf 1204359) (lf 1204359)) (node (lf 1333122667527847972) (lf 5100716084) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1513262256791076880) (lf 136354877866086) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1859763) (lf 6494001592850987663380) (lf 1859763) (lf 1859763))) (node (node (lf 1187975) (lf 954865381221548043) (lf 1187975) (lf 1187975)) (node (lf 35737416622125) (lf 102263037575222) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711885013) (lf 792723702625468452) (lf 16711885013) (lf 16711885013)) (node (lf 141303889002688) (lf 999889283538255904) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10256777031044682629126) (lf 15033171979) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 96111964126363120197550110) (lf 123157785346106) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12986944728738600517712) (lf 1103512765085892696) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457325) (lf 972878685722574886) (lf 3457325) (lf 3457325))) (node (node (lf 6375596055) (lf 8412724189696705167388) (lf 6375596055) (lf 6375596055)) (node (lf 15503777987) (lf 1026937269984608340) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266394310) (lf 936859778536783880) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391835) (lf 8781541996272953114686) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630618117) (lf 1116987274648551468) (lf 4630618117) (lf 4630618117)) (node (lf 12550758563) (lf 1035933474257109044) (lf 12550758563) (lf 12550758563)) (node (lf 981901281160872082) (lf 134702925594632) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8523800679) (lf 828752501456273430) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 12885426187) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 8456339510) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066955) (lf 134702523793446) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 999907975236206624) (lf 3326217) (lf 3326217))) (node (node (lf 50031738724379) (lf 16644137080) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691421873) (lf 105561572606016) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789635) (lf 738671705165299720) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 8560289140584953397286) (lf 3391803) (lf 3391803))) (node (node (lf 2886000675) (lf 1116987273641361452) (lf 2886000675) (lf 2886000675)) (node (lf 127557845958852) (lf 1026937271729553492) (lf 127557845958852) (lf 127557845958852)) (node (lf 16040960227) (lf 7969660049559096819724) (lf 16040960227) (lf 16040960227)) (node (lf 3539301) (lf 8560289168072744091736) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1237127) (lf 123154362794036) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 1117009263874179124) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307415701) (lf 1103473178103300116) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303956054201) (lf 7969849206241004863510) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5570207763) (lf 116557292945492) (lf 5570207763) (lf 5570207763)) (node (lf 11437512780695877238806) (lf 1035953265466703926) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241820749) (lf 1103489672657010736) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 7231916400593078714404) (lf 3277079) (lf 3277079))) (node (node (lf 8043618171440365453450) (lf 10469408796) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5033746499) (lf 136352327729216) (lf 5033746499) (lf 5033746499)) (node (lf 107598678058756990325784612) (lf 747687700647411720) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162439) (lf 8191246178216592326704) (lf 3162439) (lf 3162439))) (node (node (lf 3557138469) (lf 105564659515436) (lf 3557138469) (lf 3557138469)) (node (lf 59928820162629) (lf 15301640278) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941733) (lf 765688905285763084) (lf 1941733) (lf 1941733)) (lf 3252619))) (node (node (node (lf 81000833945388945089052676) (lf 9060401206) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 15301640244) (lf 4228243499) (lf 4228243499)) (node (lf 65426780905495) (lf 1103509462390210586) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105533) (lf 828753601236353050) (lf 2105533) (lf 2105533))) (node (node (lf 46732801122309) (lf 1106006) (lf 46732801122309) (lf 46732801122309)) (node (lf 846779546229620890) (lf 954865381221695546) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825364418591) (lf 1103496270666399806) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326241) (lf 8560145024297365651492) (lf 3326241) (lf 3326241))) (node (node (lf 103914386137229) (lf 837755301054070812) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953940561512599404548) (lf 1026940568519524428) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61029808136231) (lf 891809487940616200) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 1071965575314260038) (lf 3244369) (lf 3244369))) (node (node (lf 88859811120685952352403462) (lf 1035922479141011500) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 136354072559706) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 999900281742016524) (lf 974899) (lf 974899)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p33282 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3740b281448ee31524018471f8e5a060e3e8871e8303060c34581808e93066402d82d7217d0e8e03183a28e8f1b743a343518f521d221a5c3510cfe0d2a371c74b0ee11b263f786e28403018401582008d47032c037907b0a3a1a8c364512581b60472891c26f22430344159511f805a0e3a88ec073034e442a88dc0e70061413e030904ea233071c88bc29920c94456017838ea227071c0f85111838e07ba887c0a1014a1442389c713045d1b3e20885a881371b3c04d507b87de41ea886c0d5080a02e2885c0d5080e02e24bbc02b0042049a4b2c965063225da884c28f0565441e1468330a20b0cd40d9510380da41f2880c0b901a2062a87fc75f0d6d1ab602b806f0d5a438a87ec6e50ec142b685681b6a1f70d7c1e550f981aa43da3b6c7f10ed943de03a82890171437e02b90dea1eb015c87a46ab81361aac08f50f580ca00141c950f381a243c6030828b017143a60cc806b21d143be05290ed816e0ac2875c513083d43a607082d720f9439e01a8080a1cb029415950e387de015c1af8394a1c3015c1ca50df800a0192369c6d30135437602b811ea1b7039408950d9814202cc15850d7816602b410050d58d761dfa869c6c901351f563fb87d50c19434602b803b00c9433e28c841ea0a7026c82981b6855b090c156505f8022026c82f86a48e2f1ea438b4fe78a320fcc7f3475b8fbe1d6a866c1c904d91da63a58768a197012412e90c9839207aa365c6cb01353f9e04d841f1fce1b22080c03700ae03140b280650dae0402863c3191661431683f81b2a187015c05e807d00ca430635d86c2a17f038408e422985d208a285ec4d1086213cc25950bb89e6302a84cc061213142e6146832ca15702cc85550b780da08a285ac21f0e1a1fa284ac627212942ce151833aa1630c4c19b50af900a1cfe3fb873ea15b1b7437d50ab81420aca851c0d1214542a63c1874b0d8d1b1638b87a90d89429e14582b2a0e301c4068825f20e142963f28750a147097c15850a18516080284fc653213b19dc3f187f70fe91c363e8870ca13704a41a646b18d621e2a84cc28b209d425e3d78520a12b18dc3295093900a1e7e3fb879e8fcb1f9c3f246d18da2026a848c7930f66202a3c3c7f70f0d40de31682bb059d1cf619b90370e791a5632084f70d29423e15d82cca11b0694198508b8b5a3f72844c2bf06360bb2400c8031002410236bc6d70fe21ae2843c4090171421620a850c8e0f016c36787070136179c0ff508384561c4e04d905f0e251c463f78710a10306fc2bf81fe8e0b1f7c382507f8df61aee3ef86baa0fb016404d86ab024541ee067809aa0f3200c39e50778c5a0b3481f86528d831fc436050758d6a1a52839c55d0e13183438487b4a0e30124044506f8fe21c4a356c76901361ab436946cd8d9a026a3b1c7df0ec541b61af847d07351c9603b840301711aa6354809a8dbb1f7c36e46ab8dba1f7c36646a98d521b3a153c09b0da20a9c3558724a0d701240f546db8fde1b6a834c1e31379419e14b906580c20802374c7cb0dd11b7e3af86f68d531aa436f811c811701c40455063832e0472372c7f10dc9418620685108ebf1fbc3af505f8fe21b2a351c6a320bb1bdc0da5053a0a61bda82dc6df0f961c1a82cc6db0fde1ada82bc6f920ab1fc436b470990061f4a0fac6ab0e1107b60f6801903e9058603980ed02c1414e3f786c8a0a3018414b904f838e0802826cfd30ca1412e00d802f03d5412634986b590021ad43f9c7f30ced3f5603981608e771044288432b8c6e3f52194c32b01660ca2359c6b30e7540ae815873ca08f07440e986229c8b07ec72250458c5e127c2dc86628597076c16546b18d621faa821c0f90265410631b902ea03b407439e503f8fc61ca63fb87288d5f1f943578751066d40f614e8336a07702dc28750399fe200c281bc6b50e9940d63218694a0671d34399c8030e6540c60868184a05f19ac34a472b8e560ce43578750a05b2004815c8030e4d40a61678ff38cee3fcc39546558c4e1952813c2b903f60b6a3ebc7d70c191e263f387888f3b1e7440186eca04b01340f750238f461ecc3a1502190061e7280fc79d203b200c3f0501b8d5e1cdc16e50198c1a1e843f387d68f0b12043c2878f90061e3a80bc7e70e554056184868ca0270a4c12050118ca2403e28f87af8fca1f9c3d7500d8c6215b43438462a017190c18c82daa013072c0e482fea00f072412d82408a4f0dac29350058b622caa334c6990cd1400e18182fea003028405285089fff0c1c3464ffd8eca16463e586de8b0f161c2c886229ff706ac0934ff9815602c40184ff78c52158c7fac6770f723fce3f387f89fe3072c0e686229fdf018c331864b07453fb620a80b89fd7192c3334fe98c5e19a27f3c7ef0ef53f9614785f68a4f01dc20583d28a47149c291868c8a1701dc1b38fe48a0f142c05a85069fcb100c1e94fe38cee0cdc3fa87f70e9d3f8625886770f3a200c3f94fdf839e09027eec6270ca615743f187b78fee1eda127c24f1fb719dc38f87d10ff53f6626884b29faf108421180b89fab194c3498fd38fc23f4640188009f9f03d40ae4fcd9f9a2edc2448bd69f9b122c2468ba29f97189c31e86549f9310dc21c80309f8f19bc15f830f05d508260e7829104113f16268866d09e610c42584fc383f6087a328c6270ca1) (ReplayFast.packedGroup 6 0x1e1c3db855b0c0e11328fec4df06f20fa225cc4fb097147ee21a8468a3f30c4c17751f7870e11aa8fac69d0a5147ce15c831905b947c63a09017206d47be11c9002a3db12248f1844ea3d714f42e651e9861a0bea8f2c4e923c9479e3d6851ea3cb0554264500d870e403225ac4f50969478e3c587eb0ca947863d091df8f12113a8eec6370ca90cb6149832ca3b71f8c32a51d98a8214fc01851c189ba47028ebc3030d1946ee26991baa14b429419c51d5821a11928e9c0fd02e5474624491c2a39f08e42e751cd825e06128e5c6770bf219528e4d09d0ca1471e11c82f8a38b0aec17851c3a13a1952378d1bd0de147060358069036205c28dfd0bd0f4246f63f28654a37710ac25b508d85260bd484651b9802e07aa380c5810f8a1c028dbc04b011546d602681f09ffb016423e87fb1ffa048a8d9c16b00f946c631881f0a35f150c2e651ad89da062a8d5c03b072a46a687f8064a34f005c04551a589823f3a298c4a70a5714c433e852aa2af01f48ab81b4a347067416b811c8d8b09f40df86c4a343030c01f83e10101453e2ef914ea33f035415847718a961dc28cec4ad0a11466e203850e8b3300b407480eb0746165e2cb85990c454666277868c86df0dbc1b686228e2701b413f82e90e25465e14683412319465605b8424a32710ac25850fba1f61b9a3fcc0350ff146462c8918f8d7a0192894c0d12251463606a82b2a317059c0d9518987e61daa8c3c05f035202e28c2c3470d19460e01a83e1230301948bfd0c100fd45f63c1841ea2f700d4032512984be44a28bcc00300c945de8198336a2eb011c04651738a7a15b28b8c4d10fb145be14782b08ac314dc2b0516d85021b328b5c27f045243ec38a51698682459e14682b2a2cb0c9405c5163851a06b48854fed835a3fb28b0c5f722bf150c2e9515d86ae0e4a8adc5e104dd45660728126a17f06a402f90bea2af1b0437c515589be19da8a9c4152279454620883a29fdb0a6c7f6514f8a7a174a8a6c5430b49435686a841aa2970aec175514987c201fa8a3c2cd0e521d3c19b51458a3a06d28a1c58d0745450608f905b03fd00462c8801084c70994131868c86870d0c346513f88fa048a82ec76b20b944f614d85f6a277112c0815139a01207aa89bc365074544d61738326a26715d41d1513186ae0e52897c405074509ae2f0826884cf09ac3448266a25b07ac0e685d2a2570a6c196512980920232893cff50ac144960d9910d8df643ee35d80648fa712043c987d2a1d30ccc17250e78d6e0192870c04921bb034c04550d381a60232867c5e104d91b1603e86c50455430e33b8755067142261fa841ca1030a6c197507585b641b63998726a06b1fd43d8851e9ff719ac83a4707850a1c1a356c3f70d5908a603682289fdf032420d4fd987e6433a401c06f21f51ffe14190e88ffb017484047fb87f241b2080c0dd02011fe603490c2865719ac19547f78c5e3fba3f8c19122491fbe031910c8fcf064486e47df87e243823eec06921cd1f5e33790888fa319ac81a47cf80be3fea032c05700c912e633684b8896b19b425a44b18cda12c22afc6290abd15863148560828b01ac0a2408180d20202115c06d0455051e0358146829701ac0a5439780ba0e5a1cac05d072901f6034807c879301bc1e4439380ba0e4a1cdc05d07350e6602e8398829301ac0a441ff80b607fa091c0590245047e02c811e82430164090411d80b204721e3c06f078d01fe034807e85a318b416842cf8c5a0b3a169c62d05a5114e315845288a318ac228444f8c56113a166c62d059908be036822e879701bc1e546538c4e194a348c66b0d210bae33782ea896f19b425b44b38cda12ca3e6c66d1fb10bc633782f085df19bc17742ed8cde0bb232bc6270cad1136315844c8d2719ac34946978cd61a5a116c06d0459158e31485628ab718a42ad455d8c5215723e5c7e70fad1f0e3f387c28e6f1f9c39b47b98fce1ee23d9c7f70fb91dce3fb87728e371fdc38d46ef8fee1bba3cbc7df0f2d1b663ef86d88ed71fbc86946a18fde1a823abc7ef0ed51d563ab87548e8b1d5c3a247318eae1cc2391c7570e451c3e3ab870e8deb1d5c37a47b18f661ec23d1c7b30f451e4e3d987928f171ecc3c547778f661dda379c7b30de51f163e887c48eeb1f443ba47bb8fa21eea353c8030d4d071640181c48e971d2c3e7479b8e961e6a3c1c74b0f051d763a5875c8f531ea43e647a78f961e9a3ccc7cb0f311bf63e586fc8d4b1fc435247598fe21d6233bc7ff0ced1fd63fe86768fbb1fd433b47db8ff619da3ecc7f90ced18363ee860c8fa71f6c30647018fb21832353c7d30c19071638081c480231a9c00846a58d4a0042350c6a10021418e070805920c541ee0c7907aa1430184850508f8c5a423a85ec66d21791a563358694a08b192c822501380ea404a334c62f0cd13fae3178feaa00f01d480343d380ee0f4a047c071011d0236038808c8adf18c42b7420580c20812101c0610405081e0308206848301d41204fdf80ea3f7a331c62f0cc511963198464824f017c093408980e202222b6c6310ad915ce31885728ae318c42b8446b8c6611aa233c63308cd118e319846288d318cc23446678c5e199a332c62f0cc93f3e0398fce82bb01cc0ae415b80e6056a0afc07302bd08260308208a17f0a6c843507b80d6)) (q (ReplayFast.packedGroup 6 0x3ece05880ad0a1d3d067d98f3f1e6a15dc7a04fb39f823ecc2bc8fb49f8315ec2bf8fc0a5e7018c030864b22994bc618c87d125df0cdc976c7551019360e1058d82a5d713a40aa8184a5d302bc04f82b2a5cf0c041a752e589d21a32971c211041a3b6a970c06300c24b7e29d85a4a5bb08447a552db802600840f852898d0a4a2287ac6bd0eca43d296cc0f301d2061296bc30305f54b564ca848b133d4b4e2778462a5a3006c0118029005e3f2423352cf8eb61dba966c5430ba94b2e2f985430b3d4b261b383d2818309ec06086cca58f13047ea52c5a08e4192961c4af02954b060cb80e102454afe02c819f0da10dce1b98622a57b130c29352bb84fa07fa95cc0f1024d4ade0bb92148e3308ac38c874b0bd94ad61c6804d0ae14ace0738fd4a56318ec31e8ad0a55f017c09952ad80c2080c01380b88f3b1f8c3db855a82e31e740b852ab86021a327ffc69d1ffd44be1df912f07854aa66e382cea54f182416852918bfa17fc948452f89da14ba90fc4d9243d4a96344868722eb061c8ba81849d0714ec74152a38eee1ef2950c53d0466173a94fc5dd00f64a763ed877507d54a6e26884f509614a661c1838b0061447e00b911ea52f176c0f082a304a54a5618c8338a51b12748ff52818096023a8afc07700ea457a1a3c62d068d49f60fd8f22a4f71ca416852778fb2405c16652458d36128c3324ed9870e0efa762c78f090522ae05580a900ee01d430b864b11553a0e2db856c9cf707842b14e7984fa1daa71dc02720c9385616486229c1b49142904e078f1611326e8c4df23852326038807309de061a455c5f70ba920f62f28692903701dc03a914e84974a3412588ab103620f2412c2cf0e621fb432a481b9c0e02a4013906500ee01d4449914f0682206c183807100ea009c8da915a903701c40398181104a23246e882e91035381e183807100ea09b413385e324e5377e24c84629b9f15746e3c7bb0e59244615c82ce8497092c4554887861249ea430ce1102ce36aa426c62706360caa125c0a904860274158824a903701c40398dc71ba1092e125868b0cfa02a40538910868f3fcc847424b85c624fc42683470496090c054809d1c0e0ac44328861103604fc46748658156029c03b80730a1e132a42ec7e310a71ca4847424b84860054013824b10a621740f58e7a849702a4121809d00e201d40398dcd1c0e39e412582b11d0521760388073049209146e7434785c624fc4268825048600540138ddf03d60d1c19e928d05c624fc426807700ea383442e88c91ba20ba4432485d8486005401381eb068e0cf4054906525024a2c4438e3b10b938361218015004e07ac03b8075027e219673d914f03be07844324ddf8d3a090c05480a7013a0ac4488c331069d232603a8e0d1192059c0b48e149193383403880751b5e05946ef486192222094038807500e604fc03d8e7b1b9e09146e64853848649e2426c30900e201cc93d8181030e03e408684cf09d2213481b872f0e621e2c429927d11924a4c46748538cde189c94a484d8cde189c430884d10a621742ee92769c7701d40ef8e7b1c760ba47658d6504223b7271dced91c760b5c76252958bba19da949c42b089d4a2e03b807309ce4a2a948c44f059e4a3e398878c9cf701c403a80731b9239e41238e7aa51710d42664e07802a009c0f54dc7a5160b5c7038e2d02d6371a946c0a7004a049a2c2c5850c454a2e03880731ce2382c0b58dcaa51346c41374e738fb61eec2ad4e0d80e201d40398dcd1ce605ac706528784da02a404e82b2a4e7005401381f0a1374a0c3294e178cde1eca6f0c68b0cfa426a6e8c07100e637449398e1702d23782942c73f0e6937466e88e769c1f1cc470752838d661fb2940c025002a044a93fc2bb2051430627a84b28fbb00d403290c10fb949f6469848d119149ee038807309da061a93cc0a9013a0ac293bc48d0856477e8ef87d8a4eb480c2264e0f8fda194a6e8ce0f02d63742939c16502ce36d2938c28b24d149be025808ca4db07540eb8622a4d701b413a86d0a4d3071c1015267a1a60c2c04552658a1e498e0508424a4c30354212439b87f60d7c2bf839aa4bf15fc1cc525d81c21aaa92dc06f07f21daa92cc21d1e45495e14181a10d9949561b683a29d87011c9294ec19d863ee428c8ec09d87145428e8ec2a4a7034412b808ca4a3069417a815aa49f18fc349524d85120ac2925c1c90481200640087e0a35346a41c95249a12612ca3cdc3d30ba90b863cd86be85b30b642ff82e0a48f00d41ec807e828b065c0708144a48b1ec43fa513b808644ea921c44b09211b5e22586d700c9490606d80e11b4d1b5e36b81028d570164355523f80a248f62b581f0a477068c91cc0ed024d0cb60d282f5065948de17a9012856b0c3411282f8855f0ad405182aea46b405c3a8523386363f2c7e9902ea463129c296522f951248b62d98a7ea45712a4334522983f63c52913d21f061a0d32912c5370ab9488e2148487089d487e214921ea0e714dc83952218f62202a90fc4870d2a113c3c4c789100d4876254921b89da14b290cc69b0d19485e2758462a42b039c0ad521388c618742b6521185260cba907c43508c5483624d91fea41710542fb520981a61092903c6630c2e15ba902c2b90e620b32901c78b0fe948062688520a3ff139c21a84648c0f) (q (ReplayFast.packedGroup 6 0x4fee48e84f711fd4fe6313862d10d94e4e31d9392a3cf1e7c8f353f781f20b3a9fac2b905a14fce31786990d194fc62458b9ea7df121c5f053ed8c160b329f5c64306321a4a9f4d02b229549fe337862d24fd4f9e22893e58f161ef20ebc1d7039215ba9d5d3ab100d4f8e48893e1a05a1a4a9efc48914d14f760b28338a7b7068c076815ca73719543f187290f0e4e6a9eccd3d0cad4f5e3958910a74b19ac9d253d58fc6195a98ac7b30fb21f8c80b93150ca54f462da853b27a14f4e07e89a8a65716d49955203a40611429e8c64b0b3d4f3e39382cca79b12ac1dc53cb8b4e1f8a80fc42b253618dc80f433b81fa0cea9e4c4fb17a94f1e186931ca78b13d498e433b8362244491a833aa78713dc97851ed885247b29e0d0170f414efe00d81f0a03f407c32953bd891a114a9ddd36102714ee61558270a43318bc90c53b7a38a40ac8474801900219529dac313163147b607e91eca76716e42d051ed8c7647b2990c48926414ec63c693af8e622442990c2b901fa4c847e553ad83d215c29d5c7e521294ea64d680fd17894e9e80b82ce94bf189c3158a5ea74b1ecc3f19094a74715ec82653a18fc619420b7c1b102dd4e7e1d685a90b794e7664a8d210a32345a68dcd1b0a2a1474649539b889e182c16753998cd618dc8e15397a13a195a9cac6370c7a289a68dcc910a32346a9c9c48b23854a7e271929ea467190c9195157817e455a389c1990e254e46023808ea71f03249ac479d8b5a1e72944c681251143d606490f4818301a4060527d8b6249f292bc05b24ad4d2606281b4a4cb101c9324ffd833e3ff22ccc4130b311ab606486aca66717849a452c380b64cca92fc19b258545261ff925e8187030c8a451b3807a46ca25cc431097112d626884b4a307030c8c1422984fe08a27ecc0cd1fb14e361fb88028ffb0a043fe47fb80ba1fea195c6270655377e2758ddea6eb139c9ba538b83a208129abc05126ad4d4e1f79352a7130a2c9a8534d834e4d329c3c1a726754cc601e9330a5431784950524585c649129c2c3190fa14e0e0d69080a4471364911526781a6499a3f8c0590fe147ae2ef91ea81eb069c07a53478b124d1a8d2c1a723493f7e1488fdea70305549bfc4c90c420bfa9bec06b00da47129bdc415052a02e29bcc66b0fb54dde0f28250a6eb05549aa53738c821a429b8c6190cc54dbe2d781e10bb648929b6c28b040d4dae015801703e14da60e38204a6cf0f4c8a753658a7a177c2b7536386ae0e5a9b0d15902754aee0df92baa6bf0134089535d89d611929adc0d50a554b1e07e921e81eb03d496353598a3a107a9abc2550ad607be0e481eea6ab10d4264504d8c6e4134348535386b20f541e3533586620cbc18082fe9d9f3b3c1089334a6a3163c103534f808a155c1bf534d881a130c286534ba69625240f1894aa697077c0f0895ca69308e413453478c2e184430e90470516080a9a2c06b01c2065c82f48f98bb2156a3cec6390a6e1e7432948e591f2239424588de91f3123424488f8a68717647ee534189a610ac226533f8d223f4c32a533d8a4a467299dc4c302b94ce60c880cb0d554cde0cf847d023d4c9e07c9326a66b0834770533182d64cc2999c06d037e1a92998c0bf00fd4cbe36c86e6a65b1874234532b8a7615b28c2c34923094ca639882d2a64f017c09853258c761952991c653264340fc167531f8bb607941698dc70ac54c764009094a637383c4884d9f815e027c1584d379b3e0f7469b53198b5223f2949c4d325254c5e1068ef0a62b17fc16753138e522442988c525026507060e181c10d4d4c3e3b287630b221b34003811ea61b1cb438682209b0714ec2b74d799b0635e2985c76d0e05169e39482d28b47169c30b85a2a61318dc34853078626410292ec35f078d354e0cb925c9a7b1f8c69dc729059934a60f1908e9a4f349c69e8d2502ce34ea693cd271a5205a46a94d2782d60594693530589ba2082980c7870f5a136429052ff860a4baa97ac03b00ca0dfc3ac86b890bf12ac42f4e7b8bb639ea7dfc4d11ff53ed62f1868c90bf3ecc42f4e698852113242fc85f00c2004c0108da11e76083410a8f051f7e3ed40f8485f80c6018402f885f0d360b8c7d98f210cca3dec72c864b25e9217e734841700c6217c1e085b925fd4bd623a92f4a28f0ae48a34fb58b6a4bfa42fce6900c601847da930510be3ecc79a485f882e018c1e085bb2602217c2438854a603004c01081f1013e02bc159806100be4c1c7208ec708ea4c02983c06100be085c47f8e3988ea38e28d5c35723554c160308fb31aed3ed673484170c9e02bc04f806300c2017c0098021078216ec0f882b3260a4c1c7da8d48a60f4c141f8806100be03249838e3908ea124c3cc90f4a60f018402f82170072390403284750d7a1e64249530580c601846b98ecf9d9e085c7874e699f6639a2981c1e31d8d4c060f188faa5ff223c0fd89329f83082c1068d809f77371c1664faf91d607ec43d4e699f820b8c2558e6900c23cec7dd88ff25f602bc108918d1ec139a602f8faf1cd202c404f8424a5fb1d641be4faf9f820b8c03188ff08ea3ebc25592fb00c2018c79a80af042246347af52fb80c6017c6d08d5108ea367297cc3191e554bde2dd81f09f8312ac7d98fc0a5eb23f40fd887e9f833e340318f7b00be39647dac47511fd) (ReplayFast.packedGroup 6 0x18c41e9802306ce15b48b282fd029a02e4154826d02fa05dc234823906161784a78916505fa053405c85f5292e16ac32887e30f3e04f4a8285e516ca533425b91bb08622e7425a8ba6a99b525c32887e30f3e2fcca668a732099459619191649f6753c4185815509d24dfc17e8fb31fd94b4696886311f9a54162f084ed1ffd540e03b830b20060be40a68155064602e401183d2a9e30c2c04282ab04d94b46242853d0bc208e42e785d3081e0c2c31884ef0d1a53c4185900305f205541a2826d07a605dc96492d0aa03004c0118063071e0efaa2ec1e528b953fe20883c0a9fb10ac26994b6a9f748ec09954f98b5a2a12a7bc4fb14d151de0f29476a9eb055426654f38146028419754f18c424752a77c4d529ad53b62789384a9d70a3419754e986320cda9f6c73127d952dea5b87f2a12319048488690a9cf19043218ad2a9cb192c34c84a5249316e43314b838c8213ec21892490d212db65c184d309aa2db25c1cbaf09be2e0a5d2c42b1749538e2778464a7df0ae4a7193eea727189c9c954e3890a119407c90289f773eec2ae5091a122120a259c60b096547a63f187e10f3e3f448f484b2900318dc4005031a06246fa8dec695237a201a4f6c48b091a27b2762cec50fc146fe24591bea15342a420d53d5891a136431491c30f6651042ab93d4a9c3033c20e51db8c7a476aa6fc4891a79292626f8a48a9bb190c3248bdaa9b74a3c22854d9a96e1c9aa6bc641086213ec924902ea48b13bc92254d589b213445d854d389e62faa922d2450c325322a68c1e31381533e2fe87cca99b300485e8beaa9974e14816d02d2855532608684a308c9531e18c8a22a98b13645dd54c3a46a0b3aa60c1fb0b010dd61ce8374a97f0dbc1d153e5a7ca158aa5ec299258952ee2b6805103d53f4e32a8fd30d2546fe31d91be87cf14641f354b99fa220f29ccc627273152de81084b2a96b012c0c454b3a53215b2a58ca6d099952bea48921185fe484417d54ada7fa217a93dd27b100952ae26d84d9148952a63d988050d21529e3d988050d2d51f6a3e8824a94b137c5c454a389b62daa8e8c13d0309472e15c9028a01f18ec8e84b7d85720b725b2cb7d16c92ea6144834e96cf403c32a4b6596ce136c2688b6496cf2d9c26a8ba8a387472c39882cd0c0a17fc8e150c188564302a50c2b90c7a0b6aa4fc2a3066d5276039801d29254ef626c93bca937524417c5499a47604d2a4bc63728c529ce27b84f5179d29b6206850e94c7298c53984f314d9298e27b84f514c552562d88a84a72f189c9cb549385f60bf403a94909f4301cc03a82fc9d6f3adc7d1851d1d753ade28b85151d6d3ae675c8fa10a323e92a48c2c5058e00c2a47c655154b18f431d8aa4a05318b481451cb8fda472aa46c10320ae06d2818c13d2061479e27991e71f89522e2da8666a91313bc08684a108d54fde213860b27ed115630c84550cc54bbe9778692a90f077c166537389f64dcaa42d3eb06324bbaa41c0f910494fde9fb8468a903076c83b547f9fe207aaa3ec0f9030951ee2558feaa8f3077ca1553ef8c7a4fbaa20c66d28814c062439300a74f4e9c2fc8605104951de84a8d3b9fba1f8c3048d3a9f7717fc7dd4089808e0222a3ac0f9090a4f2e9e58656a8e7043423554718c0a0b3a0b7c4dd02dd51be21884b0a80313d4a004b7f89b613445bf546d86321a52a35d46b09aa13445c5546b97ea136c5c152a7a02e4a9a5ecc4fb09ea2f629d3c627274d51a631391c2a8cf3c741088d88a8cb2e1c26a8beea8c718e431d8be6a393189c8e454618c3e0be284bd0970ca9517e07c8910a74f4fbc3ec85ff274d51766e782d2a8b712842325459a8b2136c26e898aa8b32e1c271899ea8af06c494a495ba8ae2924271895aa8af136c26e8956a8ab139c21a945380a2013423451e9a08204f48f454518c5a4812a27c3191fc551361518fe28d5f1abc329544b8632451a5d2c431174951262ed87b29c0f381c3de544788522f42a06d40d0ca1511626984df16fd1d9e3d48766a88717641bc9274a88310ac93a51db85721f548ed543f89f62f4a5bec4d309be13645be543d844a09ba9ebc1b127ad50ee03d8dfea873183c308859ea4ef18b493b543789ee1a42a1ac4df0fb5422e29b8639211550ce15c86470d4d40f6186903ca7e34fc45d954319b8e0b4a9d8d3b1244513162628622a4eb18ac93a4d3d9a7a3f2aa17c66b0ced50b60f2942b85720b329c0c4e9060a4e021b9c37106e54ca69948676a85312242468bd2a40b481433b54278e620b424c7c48d131303f494849879312509c4c384db131d509e26e84e316cd262626f84d909c22622a12c0490115430e18c90c2a8470a74134539b891a4a46948939aa7af0c649eb503fa07e1942a10c73305b5507e07e9291281150760ed82cca837078c91254198e5e1cc43c586770c0611429d7c0fd275d1e762ec879ca7df18b48e1530189ee4c049114c09a7de3022706c4f71c19505e05b832ea82b400c17c81a502b9504e377874ea8230b94098540f9fea157269ec2b91a7950363f1879f1f89502e81b82cf05722a5aa04d3cb0ca9501e03b8fc908c611941b381090061501632084fb1ff5500e05a832e8f5f14843d78650a23701dc231846506ce446aa00c4f7179546f631b91bca4330c1c90c53ff8c4e18a454053fd9282)))) (q (q (ReplayFast.packedGroup 6 0x4884817556985560aa405c556789aa1f62ab2c0fd206d558e24e935ca14b42943295561893a14b2a61d4c3288d557e0d884dd0a41557627a87d0a77302149dc555baa5a0ac2aacc6190c3603daa4ec305014e02a4197949c8a7f14fc1c2856ca883134ca205557a47604c2aaac3092359554e26d9392aaa310d421c8fd4aa0713bca818030aa3f15040f3856e96c7547c5b1554f80620544a49554d86321abaaa5c4f720695526086849d0a5a060407a8464a7c30c4c9f0908eaa6304f4a98554789e214b2aa2d0570205550e15d952eaa83043494651e789a2479aa9fc385086e11a2a9ec5ff205d0916122914aaa771a3c776553980e601d417f55378626527aa9ac10b00a5549e03b9526aa6706b417d5531844a47e2a97c31305d9518e0a99462aa5b0a2414785ceaa2b14f42b795152a5701442b640c3807e030a8dcc02b237154a61088f60aa4f0d9c018552581b6047a1b8c37107a52fd624e846a84c714f41314bd197b22f4427b8bf48e571cac16655239b163d441088f1e94bf18b452f5521852e080a8f9c64323e5354e23e8d52aa3f2ccc1878aeca88f0c4c19c4baf9ed63e343478f90974b2e94a238baeaa3b50ac83691f2aa37053c264550382120c140a88184955f540c5575519806e0192971c5dd04a535ee6bd8d6325c63b22a8bc2a30499545629e85d3219215baa88c04b21a535eea888d7a84c7098c2e755139eb6365c1088f2ca67f0a641014fd38c6e3f4a57ec637267d2abe57e831b155d42be78f8ef3041a362a177c313205e42bc1775511842e082c6b7550f829e0612491c923122a13cc482550d9b1e3d541088f22aa1704140c0550989de3f24018810908c93ace7b58f51066a3acaa83c31305d535ee78592e31af52a8e578831b1545540e18c831315391a5e18982eb215e1a5aa73c737100d526627693f2a78303a40758622a65712ac33152e18c6e539a96cd4cd1e1608546bd502da11e0c4c9f4501f85760ae454a4e1590ba42525d3d02d27d52a4e0fd900a84c7178429e82630ade079c2b680510ba60d9c5d38077061618c45ce84e929321a3434f8e1515253ece575830f16613856274853d0c62192c970862325b200c2549cba70bc214f42e982630ada15bc02881e7173a13a41b39499081e01dc2fb80af016600c40a98a92973b0d9c5b2c40f07a5098e2f08fb3174e14f42f085d3081e15ac131932b0b1605f431885e106161a7c346853d0ba613a41e9802d03ce0dc470a42638a7a17842e9840f0bee07a40f38ba70a7a17842e9840f00ee179405780b3051e098c27483d10062054c21e8a938a1e1322131c30b0bc209b429e85d3078a05f41e9802d06e2098a548d3c1211d098e0f385ab0c620b2431186350b76076c34f826309de2d945488ae9173a50aa548c6530fc61ca4847942b152a2a4c54f901f15212d965b28a88974f17845d38fb2a9bf1354a025485810a061aa31c43d099149ee329909528c5431e08281849f670c2c1378269010a44225d3c17d0bc20c2c27693f30a7a174c20780770bca076c0f381e9174e15b41b383d3293249ec7d98635218e5212a3ec30f228d431e276947d070e431aa3ecae91846512c5af50c7a9be51f48a3830f218d51f64478ac715a22a6c01884890576054ca3e54df969a2ab4a6f8b46a90b2a2c52094851445526620780770c3210f401880af25c217da93dc30b0bc214f42e9817d09da4fcc31881e703d22e9c2b6836705ca49ec2fa906529325336109821d1add526679182111b1d374631384891ba13ece276863129312e9e2078077174e0f44a66843d006202bc7d954cd87a213b429e863124f6162ca4cc62326ff4b64164527b89da103c03b85f7015e00c432692d90c452e9e207853d0c620f4c01683710592188c2c5864c973b1c9c3988fd10fda194c5748c2327d62d7a5b2ca3115162134511417d861614f42f082390b9e2d940be815509d24dfc9c182fc96db06b4197417d8a7a178411c85cf0ba6103c1e983670ada008c03b8b6d0b6e0c2c2fb913d014605f417e4b6d96da2d94318853d0bc208e42e785d3081e0f4c1b3856d06161a342dd869e96db14f42f082390b9e174c20783d306ce15b4a668b65174e178429e82390ba6173c20783d306ce15c41b8856d061613b49f99499056e076c011807704da02145ce849d17fe2db461184ed0bca2ba454486432a0602e40a682fd030a0c3407c927b0d25540e2f2829b05fa04f4a814b9d89da17942318b9d16da0bf409e8bff1846540e5c18be8974f14f42f082390b9e174c20783d306ce15b45d394cd8b6e3f92a35c431096d4eae9d59308974f08e429e85e10b9e2d942e9840f07a60d9c2b6830b174e193c172826d094e51aaa4cc30b20060be40a69080a8d716dc89e82fd25a305dca4c4ba78bc214f411c85d30b9e103c1e983670ada008c5d380a31f6716dc2fb4ba796ca14f42f082390b9e174c20780770c9e0c2c318869f23ae05f417e8b9d8b6e44f20bec30b029a05f405c828f04d92d9629e85e10472173c2e980770c6254147d986312a0a08e429e85e10ba6173c20794f12a0618841858077078a17945b283d300460d9c8b282fd027a053405c82a904da05f40bb921908d251ac5ff8ba5096e1e8c4058c2329ce2f643484b65a5a208e429e85e10ba6173c20794f12a0618841858077078a) (ReplayFast.packedGroup 6 0x2b4287891d00c2007c0098021057a044c0b188ff09ee4bec42f89211e7608441068f611e0a07ac121825f0ff2380a18fc4d927350af601182bd11ee217c18f8855120621fc3788812904b563c790481381f2410498988048de321fc31b80f9015a018c030801f061a0c6c44e88a1060204340ae891105f61c9c398861f1fa21fb498486530bca16c498c431f857a23dc42f93f9016202b4287831f0de2244c218891d09a2190442f866b01f2225415c891120521c9c2eb8fd120421a9c3488fc50a6a1d1e2f281fc8de30c7c97d8641123a03e4030848b1e760834a04431f8c82217c48e806110da21642458431063e3cea15ec91d016202b4287806300c2017c9fd885f11fe190415e886d09163ec479d8e6b08f60c7e7628840857b217c21a920f123a0af4413891d09ba217c33580f9070e237449785d920520ae444a42bd8c8210d427384c9027a03e4056806300c2017c00f848b1f623cec735847b1d8a204c0b186f102b60b9c4128801057a0a0c0ce91a30e8e0c7a409c43511ca204a378c6f102dd008e0118847090a017c09c865b2b05008e0118847090a017c1728138908f21cc42f8847004621bc05880ad0a1e220c458c945015e02b40308895065e4be2441c0b1015a143c439885f108e2514011886f015e2254197831925e208446ca482791ca209a439c023108e21bc48e80af015a018c03088731206192c197957f11fa241418c84ab1ed63e64794865b0af63e9a439c873108e560448e4873923a13dc3258897095621ca43bcf790af63c7a439c4f7126e018402f95851c8921be48e88c110be230c27b88b4908f211c4338635004621bc15c882501f2193c02f941090df55fc48e48478c6a19543f08fd1108e21cc4379385108121ce05888ff015a143c48e86350caa1fac3d888472abe186c30c88b1112e204c43b8801062621ec43984d908520c148f291e9110522c631a864f0046017c15c88cb104921de02f84a111ca204c09982b92905211e47f891d004618d402f884710ee0ae447188b10942410c41248e38c9e19543f1878700be488c465c0f92821227645a831910fd203e2e7822523891e3e7b7857f1ecd120618282fa83fb0f142e6402391f6232c05880ad0a1e4ff4798891d1c4e193c199863500aa007c009802303fa19346d085750caa1f843f58fd10f62070c4008afd2b0e0c6c1da8481101e351446f4481866618d430d959511c622742688431060247a20e1c6550fd61ec43f0878f0fc61e7c3c3862700aa2414479891529aa488c21490970cda3f1485e851f01fe476c2418481019a06441af83f7027a3a040e181f9268907f60fe8da1912e21ecacc887e83fb36840308f3b2b363e347d283412a51008e05880ad0a1e186404f806300c2017c02a8023003e004c2508f3b1cd636847d888e507a6022c0ae8fb91c063a3c037835f07ee00d405e819700ca1adc3af86db0ed60e540fe906291f7389c48e848b11fd239627791d491973cc448e8e270c32565c242848b11ca483c8ff890509ce0e1c086866b119623ec98293ef10fd565e7988e270c6a565cace889709420ae4a4191feab3b565c05880ad0a1e4ff47138801111e1284acdc06100be3cec16b8e6aab2f4ff4798891d1c4e565c47688ff2b33193c3268575066618d432a9595885213643f187e10fd61e1c7e8878f0f62488c73490412612120428f852101fa0d5c0c983ff2b29565e32783330c6a241447984d90852193444b85750caa425c3f187e10fd61e1c3c787b1244639a424184810a3e03f41ab811b07e2565606681b30dbe0e52862c13f2179368e0318d9d0afe368a740c0611aee3a0403281652189564607e8910a8b713bc086945a81c7038c06d844eaad70aec17649318bae15c44984f3f8942247402f88f32b1a488a79cc2bf05b53cc6713891d10aa122c05880ad0a1e21bc27b8f3100c2018c79a805f1cce200416b88409e63247442a886f09ee02c4056850f1c4e122c327806100be564479d8e472ad63cfc82683ff00c235dc1db83b51e723cc432680c90aea46aaab5c85508f6122c32785ab10aa21bc27b84a12ad6213aac8c63510823b14214847b2b22213aac9c5e515f9564602f84a11cd54e8e2bf93a29d8b200416b8ec52649563e02f82d71cb1563607c8130ab1703f407f9125818a4492713c9231275351614384d90a3e14841fa80cd0326026c3b586fd0d6e06cc0b180fd022635148688e26ab1304f43eb556b89b2018cac3880510161e1c3d8844d2ad6147aac3c63500c6018434885e50b461932491c4ab2b0d23de48e892309ee13d447b5587815a0b8c9dd558580c6018427b847d08e624dc0fd8f32ab0702c404f8063084a0f02ac0c94509ee240aabfc87f09ee225a9f7c5d927dd3fd67fa88f8a12f13642469096aafb000c08f557b80c6018478c847d1e4155e6250956caaef35bc2bf8d86aaeb0afc18782daaae71f8cab8c7871cd1471e18191c6a65b178c9968570aadf473c11c9460a39f17848e7556d870e483aab5c377082e0ef2a8fc3871d05248647288f1090e2482a7ac59d267d532627494f4a8c713bca64452f8d3a14ba999c3032665487634c921ca36702fc8d953ff89d2518a987c5e32a3d483e273920ea35318b49ff46a980b21aa287ac059261d1f9e87a85910fce003c00191a8a89318a4a2452218a3e)) (q (ReplayFast.packedGroup 6 0x400c207815907a54eb62f1838d2759535611c83032666533e13794c181a2022a9a3c209268e173a9f7c63127dd52b614d85cea91b103c89e5483a9f229faa3bc5d91181508e06480c719c5504620684150b994ff631e8e0f28554fee032917da2fa1afa9fcca7503c226ea982ca69090a03e4099930524762d729d1c1e303be2812982d30527454a8e2ec83eb2546158a9f7c25f03d94ed630482cca74718cc5d153a1869e0b929cdc75f0f294d5687f87aca303176c8c047098e12156a9a4c3a5075a34229a2c0c921a14c663418679035a14b2989c18b13594c1607e8998a5f716cc5ef51018d061a1488052f981a60f02975c6830cf2108c29952cf8a86173a963c1e31c29488632394c0a43f039c9c35201861e3f1c19b82252845476e2709028a3ab19bc7f151bd8c660c2c8cc518183ca2302303c6072741453611a9002a28b078c460513f8bc615ba79cc31b0c7a16c46bc928321293c4e20a840d235d3b5e0d395329af307ec79c4d6b9dae35e46b54ed79dae08441068eea9daf3b5c10b8f129a9f015c02c805d1a9d43ee02b80c704ea026a874c6870d12061a856c02f004e008400c83052935425e0e391b4a12318dc2ed9476a0bf13d498450118c7613cc808505382d600f405f807d0bba4cc2823c0db03225232821c4e509da05727ddc6870d1609b2441c4ef11053ee61ac83c9259e0dfa7d8c04921a53d7602784628f0b39a421487849e7f0c6c15f82ea898b131417f4f3589de11a25aec6850d06061257cc16b02ca372a555cb5d15f20c6c5554f31832603343694ec58c8e07ecaba473d9f8e0c3c39e469189ea3f4481094cf0d213afe97692949d731a6424d86629d6f2d349da8bea9c17382c6d64e13a29a17da705ce0b02ce384a747cea91d1d27160ef81e1150126c64d88a2103be27124d8c1e303c226c2754c5b10b66305a747cc1b0b5e307a71dce3b017137ce1088df29d0300e40324e6b806a01f208fc0e1023d391629e85df1c89399e7f891b49c9f03840a34e478bea08ec2e74e45aa5a442a71bc309030d38a693682409c4f103426192c89c4710349644e1983224492701c4ad02b9368e09c81ab26c1368613c90529b3b16243114d77832638ba6aed18702713546141876a9a8b11d42484d3b86be0fdc1ca49458d3a13ac24e852d0266119449bc1ab257124c634e891589d62452490c2bf05d9245624e853292270644856811c920b178c2b648fd86161784a4c48fb8d3214ca47bc0cd228923ce75b8eb891d7073c148906491c7102c1b583a291bb0a3c8728fe48ecf1d9c2f6451f88020fd428f41f98bbe07e2465c4010be1004616f889d00b20042461c299040d230646085fb1f75230669d8652916b03f42709290916313cc90046b18d624c920f9c051222a07ca456c3ef0839228624591bc913b0b6c16f819d023d225e1e285e5044a1742446c40d07a5220e7e4846290131f14404487f87a2131a439c62709c64e92437c699094a198a42cc4892ae64772423c6432a3921062578e7e9053411c1024827806e03740b280c521f6051a412c3a3005e0812409c19f08e65492408c3fd22b91fc61f8847522b91eb61fb835f07251eae06e818f028d1e461ee91808daf145c0ca93488d4f03b49c3457d806e1b5a290c19f227d0af606984030116006c1e941f98a7a173a0e0c4e726a9046678f82d71ed503fe81b8055a51e488a011c8670382008c15e805511fe03fc48e81f9112e1214992864f09ee2bf42f290e902310d8e1c385e31d0507e60e08023057a015447f80ff090a02c4056850f123a04bc44b84f72b26018402f84f715fa07e47238ea91aee070c71141f980c6017c2bf8da31d7e399c71481c3818a1fc401b91908383008c15e805511fe121448e93250fc23f4431d8627016202b4287806300be0ae40e0866b09ee1a54a368afd0bca04640e182d70afe399a0e1c06300c2017c79a8e470afa11ec353411989ee18ec242959500c60184250811911d5070601182bd00aa23fc07f84850c9e04bc25082e5123a4c943f1878711e6488c07e882909b218ec1998309038222b497580b1015a143c48e88f70385070699287e30f0e39a41bb84290e52189c337908f23b6403c0ed81e30a6a24c207fc485123a4c943f08fd10fc61e1c05880ad0a1e070407f8f3e8383121448e93250fc61e1c05880ad0a1e3cfc031806109ee2bf47bd8f210bca4e8c44681198a8616a207fc06109ee209434a40fb8a86473a02ac055295a240a02ac2bd016202b4287891d00aa03ec42f8895025e03e424287ab128a1364290921f03f20b5cabd40fb857a2474255958080ab0af405880ad0a1e2474255848500c6018402f805527f22514ac0881110da128447880fb01fe230408c88952996082c97841199162230207fc4d903f22044031806100aa0ccc44a811b01fe0b5c6bb958b1c4503fe08c82b908521364963921f01fe07020fcc4290c82018c030805f090642446a88e471cce1e441ff857f018a1e1c8d58e688383046c8928d9d1aee046c320866b05ae07e40fb86952442201406683f10faa0d8c82f40fb9aba38647548ebf1c6e00dc07d81c08f571284478452189b214843d68787264e488a15ec2bd255d070623d864109ee19ac26c85210f5a1eac3c38fd1038239a434a83570022468a378ce4f08fa3d7215ec9410162) (q (ReplayFast.packedGroup 6 0x16c0c680b501660fc43a48da50352068c0d58db51b4e37046d4828300d6033436687631a4a45242378dbf2bb237149208395042a0d5c6e183b51b6d57661908dbd1a4a435c6d6805b0e9236946d480cd07e2068c6d3806b031a06a46da82830d9a1aec3b1857f2ba301940028394a48315d42fb5149a1ae36b43a48da5035236d4141818d0346369c03583211b7a36a4066805b07e21b343b180b501660e648a485750bee37123a4c3211b7a0fc486b8dad031a36a4066874908fa37040d681a71b6a369c920828305ae57423a4c3211b7a36a41f880cd06a31f9c69243219a4a57646e183211b6a06a40d281ad1b5236949208dc1018a0ecc1d68db71b7200ec8c89336864357646e190d71b5a06340598283064236940d181ab1b4e37046d4806b018a1d246d895e12bca1bdc1a855e5a1ae36b402d818d0ed60ff4af1c3ad1b715786199918c8e93435c383c2111b590d460db8517076e36fa190d0d71b5a0b5c0c683210e9204846d381a71b8211cc23e8dbf075636e2190d0d71b5a0b5c141818d016a02cc370859106a207d410682111b5636c48cf918d04aa0ccc6d48daf0642031403681bf25761c1c2ba8fe51b89577e12a919eabbb03146d455db8b9236baaecd0d7042a36b2aebc5c91b75435e69280a1016641940e38dab042e36c41598d251b66085c6d8834121ae36a2aeac47d0731435e86b8dc31a4a03146da818d0166015c82788eb040e36ac6d785950b1e36e46e283ff2b761aec74055d180d61aa286bd0d71a49571e12a82b0a1af435c0e395d0822f073c6d7806d038e36ac6d295c7052e11f46e081ad037215d4aea95d71b76045c6de80d5042e36c2aebc1cf03a20a5c0d6910f09864cd2aeacdab1b4a11f46e081b9004e008405c8407081a36f46dd8d25022f0d7c02e803921c61ab43b081170d49571e0e78daf038e36ac017802700420a046e295c51fda370423e8db90b3a344aae2c2811b8a09d46d895c72b89574e0d48126ab9f573c6d890992ba3086c6d555cf84ea57364758daea4d710346e0514187de17be1ac83c883ff15d41488daf00da0a2c6d882991b8a0164139926b0ed61ea437b85ef016e02cc3478dc10a1e144c6d48335036d00360ce805905ae0024366907d0e0a00340ff4009800e00248a055cb84e60a2c1468dad1b6a06fcae4c2d7258307fc82d92c0ab8f34942c7821b1b85571606a8dbd2b8a34941068dad014657246dc95c7040557266d48d25032201b402b80d51b7a02ec3f3847d1d02370435b86bb0ed656ec1408db522a63712ae3c02f014a0e8aae2c3ef07e2570e6dd88e31b714e0e1a09382ab8311f4ad95583835a1724ac18510ab7f058c0ad55bd832609e43b555bb80da09fc36650f984ee09f46d890f91b5d56e620485250a1d56de8ce9352a2b7073c0e3830322b556d61a08db2ab67049c6d255b1819e107aad7c1931b5156b68278daa8e330a0438c55ab9b5e0cb46d355a984223492ad3c0cb1b5156960ca8da8ab47369c0cb95a19b4a36a40c7923b1b4d47c68f8956aab3f097ca8845858b161612acec30b010a062aacdd49f246a521aaccc46511ca4852acbc51d0a2a3a7aacace930a3a3b92ac9c5db0bb227aa555caab165a0c3c5734af795c62d641878b2895532d8c554831b15ed2d8e18c8313152d2a66555831906262a62557caaf16c52bd67e58ae2954f2a9c18d8af49a630c0c698558f8116099aa8dc4e92a3538aeac78e2b07ba36f2ac7c3e107aa36eaa7ac41329e9444e3189112a9eb53d42ce802f07454d661f89358aa1b036c35453fb9a4634442bf8ccaa5b3437c3ef51e180a20e3a3eec0bd0fb9445602381129bef012c31886331bed3bde1ea88ad0efa1db41e44df786ce0e3a456c3d5115937ce3188633003244526f6c0c927f5344e20983a2999b33342bc857b1a25333666685771989377631782e51879363e31782e519ed358e35590f5001f003c1c94d399a723bdc791820d1b1d34e669c8215041e358a69ccec9043635ba698d003034a0be2696cd391bba34c41098d2c9bbb085410e8dec9a7337dc6f98d389adb4b64a864d6b83b64cca54ac42b23c212c2432c31306322a52286c50d10ca02e26afcd6b1ada37746af8d6b1ada37746b04b1395962c4c1878b489adb35ac10c821b041e35b26afc2131abd562e2ee8250a59b1e249a044bb8976388a8edc3a50ad9374631d8dd0803b206c00e501d88521224227492d81fa476a484cfcb203a3f1a469c4eb093247da00ec01d1259233e48488d309a2233a484c4d509b6242200ec5b300393afe75f9384803b24fc00e80ab00524b341d1558780e201d433d867f04dd4b362d584ab259a192c05580a900ee01d4331867b22c156161809538a2bf17848af5023a04612daa61c02907454b3603b80752599384e30d861f0b3d0fae03d83ea9c2345842e84e098576530a430c8611c11376e6ed8e6f02d238426eec215043a086c76348ab82d2377200ec93f015602a4053801d013a38ec45585ab095602ac054807700ea384c331867b0ba1560e28784e50999560618d8ffaaaff059c0da557b8156029c287555f80ea01cc87ec30105f91fee3fd90fd24bd54ce1598266a61b4c3416842c9805e00b41645417a82e143aa94c30304ae0a3417f81a50171547633a91458b664512a7cc53d005a08e416391cf229e) (ReplayFast.packedGroup 6 0xc8405d9241017236f420384031b823ff46dd40f181e203de015820481e300ac8338db501e2370c2c4858f01ed1e6e1ff809b1b4a01ac0cb86e381b20f2c35440f7812a36e46e283ff013636940cb806b00b20f2c06c802d0056164c6d895a720ca23ac36580b71b5e1b94174814b095a1e6a078c09b012a04f42d580f105320802078d5591c26167c30e80f6812b026c6d2809501e236b46d982d71b6a349419086e32b5236c43e4c341065d1b8e14682111b6103c669280f1005616548508dc3043a36c2101c3ab026507d604d8da5003e009419081f481e300b407883a283eb458c06a8db521e20b5c6d640f1813636941e580d907da104420584051b8236ec6de819f00de490435584051b7a490404d8da500b20fb42088dc1033e0f2c2058dbb00de1dac35b84731b7e0e9c6db90d11a49025604a84111b82026c6d283ed033e10146de924101b20f2c2058dbb00de1aa204ac1f50b221af469280951b5a03c46d895a721a2087446540f180560c84078828b0405025669281f50b221af410886e31b62025407846e3842a57846e141f581363694af7809b1b4a036408e40f18136369402c83cb01b200b4371828f05160a341448dc51b5a36d46d7819d00da03c436692411b7a0eb46e18579257607d437091a28dd7416c95d46e3813636941e580d9003e009419080b9017634946d48191023a1aa42c88001231d080eaef8dc50b3a080a2c9c28b040103c638291332575026e04d80f11b8a0a3c6d882990a0356a46d640f18a02026c0768da700d603c407783cb189e164c6d8828b1b5a1f243718d25042a370c37585871b711bae6d6805b07fe577436546e38f92026c2c98db1051636b402d80ed1b4e140403583cb0dd61b8c36547c981da369c04d85931b620a346da82891b5e0ba41458dad037e0f2c3e44593ab5236b4692802b01de03c4627821d1b8608142c98d9c919757646e1450181da568a04dc025003e0c8428080b9013636d41008dad2b5236c46d98803868253ca371d5dd1a491406052809b1b6a08046d695a91b6256d4159409b840236b402d80ed1b4e01ac1e58199013606bc28083ed0826105420786d31b7237046dd86e3095e200a280c09b040236b407880ef189e14042c287a71b851f26837822e8f4f085469246e9895a1442280c5f7013506be00f8025064202ec92080b9081236f204dc0ed1b4e06641008dad0796036400f80250642371404d80bb248202e46de8405080e36e46e0857f0d1e06bc3e488ca835f49046de84071b82100c6dd84af012a1ba43d381470a0206bc6d4409b9b8a026c0768da700d60f2c0cc82011b5a016c37586d30dc61b443d48f131b82497c2bf85791b72370c47183ad1b760ea46de84af26a636da92fc68f0796232a789c6eb005a45446dc82011b5a15fc02d80ed1b4e01ac1e581990d9a1aec3b195d11a491bae1ff83fb2b85026e6e282011b5a016c076801f004a0c84375861701360fb420083f51b8236f47eb850e813715d46e28da703320c3403583cb005a005c00f802b0da2026c3d486e90dfa17c43478dc124be103478985d50d121784a498240a4bf066406c83210a22143c2568513029636a418981b68dd703c40778c4f0a86188a1e5c273005641946d6827d1b5e0a0c6da95f305ea57c41428dc506420f2c6e09583087a14421e5cdad04fa36bc1428dc50b9236ec1418db52be60bd46d382e71a4a36a404c80d9095e497c37386eb0d761b8c1e5800521e957ce6d682771b620c8401282732be20a0c6da801f017209f46d7802b20260aac19355f19b5a0a0c6da827306420cc41428dc5081e36ec2098db906be10546e0827d1b5e0a0c6da809901b20b9c17a8da7095e497c37586e3079543e61428dc50642102487c55e980ae0fcc92095e883a700bc1d188e31a2636ec6e295f11b5a073c0e985d4abe301bc2088dc12482016c1428da91fcf06547f355ef832236a2960c28508fa15fc96055df87ea0ffc1fd8dbd1b7236ec03b87eeab7f490403255af87ea0a1c36652c380b636bc03686b70ed6467ead78db4a32f1adc3af86b9232e0eb41d98db51b7236dc14183572bbe36bc0df92c301b2467c1478dc507fe15fc1ca519fabbe36bc8cb8db50d7a1bf435b8711064246348cf8333048636a485b822903260b9c6d395bf0365577e14495dea10f0a3c84355ed86ae0ffc2ba83950ed21afc01d95eba1ea36a28c8c0c700c943d60628064850356941ff828100da4644af5857f21e957ae036828107fe017492086d30ed21dac96cc6b725b1464602e92410da61da43b586b70aea4b628a4c2810455435e2ba90d721eb4db46d650d78aea15fc6e284151fc9435687a83928e9307d495d4321864236f492087491b72435c6d690d507e637040d581ad034e36946da8da705ae349483182150b22370c35e95e0a1ab34941908dbd2482435c6d690d500d600040038da7034606946d28db52322468a86ad0d71b5a43548a455e58f063f6286acda9064236f492087491b72435c6d695e51b8a0ea46db95eb050609f46da8daf035a17246e090d11c56146486a55eb8e9236e41d48db7064236f492090d71b5a016c0c695e98d9a579e35d90d0abcb0c846de92410e9236e486b8dad00b6063414286cd0d76578686895d9875236da920c0cd1b51452610a8dc28e930c846de90d71b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x14c1908dbd01e236ec1148daf00ea43dc8788dad04b2017c6d28d252bde1ab41418280845336e40298d251b7a03c46dd8261055a36b413e82292b421ab2156c0b1064201841458e3a84c303c46dd8db91b7a09848538dac84c3014c69290e30ec241bc0df827d0d5a44246e2919f22920a3415640f19b7236f41f88d25248202c402b8009064201dc8788dad01e209646d782b322120a346e28db5233e56ec38287fd05ae56ca12cc32125d243da078c0b1064201dc8788dad1b72014c0788dc5051e02e402f8da52bb608a61f88d252482015c6d983411b6a467c16b95bb0e0a4aea078c3f11a4a49040298057050a08346d58db3068236a46da81930a4236bc96195bb0ec65742058cdb9016e03c415990ed07da014c3658d25045236b46d480c5016236f41308dc5082a103c12c8dc11b761d8c0379257050356d46da42619a4a0a141068dab1b6609541a08daf233e0a043568350816334946d480c507da02dc05880ab00ae002419080f72216100c87c8dc51b8236ec0ca806f0d9a1d8cae0839a84b3349407b840f119636f2114d0ed0d161a1c0e9c8eb213209ba078c0b705620fb405b8d2500ae0024190824301e21a24159825904c236bc6d5806d037a08346d68db3068236a40c58db5018a064c13f86d121421c5c8ad822906a903c605b82b3189e46146d9405380a644246e286e11b5a15fc6dc86cb1b86014c8848dc5075a0ea46db857511c636f41fa92411a4a36ec71583590792579c3b740538dc236b43658dc31a4a014c8b782b11b8a09cc14682890afe36e41d48db700761b2c6e18d25075a36f492083f5258657aa029c6e11b5a15d43658dc306420aa43718dbd01e236e403180531b5e01b413e81a11b821044a6180b883430ea46db8d252b4a57a2029c6cb1b860ea403180090642095487b8053073a074c7fc40f18d961b846d686e31b7a090c69283f121ae06846d7825501e106866e092411a4a015c036827d037e56d46da81a121051b8e6e180f71b8a15fcaf146e18aea4db2365cd25042a086c6d690991b55164e6d88dab0a430a24ae3450984f61b321e5c2b1048645221a8d26b1b75002e1f8819108ea0d440058d6286ab056c6d34351832211d486a432787e244c20fac41103ea0e8a0ffd241052e0a4414c8db51b5e37140ce806d2b5d07d6920835506ca0dac6db8dbb07de3bda0d7d3690a01048e29e857081ef370c0918d2501ee36c438380a326a1048e6e180f71b62102419085010532163c95640f79b86048c2c780f682470a3c06a8dc308120c8495680f79b5a36cc6d483b31a4a36dc062803b00ca465c078c20d1b55026e0ca925a812b00346e083fd1b720eac048c1150265009606a9086801b0fb4190850f022a4c42004c02d012a36e40788da700120fb41fe83f71b8236ec26183d2801300246e0800d035e00940788da7012a36e404d8da5003e02446d8911d1b7a0d446d4409181ee1402006c02501ee36b404a8db9013636941e58091064e37142bf800d03fe36d2048c0b7004a03dc6d680091b8202546dc809b1b4a036404892412b4e36f46d881f5051e0a240918dc51b5e1b842bf8748864f009407b8dad013636941e580d905360a546da8daf033a0b5c881402581ee36b40048dc1012a36e404d8da5064211d46df80252482569c0d78dbd1b6202dc29281f5051e0a242848dc51b5e15fc95d930b0a41009604d8da52bde03dc6d685931b6a00940ffc28d1b390096012809b1b4a03dc6d681ff1b66164c6da80f11b4e01641e583210d9641bc0fb95a91b620d0419683271b5e0b9c85b8243055d164e04d8da501ee36b416b81ff83fe026c6d283cb01b21aa4012c0091b8203c46d3801f004a0c840378dbb081a130c88780b883ff00246e080f11b4e0c8405b81ff00de36ec2c4c4c30a2107fe04d86e31b4903de10080f7051636c4ad3809b1b4a0a5c6da819d03fd14860788da7012a36e425684c3271a36ea0d7c01f004a0c8405d92410172101c6de4009805600246d690671b6a00246d685931b62569c04d8da5033e00ac10281ff20c9002604d8da500120b5c3758db4801356a46d880951b7206bc6e2857f0a42026c6d2819f08fa0f2c06c8589001241f2375cda92b5236c404a8db901e2369c04d8da5079603646d98341065a36bc03686eb018a3492375c19f08fa1aaa290c0951b72026c6d280d905120a346d78db505ae1bac29041afab5236c404d8da5033e02546dc847d0796036414781af0d5601b403795d71b5d052e1fe8d5281e303c43818db081e3052c6e280f11b5a026c6d2819700d602546dc83cb01b2007c0128321051e06bc3cd80b901aa36f41f88db31aa61aa46e082d7270636d23cdc14b1b8a026c6d2819700d602546dc805907960fb420784150da636ec6e0876906be11f41c9470381e214020a5c0f11b5a36743e480b7012a36e40788dad0afe026c6d2819701b20c84144828d1b5e36d40df95cb05d20b5c96084750ffa1e6c6e08dbf0e0649043728dbd267a052a3e4c0951b7203c46d6857f0136369406c801f004a0c843e480bb2482569c2c480b91b7a36c416b8407080636d46d98dc11b760d0489a87fa8f9303c46d687c91b3b56a46d847c9813636940788dad0f3636cc16b8db506421f22465d0e31b751e6e04a879b1b71162604a8db90136369406c801f004a) (ReplayFast.packedGroup 6 0x415e2759056a0fb128483e51a38d3a38ea8cfc69d243546662118530a32f0fc48ae50f380e243ca723c5471c8d463e05e917aa313129c975518588064822408c46f10211eae0b287aaa21700a488551738bbe45ca0b0c1a302c145e606991b6a2df13ac5fa50c38cd6430a807c62b201d45a6182954ea2b718b48e151598cda4f528a4c62b2831450e270941ea26b13b4aa451338bb64dda898c4ef280d442e00a949ca20713a4a8750c189a643024c7c4e1131d40e602690389cd702fcabf411f832e047a1a2c2471cd50cfe19f83450d1943e614b82068c0f136c1bc848d0c0d232e3fa94410f46232c25850f1894247da876c4a326e2518a871c73705b5437627b907ea1af15342de50d58fe641e449050b78c8e35e2853c4f72b01427e32593d125be44646c15087878644dc1e05083886a516a83fc1b11d7d41f6087838908cd41be3148ffaa0b7190418990b125da40ba82bc49b08c9413695c915908c940ce1c084629ffb12744724ff389da14ca7edc4992ad93ed607c91d09e27189c9d24ef78a6e4882750c6311f6938ee27595609c5716e4a3d4dc7980204fc4d74dc580f6138c7ed82529b87077c0f08a7e9b83174c2e68dbf852a17da6dec06d21050dbe164836e9b77138c7f94db991d6081c14b82f89b6f50c49124db59e120ba478a4db38c56477a6d8d03305b536be31e8dad8c4e427a091c5df024536ae18d89d09b53078c2ae4da78cde0afc3ea4da58f8648826cec3f10839157631687db0cee1eec398855c9b37176c0f287b70e5215769da855c9b3314d42fd883d0b9d217642e91dc9ac7122c9924d5b890e08ba6acc4ef0316060418295508fcf0fc43f34d53832206d2306c5370c8a1832692c58f118512ce82088050e7e1e7c25982ec82bf056c0af81a7098d17be1fd85ee989f366c1ec8d9897e31a749554bcd87fa145c2378393273612425cec527077629b620183d291970f541ed903490071b5c83f90f48ffb23dc82b913a8ff703742be47c9816a498a300c187008e06120c4c04d009206222adc7d90c02156a3d3c303047253e40be94148f37178490c474981ce057238fc04721b91c5e023808a8e0f16a42d285e50b564132382cb9d0ba51c0e5e88c148dd71414a8d46e383c6148416946e1891a4722365c6cb0dc2356c1068ea08dc3085c1058d588d973a4c6ab82111d211ab62f08239060609ba354c62d1fc517c61bc88f88b3b18047ee459386160612290cdc70abd04de02681368a132e042ec8bf68a032f3427b8bf087972fcc5398c008793303427a8c2087374cfc2e743558d3a0c241a64351849a1c7c16643218616054417f825d03010ab67f99478852317948f54229860a08a2140c5df047e4a648b9426185ba11cc3e842598632527a125c489045f10a41bc84df089908a68f294c91dae29b20ffc1ad0a1d07d62f082390ba506be182863323310686336862b29f9045e065850881ef0c241a740f1819a4622029c04b2a4d00262fb840f0ba5001e06882572499000e0038dad00123694001805301e242646d595c52b9903c60038dad1a4a000c0298db101ae09ec6e295cf01ed025617a9251246e3f54274959c800f001c6d9400d85ca1984099400780a6000c13b8db10506200c6da40038006001c02980d7001202546d240078006001c6dc8053014a028c19080d52bbe36f46e283ef001a36ec6d6836b0f4e450c6e1400d800e36e41f983f51b8237142ce81f4800f00246d283f107fa00346de4003800e000c6d680091b4a014c05d80a31a4a419410390511b56085c10d8db11b8603542ca8dbd1b5236e408b87e68007001c0048da500a602ec692805704221e9c6d88dc31b6603541a08dbd1b5206440d0876b0d9a1adc3b190d101e236dc00280030d5207ec3ef83a91b710686036806b2b5503c602980bb00ca3492003c0091b4a014c05d8d2500ae36d40ce80f11b6206846d682d7042a08346e180071b5506860788db11b6a349484c8dab0072014c0048da501aa36f40ce80bb00ae23ac6d795bb0d7656fa078cd25042e08440788dab038e36b2078c0530146349410890651b59001e003876b0d521adc8bc400780a600246d280bb1a4a01b40038daf023a4d5c2c88db70d7a4342058c48b091a2d02004c0090642049a006c00d1b81014e02985011a4a014c0588273052236bc0d78dbd00da08746e181a11b7203c40ff41a18b2a06840fa8dc083ff36dc69280531b6602c410b8dab035e36f41c8835707764da469280570aea1f7c096876303fe36920d7c0b1053237140298d25042e36ac10e8dc3075a0ecc6dc8db72bda06ba078cd25042e36ac0e3923e8163014c69282172b59014e6d886cb1b8602c40298dad0b2a4db2029c0f11b7a36c405880630642098402983f507de37146dd828f00ee02e2029c2611b6636c405880630642014c6e2828f221202e412583412abd014e6d88053045236bc13e80f11b7a49046928057050201b4366870525761b4438b86d30e9606fc12c828d0be208bc18d8db4850336cc6d89169233d09861148daf037e09f469280f11b7a49046d880b100ae02dc1f68411082637046e295a504b301b43688717079508a6692820d0b2503c66d886cb1b860eb4058c0530d96370c6dc80b101ee37141d98db706ae34941d98db700760ffc1ca87690d7e57aa058c0b11b72)) (q (ReplayFast.packedGroup 6 0x387c6a1820d1c39004e25392af01f2004c49d801f0fc61ca44888866803f18f432985ab0b660184494401380261f8c49d863d0caa23b424488fe8027003425392af0026007c08984ed061203e434e872910aa21b415c82d128f2078c41f8ea1125d21563c392af01f223b446c84df203a23fa427c4e723f520ce1068e4090433ae424d861926b91c261f883928de312b41e940af895a051a056cfab1e5e15ec7cf409f830a499c0c040218cda559a006c00d11da008405686f100c1008696d802080c73e64730406180c61c22010c0af013e0acc01080611abd1c262508ed88043008405686f18b760b9202fc2b9267d0086057809f00c20acc38480ad130a0034010805f094224a43788377241e208446c8867121a138c2ec866d1b511bc6010800d00be1bc4494405f80be007c009889511e11bc6056805f094204cc07c82e510be219c49986e38a6e1b8a010c6f1001a01840108d9f10f6217c42a884f10663ebc0ef8ec690ab12ac02f94b480432154378800d015e027c03088df109e23c4010885f0566239c7d7930291bf017c25094b4917b12846ac88e48de302b4172800d11da13bc08690f110be1bc4494485f8b724bca378c29d001a223c056806105ca12ac37887098b56357a378c62900c223b4433893311b2522447281e303f60ae432385370bb20ddc2138c990e11008648e8022801b1bc414e888f015a22f4030805f0026008442f887b0b7216ec00681f101f2219c49982b912221b2c32381fb0e4e0cd4a10485f8de20a7446f844100c2004c010885f10f6008ca80891d03d6357a48ec30b0bc6526242fc0ad09560b92378c8ff111e02b4057809f00c6018402f82b305ca12ac37894e510be24cc0fd8e4108ea3c3a42fc061002600846c08f11041a085477392f71ec51bc6031805f123a217c24386f091bf215446f489589562252481d059023d237e46f844100be007c009889491bf12ac49d4895822604ca303c5d90c0d1ac624486b109c2536243dc2e5015921564c280ac8263176429b8ff4815b02b472b890310aa247446f8d630fc61ca402f813101f2213c488887a90ab017c2508138815b02b444a886d10aa2474481c4a7120548a6187833890ab48a444a8854a45310a426c848d264a1f8c3c39327089d225602f958d1129395e056893a912b02b444a890380be04e244ac485112a4a4426c84a71239225648184a7123a488c3c687311222225208cc1191cad25063258664815b02bca7685b9117a02b41978061111e25044998319245153b69158022a9c33bbc764857f1df153662448e68a97b085c6ba4e5f9f32397aa5ac10d02654fe63109427274708fc17f5283809e52d27e7c23923de0bf430f81ad2102473a714c4351f9d0bde31182f71c51384e30f861b0c421694a5e8e12a4273b6c3308ee6a407452416786050c16480a806c5bb070e127c331867b0cfa484a7e1c5af1f85376e277846a9b93185c30c849f201935e62a081c70add29be1878d7925064cf24fdc9ed13f612244f84a65a7464fe2430c8611bb605ac0b28dc894c7298c5328a6e9bab01a40378dd486e312fc2068370a9a312245e354c994320a8c5b054c386060be2a59c2a3142d52be275846aa93b3f24234547b86362bea7afc47508e63d7a0a5c06b02953e66a3d847d08e63e62a3dcf9b08ea3e92a1fc10f08cd3f9e0668fe6a84f10f4a13543789da164aa13c43b0061507e7a584751c913dde23a8f76a8330fd420f52e98a7a4ba46e0460d8c5a078ca13860ca82b07d420791cea80f01240f84d6b853a35aa9f1d56517752cce335866f16654f567e68c1117d2121c5e253d1980e2f7c27b8c1ca77306fc13e822a9c5b0294050850e9aef17842a582370b9d06660cc81970322067473b41999aee063c0cc8e349aef35dc716537b860608e4867497f8c5a138407e932892cf01d49bd496592ca259c4bf455f8a6e078c2af4a6594f613ec5324c0ba87e302a9d2c30105f14e6e0f094d0a0df138c837538da95e0ca29c1c0ab079e132c2668fed0c3a17529bbc3ff23554dc603682750d994d668a482cea6af11bc2398e5c93d3176c2ec89e8a2ef0c2c4d6455f8b5e157a6d8cdb106713b1618791771d894d4696192851d890bb639f879f05da182c3e6502b922240ac961533f8c7a4c8a98ac62726294cf631c85b10ca54c462db8d82a6172444976c7270a5a3f44a764b218f4a1e8c3a2880b16414bae58485d916494ba62fa91aea5bf4c3ca5951db875a476a963c13f29b240da4bac9750df5261632782e4896704fc26b84b292cb259c4b249758dba047a4b3c975130a0c6c4b345ff862619ac3f98ffb20f217fca974b21aa7a54ba4becb2109ba25f2961c30f124125d6189830f12e94b0653a895d036228f295dcb11255b25ec07e8a3095ef03f457b52ab8c7a2afa947c28304fe3c22935c4010e31382694782d090030c4c4004989934a29fc5dd898918352bde0d88e0895532aa457b526381de574a92fc31b27c5497618d8694a4b70c6c3e85257a5c219245764c0397a2300a087c107021e00c2735c18f1cd5209e0c78826900700ec4015241835a56e291fc3fd2ba9002e066800aa46f03349ac521b8c8250da54ac4d3152948662d992c6a1f701b487d51f787ea53828f2c3092771474e27091d2a3bf084492c51c387ee49728a0c3d52281) (q (ReplayFast.packedGroup 6 0x28fe0fd8a3eaab308447a4555183c607844d9554f827a164a3c8c0bd0f21181e2468606a90b0c1ca425419819e5062537c63914dd495e31d9256868b02f41a2459d8bf216727e4c48b1f911f9e06287e69fe71a747f9455989da156246cc30311b137262dd8dc89bab01ac6ea42618c820982382c7050b9d156e314855a8dc313643704095834a0252aa4c4152b053b660388ed88f2300fc3c8509f8b6a427a140c07505010c8616383208b3b19c42ce5515819656f2078c19501e15356aa89598a82f06b4a0b54658bc25352a19c62d28650d1e33783469f43177ca8a42638bc2098a722c81b1c8939067d08e4096ff2dfca325101809e0e3a2b9c01d0b560e1c277853f0ae64404018553d8b662c92a97c10d09de164aa94c67b0cfe09a2a93c10d12892dde5eb84db16ed543e0aa9210a20f06b488355098b622e52a81c5b31775540609c93f12ba52e0625394d893372e044cd54fd8b622f92a76c73128f1536634e8532a98b39a44cc4a4595b6123456345ad95c216b45724957948a256426f8956948b13842718a44a01f403c53454ab9572138c4b754a58b6226a2a51c5b315c152765dd848917bd511653c848d14b950a631d863d159d2c4e2d88ae495472c44589831315454fc609d80e502714f2615c8a9aa06750f45b584e3132539c60d290809c270e24026846a9c1723fc5f7c4a108ca1284819810e975750045f74b698c7a18e456f4a97a11e50ac54b4aab8b622a6654c8aaa95f3185470948ab9c162be44558e70932351145b484d51755262e4c58990a5ef50a49f845018a0213d49e452f3a98a4bcc5c34991a5ee264259fc10d094204ea52bc9eb09b6282a524d4ab1492295a560cb3f061e2c3255bd49d156e137c560549d89b61364558498b89c2137c4c5549b8942483aa49c379167d25aea498ab109c625aaa49c4e109be25a29acc2b901fa0de49ac533fa67e09a25c0c4d717ed26365c0898d09aa26725c0c4e309ae2e026e3cdc7166152462778309021a555c0c2548189c6135c55a499b933613544c554618c6e1a4aa1fc1df1a7950f627084df1319509e393873320155086097834ca7f34aec16953cf8b622f029e3c049009a062a7e9ca3115163f4c52046b589b61ad490d53b1967a17744ef501589da1a7480a51eda3da528c5db51ed89b252927f6c8ff23d937466e88a4e92533fb41a6852d125214ca9c6c5b114254e0e2d88c209e1f178c78751958942118a1a1c0a323290cf619e8342a3db043cab14573802e0e342b985ab0a7e18c400e856d0c3a185c8f6439b84120e6a9aec0a5210d2f5600e85ab127639842b64bb5870e52225a2cbd5168a122c5da4bd5891a12242d88bd4976b16c45da4b458b622e82058c0b1169612245a2533fa84a09b22b9c01d0b5615cc2b79327871a39826a1c3811a854c0e272868ca5ef138c5b44bef98162fba979c4df17654b7e017824088d311941d88468a5b7012c0c552cbaac611a42738506a58f18cc31152af87120f0a94cd5711009313e26386830c45151e7ae8c4e8a8b151c2a252918a1e069c26645458c3a15140878464a3f709a4a03826c9ebb3d7423251ed9f3211a28f4c1ad017122f608688bca3b310c48cc4dc58bba37128ccc4d7258d45a627285330a5a1414486516589c247b28b1d10f233144d68479235216144c627d84310912134c8f49324a247140c1e784c6a23b46fc5fb511b821200c2880c1091f5d3f4e1898fd2a09319ac8244e09885203f4704844ea1ef13dc2458afca1e30c0cab750598572520281cc0f91e6940460ed943c85db0c6caae84f5027e0bb44024ff5aa8e3fea490c31b1fa241e43e884f11fea24827dfc4f51f7d3fd609e81c09d7f13d475f4fe1827e135c7f040f78d3a03da7f6c69d06a53f863f990790fad3f5e70b87e28be717cc2fa80b89f9f17cc965840b235d38fe3148e7282e305c425b4d37829a387a009c0131a6e0f541f08d349a9b392471f82171a99380601d91248d8b380401a80bd0d893f2626890109bb7448c134409f89de44d47fe810d093a376c299852d009603d404f4fc3aa3a36a2387c1e126de0a8c3df870f1f85003600693f89f5f0034a4e4967801a259a7d5c00d284d3e7e006943e9f33003481c410f801a043a7b1c00d27053cbe006938c9e1f003496f4281801a0a02392c00d0e49014e0068052804b00340124ed9801a54a2730c00d23b11436006850c9caf00348804e45801a3912441c00d11053906006949a9c3f0034ab44e07801a45a26d9c00d2a05367e00695269b0300348b24d43801a5422699c00d292132660069492989f003488d4985801a44c249dc00d253124ce00690f6925f00347f64929801a458a491c00d223902e600680b8921b00347eb4031801a00c247fc00d1f9123e63b891ce91e349d42fe94688c0f137c1bc86070bf617f470388f891db078c29b82b928664f3a2acc4a911f515562ac855527b1239e03c818091bf0c0c7e748d9847251840fa408f811e4a04024812290ff0034a13887f006122563118771801a1dc2447c5e10d1921ee3368fe08027313c699400d801a248c009486d885236ca433c4f1278d217e7bc8f1f0afe3e4242ac5d9004120fe34e830906a51c261f891aa889b03f49d84023841630da009c01300450b462f085ce80c3465c38483610899004e009888e803f) (ReplayFast.packedGroup 6 0x3cfc0ee8f390e3127c677989f109be28ba53bc64f00c229bc091837726ca569c2ef89872c1218c47e68dc714ee35d26e3c63d0ca240fc3f1878713ee4d045014a77860a13a4a0181552506326419e833f1af529be2ef8631202a35d251dc48d207d28be7898a0a930f57a4327898705ca4d94ad385df00c2371c52e8ed3091a28ec988960714ee05f45378a2e9da7193cb0c4dc78c9e0b9429e93652b4e048c2ef806109da586424296130616098c98883b31af6237400385cd0a56389c0c34d7585ca58449b249878246261c1c38a5c98af4974534498780c211042ef8631202a292409183770c7a582453c8653091a1f8c3c38e6914d11ebe4de85dd149d01860309609024657a44b58a23158e4d942db8ae50c7225c407e83770f5e4c6cb0d95f68f5f4c548a49470883303f4a6d959080c318f4091936507520ed42db83b307160ddcad385df2bd23bb4b0486530fc61f84394873f0f0e1ccc62b898700c20ae4a439623060e586ca67931b257608948e284192b22268424694c4883318f43278bc113262edc0fd816505be4f545d18f3308fa1eba030c987150a29e44af8a4f14ba07ec24686b11da63cdc6ba8f3308323a0487f806098af582431e86530fc61cfc39481230716177caf48eed0c62315c15c94872c460c1cb0d94cf2606371a62bd5e92066582431e86530fc61cfc9b285b702460e2cad385df1dda18c4542895f03f6315c183961b299e4c0c518822514e204fcb074c57949e257c04789bd0bba01ec62b8dac9b8f089498d8dc72575588e4fb959112993e7e2508f9ea07f18f481f9478ac43383ca3c4ef3abee51e45044d8b9de6362c10b8f50a6374c8c98d82bb153525a632987e30e5225a46d6561f94ba4a4c5384dc79e7e371cb0751f5881210548fa55c384721c12776c1232c26586c194837726ca193caf482e52b4e570c776561d8d1609c2b0dd46500961ab2b0cd36502460ed417295a7215d585e0d380b8ac2b077c9fe496992d2244416e5613a6ca193c1729611ab4e581ab07d1c505e20afc511560d846e098a776cd851e2a083477653038d3a4c0ab05c5d90bb6270a583d0950fc218dc3358b0713d236b2583c99b160e262c49094aaac1316ac9b25607855e35eab02c4e50991580e0fc91eb048202dc96455fdabfa273ab00c2370e0954ce03a8071013a02a4a994de9868646326bfc3e107aa37a26b9cecf1ae6082c6bf54b3a9662d7aaffcd3102b92dae5b585dd13ed57f62ee8b08abf757b457055f9844a0f148a755f7938e177455d55f584160b6aaf9c1e1281d57c615495ef921a14ca604cc09177904c61bc8130abdb176455d553f89d654fa5b9c5db0bba2dcaaf5c5df040a569c6bc55e9870e048aaf3c1270265578e2d59172abc32c0c50b55cd84725732a7fd4ff210d577e33f84a722d13ace0ff8eb2a24f18a489355b9ab722e5a579c66d0cde2bcaaeec237299d576e38f8532abb30e2442755d78b9e17442a483d2960717745cb4b0196022c0aac9d465008e1ab25c4cc070bb22e225c9d59317255346a688beaabab17eca0745818a6e1602ae8c4151b81573e258946f08562e7a591cb4709122d3257ecac309be2ae228fc51f09f22bf2553c5d90ced21965918865154d2e4e5c985dd1421573617f81a50e914f9e1898319153517c61bc93e70be1510e26f9442ab971bac05c55c785f20cbc0d2c2f9034a0bfaae1c96515463adc3588aae9807300c50b55b58bb628222dfc54b0b7d2a3e547831b06322bba547ca8f06262a822dfc7710b7e01d4a5e540382aa13a421d83d109993fe605b94029e4f15e42bb8f2696a7570c60d4b2396462d4c1878adc8b8f028c05285f68b7f1dc42e385bf01523fe2871c6430d26438c40354a98cd652a2ad9d5b52b652ec6335866d176157161b5839d1b81570e2ec8b96a99f533c13455c18cde2cc2adfcb7b15660c6459b540f8c52503a85dcb89091a2daa5fcd0bb17f156f612095a09ff31524a5e8ff90bed52c6a5884c8ab730de45e249e993d228342ee8b90ab6b14045fe84f317cd56ce2808c0e9807176c60d4bd1a92e1952381cbd10e06300c2798becab5b39547b482d71e394b8e03d92e2915722ac6934d41a592370269fcd3f04163502455c861041a22aaad5ceff1e5a08346cb55a989c65122ad3c8eb1a4a07e24a0c69b128156962758ffeab47568c2bc857b1efd568e78c85771e49052e13b814aab4300242e74295852a0902accd4bd1fca00242a48ff8a97b173c2e880770ee13f068509067069d35a6a5e8fc11ad2084477354bd9e2252f4769558d88fa1f9a6f0d5d31bc109267648def04923c22ac1cf6d1cb20b5c7905501aa020d32ac0c3e10fb955fe01b8035000555c606281b694e7101c296480990121a4a1e5ca7317ae304c27d83ca94e729cca6983ca9d4313a47505481a4de434c887852a96032c042798b04960f2c1c2718978a65b269409f8bf6a39318ec24591c892db17647894969a90225a426a896c9f5f3ebc9964a45948a4e5a2adc6530fc61f943db855aa50f01d40389286aadf19bc6d64faf83d23eba914c1b1245153ee26d8daca51753ec0c248cf83b6480218bd28b119d0b764af84d714e1046e18b811b05b955b62718daea0c3130c0d39060aad319fc182809ea4d707dc935556783c650aaab0c2a31401398608881091cc1)))) (q (q (ReplayFast.packedGroup 6 0x2eec2468f1327a22f7c5b383df10b12c1644b886714f7178499986ad23ca01c40438a7b1b02505430f877102a247ba565c88709da448cae54a4b90ce225ca8286110bc213b434e883f06aa173c2f293ab09e248c2524d2191609225e19f80611596292452588971de6315e2ec8afc912f42543f08fd10fc61e7c39f872928b23c4c5c485d725d640dc07c8b930a124cb482f91c5112e12d25c9c4a123fd2e1e11c94652c36564c00b801b109e2dcc30f95ff23dd292656590950fc61ca419f886714922c1c7794b7383ea50541e94b07aace57b2524c6370cd60184a2c8b071b5a01845c4961b2b26213ca00931d14924eaa583d4590c6e19ac6d68b8915ff26944c7c98f17752b2e31b833f00c227e4525894501f24c6a525cacb14962bf690c8b08959742543f1872913163c4c52bd2eb27c626924fcc86726665194b0d9593002a006c4fc4a4da4322bfa525c5d92289282e31e8aca867f0cfc54549cb9dae143a4add5ed1e7e4baa19fc0610c9e48bc52788670bc2292c4e5895b141618cc27791bd2b0e295c19f8a4d14f708e446c90fd21e2103c69b4a57a666293684a87e11fa229e45188c571445292e43389cb12b6541430886150bc24794443883f055228141aa85cf0bca0cac491ca23063628c21aac2a909da0c1c12b9555030e42341aa812f29b2248c8cf4a058bc208e48e78d310be6568241fd5050bc213b4183883f01ee4ccc1348293211a0cc48e6931892b72814527895b12d9292618685e521e128ee5278a0b94f2181c52e4a05940a279e31989e6940b255c4b68a4e93f30aa434e84a7027645a45ce834111b1279e2f095a49397018453f49bb8b3a57546d64969949a0de452d486780c2219c4b489878b6630724b4c94b0b6626ec4c389e7139625a42778309090a04349454969a3ba25a49cc87e309b61ca477649e7937618dc33592f325ee272ca344987937619ac3139459139619dc398898727262b3ca3c8a66939717745b98a4b15722e1c245943e9377193c4f4922f1376549c0ef94a3293a34f24ddc64f245e19ac31394a3134a2e446dd9478929f52749cc494b8b662832433c06110ce253c4a58b93273626ec8c08a8a9377167452b855d1381252e0308867129626ec4a790950fc61edc73d8377212219aca44895b289126ee0308867129e42543f187291cc219ac4dd8fc3136926ee0308867129e42543f187291cc218dc33594fb14ca23044dd494f9c5242543f18729129e3bb44f3494fa12a1f8c39486370cd6253c2ee94fb130f299453a942b15ad25a65328a751a7a2b5a4a7ca0509b63cca4a5c86700c2252c714894f15fa25a45c68abf1476294a4b4c3790c0e39ec53d8add29da1efa4a7ca0b13d6181c4fc494b80c2219c52490950fc61ca475090950fc61ca45248a0d130e3bb2433c8671da64e6c4b480612a4e253c583859d1296366cad4896292971f8c4a5494faa4e4e6c2ce8b93129e272cab689ea9da7219c0308e2995062b8cb0a8a1092d3219c0308c1d143225a473d8afd06f22c1e8c08a5295fb460453049698f761fa44a5c65323024e52433cafd2a4e252c84a87e30e521edc03088671cc239ec1bb84eb0c6e19ac24e920f08d603e44b4486790ce2c1a4a5d527212a1f8c3948061129639847694867a346219c714494b93ce27a4a93887312952bf603090950fc61edc79b8afd212239ec52e8379149d2bf684a87e30e523bb42ee8f131dda137c57e947914b13cde84a87e30e523cdc73091451e2626dc26f89b49e6f27cc4f384df1e6727a47894f2faa3a255a779cf13228a256a776ca4b28f22ae2769d1451e26252427189b49c53549c8d18931080e13ac34e83012abe0d3c06a90d9126643f417c8e29058a2fba750ce611e252926979951d149139862ed960b0bb2559c4da4dc7a1f2357a6d9ccb519960834625437385360d3a164c2c906e535d6039807709953266a4091ac956f077c76d4a77810e54d2539c10b25b529be5398532945f18747308f3493f749e4158916922c527c620b929c93db13bc088818a93c3177450c4061abd201824e7c4db1e2504661c583831c0d018608c8061156e048c1bb8ac715d6216456840618c62582403081190bbe40544e780610c9e05f453749cf955a2b1c5118abb25622a6c98d84df0ca619bc07c8dad0fc657dc39f9437027a550c57549cd847e36ca4c3c5dd1e250bc615f82f0909b1ebc5388021149d1c167348b188a3f4054276830502aa500c9418c99001a1bac7974119abd2046428f80610c9e21347e696090232018428f85e30a7a048c382817d0c7a19443f187870e7e08941bb89871e7e30049a08bc6930f2c6c9a08b10909b178c29e81230e0a08cc9b295a70c6213b47ff82e5262235048728d7a8233147c4268fcd0246018428f93652b4e582431e830b1d42194c42687e30e5213a42f189870c62193c34f811928be164a08cc4e9076a48ec6b48349067e0462426c06106163a84ac384e90bc618c43278fff05ca5864b068123090a24ec6d193fe8a3f193c9b295a70a3e0b94b03451f94ee193c0308a6f02460ddc4c3863d2c12147c6e3962113f5147e184863d09d2194c3f187290e7e1e1ca3c884d13e227b428f484d86ee27844f289cd13d64ef407c91d10fad147e31e86530fc61ca4a3c87eb0f621cfc4f884db1432273c28f8e15109a) (ReplayFast.packedGroup 6 0x304426d8b96826318a426f81309c1f176c7074e618cd6552a714d2992435383e0f2940e9c1349b4a674e0788ce49541dd4dc9ab2e3c0a4aec66b12b936ee31490729b37059485e495d83ca18a44ae4d43846e21fa64cc5e12912420ca2d83890c3a580447f49ed810e27b25d9c07300ea01c4874826e9107350c4414b0789325224086838919312b2e394873f1765244e16b8912947757442e6487f89d24ffc43f49698b520ebc2d045fb8b6617ea4aec7d9254e503a4adc151218d23061cf95c48bf70bac0ed88c10bf6256c4ae8fdd0c6e4aaa4adc5d925623f722fdc5fb0c1241da460c8c1090a0bac0ed8867107e4e5432987e30f6e158c1bb895b09de51ca4adc2eb03b620fc9ca86530fc61edc2b18fdd0a6a422c46084850a9a2d8c4338969147617846ba830909da3fcca8293c70c2607c40e48e4729e2174c5658a6c91830bac0ed86570fc61ca44ad8b07118135d601793be98af53c46c0495b85d6076c32b87e30f6e219c41f856306ee522451d8c570a9a0bac43381db16c6195c3f185a701f2555412f886705d615345b186570fc61cfc62b830903b6256c4604c5785d61534433830909da4f1c0f881c9039a00bc44381db16c620fc9ca865321161f8c3db85e12a0a279c6bb85630ba653c43098969081e17cc37583d2976740dc7da956a92b715342eb95ed107e4ff40ed933312b609a24c4c9891c0d2e4e1d983b708c52d8e0f682ea95ff176caf94a75827e4302530cf9d0afe3cb2514c537286526ce11c95c6931308fc7204747a0be1d1c94d48678a9a219a4adc22512b5258e11c80fb0bea571a4aed3fd2bd9255631e905900bd219e2d9886700be076c9fe805f03b657b4460492195fa26ea433ca4f10ce255449084e30bb2017c0ed86272946261c335920492ab48b4490495385764f22490c86709c6176402f81db1375219e2d9895f00be076ca3b42dd878a4a6a02fc06105ba2e4416e806100be25544a9892100c20b744339553180d254e4c4895500c20b7402f945910ce254c8b2896312ba122c603495d92ba4e9a4b1caff1765257607c8b9280bf01844b1898700bd24863368bf680bf254c03082dd10ce138c4ae8daf0cda2fdc433895309c6262402f80f9251a24824c4c06105ba29fa4b1c95309c6018416e896310ce189c33593990fe629fc5ef895d05720c6458e495d80c20b74570495585ba01845ef492185ba01844c4486792c601844d9892110ce018416e9429145225745b1865514c229d462b89551ac62e2262bcacf1ac62b5a53aca671ac629d25b1c7e30fda1ca439f875515c22bf44888b25061e4f749614b1d9fa21ccc130495592aa2f4a530cb1d09162c5252bcacf11422b5a4aec95d133e4b544b7899512f2358c69e830f0fda1d5410c83369453018416e94290ca61f843f687330eaa28a45708b8924524baa514d42912ba25bc4bc93fd061e55d410586ae924326cc030896310ce018416e8c1d00c20b7433a8b6315c22bf49758bdf12424cb4a6b8bf692434a3449080f90e4e502a4dac38908d526ce03082dd0cea2626327949d1311258e175806105ba2d5a02fc2dd00c2017ca55860492ab06c415c863d061e36c4107872a92a70b7403089a492a30de42284867970e27a2370d1c7207a4cca19fc30d053a1aba16ec33f2a3a0b74527433f867e0b742d982eb12a218f432987e30fda1ca43aa956710ce1b84356933301a20a748848c57066d1b862d989b514ae1b82433c0610c4e2bf44334951943e57b48a24949895a149a19fc2dd05d62a8431e85b3146e383cab342dd867e138c2ec8955228a16cc79782dd12a2258c84a83190fc21fb4490875512a6527c5c38948867f17642d9855b06f226ec78991450bb216cc19f939b170e29824aac2eb136654742718954936717648a28d750c7a17642d982eb1376156c6d681e106f219bc4d98a39170e28a26bac5d905d6451450e4d37844a541a62bc30d21e117e6a4d8a708ab7189c2ad85fb0bf239ca51ac4e30bb24d6219fc627146a4e544b1833f0ca52c1633587d895fb20fc53f4a578bb617644da4605a62a17e4302932292b7256c4b64a4d8b5e3bda4c5c5df1315292e6e4900c949319bc7f04a2b8c82429a4fcc4ed030905c626b8170939f138470448ed8c5a23b243fcd7510fd262e05b92e8929f02947b1489781a23b62433ce17145520fe2ec8a4e8dc307844dd435596321224588433f89c63f5a175c6e10b66018443386e1130e0bac19f8a7b06a90cfe327806110ce1b8419f82eb06ab301c59294a30636228497d433f803a4ccc11c94650556006c747854301f650545b985f31b02055c87e42eb8dc2219c030864f067e261c2d982ea867f17842d5950523ca20fc309860f0c223a3c15483551f9e2b2c2e9852707a6169401790a085d7219c37089e7067e01844c589f9129e18dc4f382430b622c9452b94a31776269415d8727063603f47e8873320f2410417594a124d6497a0fbc1f70e311b8644b86e1067e45144b6c5d91731225e370806118391b86582833f0dc2315c44b89cf15f9225e19f8b050dc2292c90c8b1e8dc325b444b86e1160a42543f18729067e219c0308b25206e03e4a978b9317be04f488e496d9496018460346e1960a292c31b866b067e34dc62b896d149a1b84524496daa3a25b269bca4b00c24bcc6038b910c6e)) (q (ReplayFast.packedGroup 6 0x3c247f3c2751fcd40d602580d11af609740f7856b1f41172e0688f0b00fa3c741f995b11d4635bc03e8f1d0176454c3bd43459e420d142e58f1b206a37bc8a9c0d122a540d679090351add454e785827b04ea026e04d8f24a06b01f478e83f3017645f48c745cb80fa3c741f985cb0efe1df435d876d206a3c2c0689053810237ba81acd6f24b201f478e83a922823c5a2e5c07d1e3a02ec20d83d91bde0344ad88f0a868b01f478e8f2107e60d146f780d11e16172c6b78ea300fa3c7405d877b80ae1dfc3bd86bb01e2000403245cb80fa56c478e4345868a3a8a1fdc6bf0f0656c21a2c06900fa3c74790834501e2015c6b7434581761adc8bd8d6e853f3884060c22d1e3501f605d80d31bde35bc01a806500fa0302116c16302ce39fc073933a82b74e1c73f409b8b923c2203ec09b0d721b0435b871100fa3c946b78ea301a637bc06a8f0b014217247848275068a091c0b18167045a39fc17393f102b5030606a8f1b01823c641d68d6c8183026c78f86b70ebe01f47928d6f00ae034c6f780691d46035478583f70f5a34eca8a846f0aea3c548a98f2081373a8c03e8f2501da02ec20b80d51e16034c6f78d6f090a026c71083ab0181026e35e86fd0d721b0435b8057197a33040b591b32662414c0da81b3068a136c14f8f090b9240d404d8f1a81db06540c98f2124823c52060cf190d7a1bf403e8f251ade015c75180d31bde035478580bb01820fdc81e8f1b0a4a49049a68f151cfe0cd48c540c18d6e01a4a8a8f1524823c84007812b1c8501f66b780d51e1601f478f821d076e3c8a040d18f1add01f606a8f0b04f635bc02b80d31bde00d40348ea3017643d435b807d1e4210040ca876a80fb02ec06a80d31bde3a8c9668f171ade00d487a8d7b0d721b0435d80571e16020473f8167031e1e441a2807d0ff6030478d8f09048638841ff804d1e32172c2e191db03dd020635c86c10d6e4b3478b80d51e1609ec6b7805701a637bc01a80691d4602ec1fd95150ed63c540c88e4301da02041ee8f1b09861a9c0b08163068a0bd47844081810201fc123816324a23c221fdc3ff07f63c6495e8f1aa59b0354785827b1ade015c0698def006a01a475180bb074a3c641ff83b121ea1adc3b581911c8602849b052cba476390a88bcd79222d4a2e3bd938e98d331a43464d4382aa08e4945426b8bc20c2c138826b010e350a95dc1ab23354aae0ed9608a54f192c331529ba7522a228e2d5650e4e408483c91bb2bf2471294cd52d267d4a2e46f9380a40718ac901526b9fca4cfa934c5e1238e08e430f95a083ef0b6c79f84f903ed3ed63188fb4a4cf4b34aae525f8cd6513a70bc62d1c2d397e062905c9ad3163c14c9268906720cc6b4406380c6397a92ac46f10221d943cc8494911b130c446516d80da45b2916cae90bf62b82914c4ad0a0d27864f08b98a40b07b45078cb4a3cb4f1c0f551d1822223fa507ca0f138a078c4df4a0f938a283a8b2c64b2915458e0f381e91f8545269f49036a27f05f4b0d8122a247190c16d94e70fa144760ef944aa21316c49fe50ff83b60baa15ac31b216d093e15a824ea1d353cc8b350e5a0662d5a86bc2a31405431e0f481e70061416eabf80649b5713dc82d49c99b5627226bed5131ae335c410e82151e1935c66be82131ae14316066841ea183017403783f70d9936761f0875b8d861d6c3b18357064e0dfc2ba90d6947b1e0c6ce49ddaaa228f40ef89dc9b273d6479482111b2542f62da913ea0e72d5c4d281b1180d3ec621a8ed3110600c443f83a702124b2a7b0c8eb0b452fe638185fb17572fe45d58be29ebf06240f74f5b89165032288ced70a213cee8f7861f03e934de3048d371b313bfe8a7898b24953b3e31681df26513a96315943487cb18a42ee87b70e361ecc73d83e504a515860f285609cf318b49944e51821a55a48d64bf5821a2fd2726c5af0a6e160a132c04924ce3ec413285229c7309540f647478fc61f843cf8fd10e8d35ce1f783d51fdd359e0368e78801f1b6c3af847d07fa003c99b4d49807601949a280c51d492fe65d58bf89a8f3d7c728846f1c9920ce4198e391a8e082c6b984751a91351e6b384751a8d38e67678217042238e26a5cf051ec2082c79d4833a0e611d471e88331a95018e9ab80629acb359477f8f5b042e365a6b2cd651afa086c76e50a788ea5722848d5611699359610c821d1ac9423605b90e49e573bf46ca820d1e55422e475936d04cd41de47f8466a0e735cc770506980ae01746c3505f88020ffc7bd5059881217da81fc4e929611b3e20a86cea07b3c641fe8f20a0670a8c506500d854637127f6c5411fae377a7f0c5b711c6230468991ea9f5f1504277810d1f5d3f760df827d1b790e162318385021d15062f1854103ce15c27ebc61d275a23fa704cff11c113f0e275849d1fda23fc1c284629f6b177c80a4f6386ee076c0914f378a7a5682799c4350c665154a3f4a2fa64e28ba1cdc1c707353cb64d38f2d15053cbe315862d14b93cb607e8bbe9def54b4acc4b21a72204ea583d5692a822c1a53ac80d0d29203e18984f514ea04fc59047cb8576190426e866b027e10c45c190c50bca1e843d287cb0e8a14d4407495d8bb62572779c2a313793bb60f090689db313bc08892831e693b4e08883891e690dd61e6838106e93a8608895d89ce7) (q (ReplayFast.packedGroup 6 0x4d3a04cc35b06ba1f4a044d3450d6e1b6c83186bf0f0600ec00682730132022478a90c50a323c8420891e88113003418a928f1c32058c0b38def04ae022203fcea30256390c0c88d6f00ae3c74066808123da32f41f887e708fa11ec79082c1009e0ed4791801d07f639fc03580050d861b9c366841d1e160bdc6f7803502ce01fc1f18e4f248e21ea20ec00d022e09e4792892f1e290bde6b780571d4604ac72181911e3a03343f3847d1e420b0402783b507f639fc03583f1000a1b3413982f6800b3c8c1c88d6f0ec61aec8c780651bde00146b68d390fbe568c14790a287f73c8c6b78057269a069c78d83fb0d76463c6f78d6d1a7205dc83843fb803a0fc4006877f218209cc05c84151e4a42248b6827b07b23c2478592531bdd0b060958e431d463c746b783f1072203340068cbd19823c5c1de803b268a0d5c8d585ab0d6e1ae435f86bb0db61e0c20e8def058239fc0bb871685831f9c23d847f0322015c066806b01c2418c35282c10a721f5438087352b5e0b6a1bec00d07c20d1638b8dee85ef428c69c422d8572509c48841b38dbe1eb2040c4a11e3e020478e822d1e2e483c1dd8d6f268a1afc3c181b31ae6149c78d4241870e45ca116c10d0942020478e800d236e37bc6b780351e3e368c79081d587e614546f641b38a3a3a8a06bc03b268a0f541ac92fd0d71020606b8f1702923c6c1ac8441001a043438b8def007e0f741be875d0d7e02020a4c00d01e5035e00680d701e7100c21240d7801a0e9478c845f1e3e110478d80d71e42101c21240d786be2f347514095823e39fa03ed355231d003606b8def1ade034478580951e423a8c03e8f1d01e63c24006825d1af503ce02b806d1fcd003606b8def1ade015c0688f0b012a3c84751819500fa3c7428c83f3001a187c30d86210176028c65f81d504820bdc1798e7f1e2a01ac19a8da081af02548a08f208187059c751409b87c242a40614095801a01f478e80bb1d4608b404a8f171ade352401d86b70d721af436486c10dfa03cc73f809b018644940da8def0a2603448008f0b095a0cd40a38f1501c206ca04dd10f01ae37bc75180f31cfe0594710800d01d2025404d949b222903ce04a8f1700fa35bc6a486b70eae026c0068f1d014203cc0ae93870291035e04a8f1700fa35bc6a486b70eae026c751800d1e3a02840b380d71cfe3c6c079815d095a4d4a04dc09b1cfe058c04a8f17001a3a8c116807d1e3a02ec6b78d490076460c35b86bd224a37bc36486fd01a206d47858513066a400478a84ad24c6051c0708e428137058c04a8f17001a3a8c116861f0c36188403e8f1d0176028c65f8d6f00ae35248c186bb1bde034404d80851e160bdc95e8f091e360fbc9b84095812a35ba116c19303223c540d9d2631c8502560d980950271035e0b5822c8183209c73f40959d4606cc721819100ae003403e8f1d01760e9c78c83f101ae03440258f0b01821aec9b88f0903aa0254037806b1e3639fc0798052812b003475183a71e32035c0688f0b00ae06cc721819100fa3c741f880bb0096030435d93711e12075431080a1068a3c5408b8f2505e6552407992b7012903060068d7b0182072c91e43459d460e9c78c80d701a23c2c03e8f1d07e206cc721819100ae0cd4a8a86f722f655c20d9c00d014203bc0934149895a4d4c78d40c19ade463c2cb400d82923c7c0608def1d4601f478e80d11e1602843a48f19001a3c9413d800b26c2390a006c07d1e3a1d2478c83f1018237bc0d98f170096052478f8d6f1d4603447858345197e0fec87a800123be14cc0068f148a67015ca8a928a87f701f478e87491e320fc40608def02923c7c751851d01a20fec785400d814a028404e910f03fe44f427285330b0a19fc34e912b098200323a4c1b31e2e03046f780d1053f0ea46b641b382923c7c6b780c11bde3a8c03e8f1d0a3a0344785834506ee026c6a486bf0f0650646b98f251e360dac8a8858d078503067518d6f006a052478f834500fa3c7428e90f50d721af435f86c10dfa1e0c7358e7f053e3c5c06083d90365030603e8f1d01760284998807f083638841f780c0853f35bc0a48f1f006a43d435f87830d721b0403e8f1d0a3a0d1405083e1018635cc998829e845b08b4710437182ce12b43a48e7e82930d1481a83711e323a8c06bcdef1ade00d403e8f1d07e202ec3be80d70d861b9c37d876f0efe0a748c786b7083a3c5c0a4841b1cd60f6473f81b39c4e3c6a0a4c06900fa3c741f8805d017632f4289851b200212b48a983d907c63c6c2618e7f02ce063c0d981490ed60c448ea515381760284998807f23860a7a20ec3f107c2107281ac34506e2026c78b80d1076a35b204dcd6f1e3202ec01d80650d7e1aec3c1807d1e3a3a8c0688f0b07e2017405d88ad083e3c6c289934d1cfe01ac0c7811726e2026a1b8c3af06e2165e6f780d11ad90dc605283a71e2e01f478e80bb07c2454c7858d6f206a42247928fe51e2e01f478e83e1068a02ec65f859706e23c6c1f7841b22f7144c716515380fa01e414e80d6868b01f478e8f21068a146475143459e420d146f791419ade3a8c03e8f1d1fb240d63bf877d8d76463a2e5c4ad25910d161a28f191e42172c78d8d6f00fa3c74790876d206a3c5a3b6cd730efa1db48a050359e3601bc75180d11e16017403e8f1d206a) (ReplayFast.packedGroup 6 0x39fc0c78165090a105c1e281b5076201944138f170d6e1aec8f3875f0db603cc08f915d1c8606ac81e415b807e38840b28f1f02b635ba079c00d0e4a100c01f8e210dce41ec0798f0b12660a346da40f3807e388406e818f0dce051c256800d0e4a03cc792819b0367149c78c419b831e01ac02e83ff022d03ce147829b1e1603cc78a415b807e38840c788f71e3a03143fd8f170a1612b44134115895a142a089c03f090a04d2079c0cb220902662898ea300d20ff402e803f1c4200340ca80bf02d641740da82730df61c9436e81a31c8611f4a924095807e388401e806907fa017428980dd033605a475180bf1cd6455c82e86f9048609cc372814720f612b4173822714da4b7c784407f807e38840d581a71c863a8c73f81651aa500fe03f809503de026478b803f1e32045472180e502b63c741be81b31ade03cc08941b3a41e14ac0d5873a82b700fc78c809502b60eb412b415b801a025403f87171bde1af437e81151c86144c7518e6b025748ec73f4115822a07bc09c4113a22a37ba061c03b21e900fe04c81ef1e3e025403f8513007e1104275846301d6030c72184751a8a1e543af86db001e1eb408f8f2102b63c6a061c07f007e02640f7920f1e2e0254289800d27b63a8c73f8d6f0076031403286bd0dfa39ac1a2403f83de3c7c04c8f17012a003438b8def01863c6c1ee803f1c8635bc3c8918f00fa1adc23787571e42470c75181ab06e100fe0618f1b07ee003404a87171bde026478b83dd007e0d5c0f78f1f00fe144c23a915d0ec21d943ac879906fe219c24a40c3801a025438b8def072207bc78f807f0a26044c7218475018640f4751812b243e39fa095c9751cd5044e0f78f1f01323c5c04a8d6f231e1adc3af88111e421a9c09540c3812a07bc78f80991e2e01fc289847522ba1d942c88799023e125473f805f01ce4d7a04cc1ef1e3e025404c8f1904ca3c748bc8def01863c6c0d98d6e818707bc1328f1d1ade02548bc8def01323c640278f1f231e1adc35e86db0dfa1e640618441022603940738e431cfe11d408f40c383de3c7c04a807f0a2635142488e4308de03940618f2084cb025400682650efe1aec38b905284cb026478c81ef1e3e48dc75140999ade02641d28f1c813309946f7803501320d9403f851301e60f6478d80770816149c6f6800d07e60fd47908f250a0a17cc1d140f3a31e1afc3c186bd0dfa02f404a807f0a26106c1f983ef1e423c6c061d38701e639fa04cc095001a0d140728e4301ce39fc03f8513074a35bc78e80c30131099600680950e2d07be253807e82cf1bec35d93451add02560b38f17012a37bc75181771cfe063c03f81630a2635bc01d8197818a44340da4167812a37bc75181771cfe063c0b1807f02ce0e946b78513018a06d437d86fd0d76065c7408ec8832f544465f959f04ba09947858f09207a43ea0b3c0951bde3a8c0bb8e7f031e058c03f85131e3a03340da86ff0f06059c78c83f1083d059e6b780951bde3a8c0bb8e7f031e01fc28981631e3a03340da86fb0d763a047649129053d05261d88f1e8133065c01a80bd0102463c1ec86b70d7e3c6c36487831c9e12b496483ed083d025604a80bf1d45025603f80951c86058c2898d6f1d46354c3be86fa812b026404a8d6f025739fc03f8513231e1af437e80f39cd63a8a04ad2cb090a045409c4081a31e02f48bf407f80fe052404a8081013304ac78f4081810201fc04c8485077e101407992091bdd03ce0408f23003a025404c8485077e35bc78b8f1b06b201fc3c8918f017a0f7435b87dd25ea1d5c121854d0aae3b2402681ef1d463c240b382470bde39fc7858f2503460a3c3f74081812a35bc04c8f171e360d6403f83ad1e320fdc0408def231e0f7403e86b708de1d5c79083c7080e06ac8ce40819e3601fc1d68f1907ee026478b800d012a35bc01d805700de01c4040816302ee3a8c73f80c521ea200c0c786b71e421dac20381ab04e602e2040c0470102436c04acf1b00fe00347218095076e0eb478f8f191ade11d4079807d068902567218f1b012a0b061608f1e812b01fc1d58d6f1e320b5403e87ad1bde1d946b68d390b22025483842d580fe0eac78c847d05aa3c820a2c40700763c6400e8059001a03140c88e1921a246ac35b95a30d921dac92082731e2a02e418881a7028a39fa16ac07f080e003421242c1890a04e212bcd6f231e35b469c90711bdd03ce04c8f170076058c3c88def02ee3a8c73f890321e902560bb8094813301fc00680f31e3601fc1d28f191ade0ec478f809922f237bc0d9c07d08de06ca04cc07f1d460e9478c8f1b1ade0ec478f8163013206ce6d18f20813311bc0d986d680ff01fc09c80e501321f3c790409980fe3c7c78e809902c635bc75186d72bca1bfa04ccea31e3a01fc78f8515011335bc7ec8195019a1dfc3c0877b0d761bf48c78e812ae237bc1508ec920e23c2a03fcf1d090a04ac7518d6f1c8601fc78c83a7075e3c5c79193450d6e1d5c12b8f21013239fc0448d6c84af4d1435f87830d7a1bf4066851907e6354c7f7816306f90266208934d034e56dc78d4089a68a1ae43ac86b70db6007401d8f190322015c066800d197e32f4660806b01c2047c8318649011203c43b58f2107ea0fbc7928f1b125e16641b58f1505aa026435281b9006201340858ec906fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fc53c848b264a1f94313886b2106326442640bf90d602fc53f886719322c1a05fc0bf01db177ca8f40bf950a03b45428639149e29c433684d5017e21ac1c38fed2bc61ebc6d640bf949e1354336864f150a18e457e80bf1b5903b60768485149e483c1bb879d070e29fa076c0ed14e255e40768a7114fe550443340ed949e19b426a8a8b0c6e03b457e946881db2a2c8ee87e500c212b4313886b22c6213206ec1fb0009030632b91dd130d02fea418a88815f574c09a4099810e09b204acd9104223d5a044d5771b21020631682ac80ff0a8c025c31925dd00de0f089b8805b00b40078037141a29fc0ef93fd15c100de016800f1dda00dc4de803fa7fa271a01bc00f005a3bb42ce85db006e290477989bb007e4e54329403f8bb61f8c3f487ed0f6e1c6c1f2870d0eaa39ec1298223216600ec0b68080806f003c8c0802d801e07b44a5922f05ca16cc15790e5156d003e15794b303da283c1728eda801b55cc6b140059d4600140078f1d0a3200b478d800d01123c5a006c00f009637bc0028f1d0a32065401f8e21001a35bc03f803681131db46b7400f800a06540168f1b007e38840448f170086003c04a83ab1ade3c6406280650d76430204acf1f007e38840168f1b000a022478b80951cfe48ec160409581ba0594257913b265e1eaa007cd6f017e024c139803f1c42022478b8043005a3c6c00283f9012a019435b80c11e3246ac237800f1e3e390c1db80af01323c8c785801d004a568a060c03f1c4200341d58405075a3c7c7918813003a390c05c8099805a3c6c0d18841013102fe0498d6f007e38840448f17008600b478d800507f2019435b86bd0ebe1e648ae8f1907563c7c28b9242815f003413c827504f63c547848f2500ea42fa04ac5910d7a024c01f8e2101123c5c0218064811305240448005032a00fc71085171ade00de01b8196811300fc710816302d645e46f7407f82c646da002c005007e04ea002c0051e41012e01f8e2102d6040a002c07f005a3c6c0258f1906be0fdc02e806f007e388400683b1076a3c746b78f23019a00dc032801d000a1adc373875f0db60e54ad1892f1e2a064ca8a95bb1e12259c0d381ab1cfe390c06e816520f6386439e811c80ff00b478d804b1e320fdc02e806f007e38840068f1700fe101c1db8d6f1e4603148d590d1003a568c35b80ed0ed609cc05c81a7035639fc7218165028901fe78b802d1e36012c78c8f1d019a0f546b79345147a1afa025c02d1e360e9c78b83ab1e3a03346b793450d7e1e0c456403da522141a016cea3005a3c74066803d081a012a01ec0891d4600fc710803d1e32149c95e84ad1cfe209c6b7403d9ade00b478e83f1007a3c5c1ab805d011213c475180cd007e388402183c5197a33049a291ab0d6e1d7c36491970c8a01fc289851b269a39fc03580dd031e0594080814720f61a84a378431057614e480c407f805a3c7401e8f17268a1af437e83f100ba022475180cd00ee00fc710800d00fe02e413980950b1239fa04ac06b031e059472f40899d4600b478e80cd00973c840ca8519009606d40b18088809700f40b38f16805b3a8c01683ab03dd00f601f8e21007a37bc025810302d63a8a025c02d074e089a01ec367005a012c01e84a1071d00f601683b500960034045926f261e014c01e92c909d2025201ec03d005a0ed41d88f1d074e3c646b780c9000a1f1c1f88f2300960034045840d081e3c849ff8f252b46168c28085ea812b00b41da800d24de4c3c029804b01164b240a980be807b00b41da83b11e3a0e9c78c8d6f019200143bf83f121d500b6057803f1c4210340168e7f007a006c1e98d6f095a209c751403d812a3c5c01e8def001a022c0b18ea3007e388478f802d1cfe037489d86d9031e1ff478e80f30356044a05fc03f0b250256016803d1bde00fc006926f0976164c8db402d807a37bc00680951e4200b40b191a7270d00b60168f1d1e3e0254790840d09864b2478b803f1c4202fc72180db22761b543af87f1036502fe04a8f21007a37bc96886a6812b0f140168f1d1ade032404a402d997e003401e8def005a02be79083c51d4635bc0628094805b130c0d3888d057a00b400d854902f63f5404685e1239e148c842403d9e3e00fc710800d00f200f475180bf02d603040818f21015e39fc26181a70a161c9478b844b0256390c8238513269904ae26186a702c20c148d68342815f3a8c0608f21007e38840b581031e3e03740c78113035603cc36c913b02b63c5c37c850b0dca02ba079c6fb01e503061e28d6f017a025678f8f1b007e38846b78037012a075478e4099807e38840d180c11d4502560068403084a35bc09583b31ada34e41d291291e3237bc04c80951cfd04ae2898f1f007e388401b8f17295e112c03286b70d7a1d7c3cc8811092e3c641d68f2322e6540a081c03f1c42040c06d8e4301ba04aa081c03f1c4200f412b8d6f231e1ae482a810308821fe4121824900a207cc2b382651e16091c8648f0884cb177c006955a8493090c03c800d1af6493412442579e3a3c5c8c18d6e844f3a8c0f7cd6f03de3c6401f8e21018a089c35b86bd0dfa095c0b1816b1bde0af42618f21001e4b2a12bc403001a10942898525036a06547904227818a00fca8c8e2083df00fc7108d6f006e03148868f191ade031401f8e21006e) (ReplayFast.packedGroup 6 0x4d66d1813485831a6c7f485bb0d36199430c82ed06a61b2416080af12823fa42f7824303da1b345738c1902ce0ae42ed8ca320511b3633582430b56257456f8081083a2e3a364c4cf08c647b22f7c94115ca0bb416080af0d36199431a86170c36250436481e30b4e4fd4402872720f217bc6078a070d862c7c18d914b044a20f416846c3a82a473c89e91c68bdf0b04364869b03c602bc9fa872f0f16169c402835305da199430d861912821b3491186c3142a2f0c183946308ce483c4d595b30bde2ff4ae6919916591b0e16086c903c602bc2d3880527ea1cbc3c586cd24460d4c17689410d2a486c92e830d0daa07b44fa86c303dd1b5634d86651282186c8e38b2a8d9b0d4c17682c10d36199430d894117ce27fc3cd86cd0fa256cc90784e917422dd451a89968d9b0c3418d91c7162d1b264a08c168d87483c283435386a60ddc16080af0d363fa42d589410b76284c98f8c1686a70c1c34d950085db0dc44a08bc10d360bb4183950085db0d4c16080af0d363fa42d5894117ca284c2148b950b76305c0f282ec86a71a6c4a083531fd110762ee8a1286a72e542ec85bb182d0bb61bc93e508390b064a08a84826b1a6c296868b2a0102be4a082c1150a03e405782c112824f4c4a082c117821a6c332861901f2538c160894113520b044a08c2101f21a6c332861908ce0b044a0905723fe56cc28384650d0e538c09a8617172a30345fd82ed16563504a0a8a13164250ea160c135051b25040d4c1fb000a43e49b6834a826b288c0d4813501fa25c209ac135158d06a607c80ae826b1a6c332861901f2119434391ff20ae119ca718a2315d6185c30d894115b6141c3168ad112e2224c55d83cb15aa35043e580b7014a2a6c8db8a052876271a057c3090d36199430d82c106a604d4057828d247606a400b950b24a64cd2360ca2101fa25ba057c69b015e0d3235cc31315351ad60ef89fc8d4f40dc58f401f803e34fc10b82111c351a9698b8d888c930a8c50446398572532c18c92f10416448a2fcc677224e1cc49da45f3a11e2c7a2f8c53d05a23cdc2e392988bdf2ff42188be68bd70ae483a89108b7f14dc707459d8c9649222cccd9b1161165e185888e8b13128444145858c7a15be80b87e528564aac32945678a6e559c0f185af1b9d158626884f5294d155e2ec84db1b5114e608093fc8a6718f45be429f90360a7a03fc64300fd0526ac2814881330c2c04c45239a4a445a28dc05b1acd14062ed856089774da48454491870e3fb21bac43706e9120e18589ec88ff0c144ad441d89be25421efc4e307bd106e31995a481cb03946f0441989a6464a074c0e926bd102e29d90bc87fb13bc5fa43fb86162eca1fbc0bf15110c5e18b91ec86930d24af843ef80ea27321f5c66b0d690f96270841887bf17741f543d98bc2570a1ebc54911810f1e26f85f086ff150c2df411b8c92046a1bec6990952551a1b8cda323450b0617182c086bf0c4c69b43598c7a512c18c81db06b10d76847835b83b601821acd6090d5d0d1616291fa862b16ac9fe4311827e408c8fc42f781963f72173c30313650b561c18e8285831a6c1a642bd816e0f4a156d4f10d0e521214fc11d227d0a569079475109d09ce611831316bd09b614a960284cb16d49534257aa5a4482129c8eb20a209a2124c0fd2405091ea95856e845f129c6d14227958a296ca3c89f483e71a2c17c82fd058e410a0f7d53b1de9075627185dd0fb106d682590c926cd06ce09f91c482f70c94973416da0960f4a0b5d5591b09059e9cd8a1103be2a0a0b0ca0f1941056e9a58a65036227720a4cd812749051e346861505f104ae2f980fa8207190427b8429090e19ac3158e0d10da39843fa94a91ff6064c066879307ea0a1ca86848281e707ec51140bf828a2a2c51880bf0636288a05fca23151603cc08185df028a051c31b8a31017e29740958a71085618c431380611dfe0f140a490151482056c32995e30a16388c298415b8fc61f8439f8da71fa234da0a3ca8b025629c4081815b23d617940a38a8b017e29740958a7109a60ddc42c8a6882b70f145458145146204ac081863101e60524a82826309da2904112830b00c2149c12e85c902b642543f1873f030e04f48fc415b8b563d84a4a414995160514518812b14e202fc52e895f027e46ec3d287450fae288a0a2c12b14e2040c29e814503ea50548e785e515164b240a3d5e329ee4eaa079c1030a7a177c0958a71017e297453c944501e64772095c0bf020618c42ef812b028a0c1c981944514f22a2c52e8a4f09be4e64534863709be216427b83df16cd051653487af151619ac05f8dd114b904ae545866b017e297452784df02561ebc807412b9516040c030886b023a28c40958a41017e297427893df100104ae5348a8b148221ac0818061023a28c418981e703d23eac31b80bf14ba122445086551fa629e43f185e52c0a1cfca9881f8823b14f40fa81e703d253e41e8803082270ddcaf14103817e297453f8a6909124c943f18787045e293a079c42b0e8d02fe52780bf14f2136c079805f03b6040c089892114fd044e1c385f9022602fc1b18a85267a1f8c31c8103149e29e426d86270cda29a47e48f5b07ae1eca089c387022619b42fc41138f5e040c52780bf14f2136c8e48a68820703cc4338a7f02030e1caf140f394d2)) (q (ReplayFast.packedGroup 6 0x474c43444b980d601bc25c87a3101613ec21884d700da0c449c294d717060c342f290f110e91d2618188a28ddb192c2da886e896b3fe4aeb41718aaa120c285806b00de01a425a8917118a06c40b88431120d12d6035806f06fe47043769021096a1cee487850b8a16250a303d1d310e1142e24188bf0a1619ac035806d0aaa13748e086ed0dea41e48fc88db0c0a22a414f892a8c0b18a455345558002208a285c5e1127a18bc000848300d601a4285881711721a6427291d7113221249be87430de6474c459920d01f222bc27181728a171784335893d0002142c181829f0aaa234448c85d9103a138c314806b00de01a43ed86770eea1bd41f4817306ee0de407c884f176d155627293f28a1722a4035806d23f21d0c3798869127a000403580691046247c8e988ef241a224407c902a87cf1a6448f437f890622fa0cbc4eb122a12748b7956322f2142c29691a51ba90006000893c82f3126444140018906000445f8179032e249441c888914f20c64252419782f222fc0cb83e7106e221442d837f094b0ae4acd43e79122250c18c806b00de12d4849955c86ff221418c8916832f065c0bc88bf00ce1d248f6891f10760dfc4a1886911b619ac31685dd0fb50dfe03780690eea250c448886911b60c64321862d0bba3fec1f390c285df192c9d9419780d601b40cb8943117e22a417786411201065e48f894309ee24020bcc17900d601bc48f88bf1286243c25a84f50f46202c9c2889082f3247c4a188bf00d601b46a1817882ff0dfc0fa4179915247e418989010e8a29d204bc085010e350c0a6815104724ccc09586e706fe3bda000c8fd0ab205e421184a529ca13b434c851302c614b4952817f02ee0004446802f00d201b42ef85c3204a34bc6f28205041a37aa000c001012e01bc0348de3032e34d20bfc4a508464a9434491ad21a6005c27686990a5a069caf34179894a13b434c94990aaa14b40bf8179034e48e4099417f89da1a64252852d060a5394302817f21a6005c3e781328c0b24d4035806900da37346ea8fdf0b92372c6ec857f0af2374c1d68dd68aab13b447d4553a586210a2a8c4a9015d153e2f0823918ad120e49e83ef895602ba125c439086a10dc3738483006102c62fd855107de02c48f68605154a1ceca4787e30aaa153c4e9824b13a9153e3cf88670bf6189c3038b35154210a4006875715de369c2a9854f068e28da3abcd430eae2ce2303c79f10ce17ec2ec824b0c0e2bc46a187571685181e70b8a388aab0fbc30285510bf62cec1258bb687df17ec2a88b3d0bf61544433873b07de276c45d8c9887df219c27786050aa217ec39d8607060a0fbc2aa903113b115562aa88668eaf46fc3ac8fc48c0f176443386050aa217ecaa9908315e518162fd855110ce1cec4eb8b37116e32645a58b410b66181a1f7c30511920fba2aac3050aa9154643385510c0a195e2fd854d0c9e00b2302c30b0aab232464c45518b661542125c63b049612248f14551a3da219c2fd873b0aa217642ad83790cae19b42aa87570c0a03e43ae92ff13dd1d766a18bb08eaf26dc6a18a548aab17642ad8379228a155232bd1ed1b5e29122aad3952ade28b22a8d0bb0cae1fb43aa87e11fa21f8c3c391ed10ce17ec39d875d0eae350c2a88b8d157e2dbc5298b7b170a0ae4734855522b115468f690bb0cae1f8c3f687550e761f847e8875d0eae3c4c2a88a79143e51b452345518bf6219c6a1830b0cae1fb43aa87e30aa24f649fe82b715622acc8988ab48aa319ac95885fb0c4e076c2a893330dc20a7415b86af29d21f54adf842915611d5e2f0886706161cfc39485fb0ec22a3c195931d066e1794278829d1aee1d5c580921914c51d8655f8a53161a233ca15475d93d627944e1946d13c51d6609e83c51e751d5e18584e904d64f1c43f43ef9d42500c0aa83ef1a660bfa3a4c305086a500c0aa82291db234ca39dc5fb0c9e090c2a6802c8d4f1a9c53c470180ea01dc05480ab1c211bfe40d85e3218e577401846fb8dce07c237cd0cd04e11b9e01785e10a961b9a37bc0750dad1b9e11b86d68dcb00c4699914c8dbf514c0f846d9859a0fda36bc5cf16ca174a0aec01700a2515479a815c8dab3bb450645f38be629e2366c05107751b2629b85af15fd1b0e970925717d90b8e6ce91a0815f0b8c05746b5838e501a34dc5171b91183610380b7104917be475936d04d10f1e20891510b721fda1b8c1df03c62832176c1e30b5e36da160c05b1aa103ce0798a84851b176457041a984124e2c87c94c2826b43640bd4037826a00dc533413583c61ad2072cd7523c244ba057c0e50d363fa4176828d01ca02bc52780e5151629e433582c10a6e1a6c3328fe90b56185c30d894109b61b0c57f89bc815f0b0429b813501ca02bc34d8fe90b560dc40d4428d81ca1a6c7f4828d05db16ec53f428d826a0394314828d248a0dc45118a8b12be28c453c84dd107e28aa146c2c10a6e04d407280af0d363fa42d581a994ba10a41e38a4e826b29a4072c2c1128206a434d8ad101ca2b1c2148aeb0cd60b040578fe9026a0c044a9860d0bdd04d609a80e5158e1a6c5688aeb051a02bc33286190d92489c56d40e5851a1a6c332861908ce118c0728138851b0bb434d8fe9051a17be2dd8ae0851b0a341604353a39e2a6a176c377058202bc2af81e32861) (q (ReplayFast.packedGroup 6 0x2b637780ac8e9313dc31c44b9833e12e239dc53d29f23c3a390c31905721d5439886b3066e50ac105900a8e3b51e491a90b28e3719b48b846ef9e4e2982370c30527e51b6618289888da73ea428b8ebc8da328fc50e46ab8fc61ca4350d08f27f118ee27d90908c0f07a403045ad94e629da23cc1ed00bd0b0631c884708f223b2000c0010581040e00081028aab000472f45538002417229fc0012a29045e000811681e300040784539800256ba285c0011e610046000801089f3000499c44d780024afa25cc0010d5512de00086a0891b0004369448380021daa1fdc0010da10a9e00082a687cf10540ff43d9a6d217ba1c2cfd7070a11921bfd27307f50d6e1f785bc86a351ec5b0432596b2524c5a44311878a1062178c49b015d0a7e86b8b4e84b314e45d6848d1a7909460598126849b0a4c03a8d5c82f716f42b583ba81ff03f407f9223153a4ebc3c6417395c2301c5ef8a0d0916370c69e417192a61b6202ac0fd00aa0b4a0accf930af63dea08ecfa71e52084c7ac4111880e585a084c309064a05340bd8185030e3b0c87e406f894e467a036c5af283501ae7b1920280d318ac8aa40678cd64032025ca5112c201ec4df402189f2179c9d540019286000412680210fc6224499e89350a86012c402874f27d609642f291cf1075012e454806d049a2244000873d00421f8c31e86530e6a084caba402180d2076c08880670d5a4ccc12880210002017c043835b0caa121412683331a861b9c14e83030472120c2f2828f2b8e187c0fa898510fa012c47a40678e7e093403580670aa62112033c06903b6094408880210e7e1ca4000806726fa227c43a863d1f962444329848501f258241bf88670496538a034c06f02221ca4000824d06660c0c034884310f21bd4166888b056e51dc4b185ac80d31ca403484d70222178401080010c7a50ac32985ab0212219c431853d053e14fc5b9410982221e7c084406f8e7e1ca4126806b02e60562034c25102221dcc377824d0666019c035806900de05c46a1811d05e20f9c43191d3103d0bc603580691096474c40c41718ee61cfc178837f07ce181a037c06f00d61e7c8dd84410e5205c4a15888484a301bc035879f237604443b9873f049a0ccc000805f0aaa0f9c31d41118222094441d886903ca24aa128c1110e3601a4036831104a2176c49541118e36000403081db02210c46394850a82b32114a15887482230934034806d2a2e20ea084c24d066601ac0378d431096215c42d84d528d50086434873f26fa22a4188879f0e521c6c035806f00d201b40ac80210212076c16982cd01f2182c42781110972094425b88cc822301ac037883106a220da084c02102b2000418887e50f3e1ca438d862700d201b4030805f09de4fdc084871d226620c442a883682130c14033884f02aa500c08881091a664e8c018402182b2093400083110fca1c6c199862700ce01a403683d900c2017c2778305125644cc41885d9004220dc0aa940326ea4a0c6998ed72a1d0f66394871b03b650ac43c84b9105d05663948311049a0004199806707b2350c02f81db28aa0b3415b91ef238e056473888f887b3093400083110fda1d54394872103b61b8402f8621056e187c16783d920711c8639486f50fca1e7c166942b0c161c7446d80010c4e176401088848e3b01ac03788d506a2242a37ad13f03b60b3415b84b5853e1e9a188c311096a231a25bc675096d12d618884b500de01ac3cf91bb0e7e1bbc126833300d22334425937d23a6226c6a188188c7723346a1860791364df442544b58c0e12d441881db0e360934034806d2a2d181e495871b049a01a494b8830896b01840004311800212d4188860700c224aa303c7290e36076c25c850b905a50ac417431180de01ac3cf850b23761cfc2aa81db0621155612683330002018402f890b1a860dfa188c73f0e521bbc2aa942b26fa0c44445817d10e915563cf873f049a019c0368863108605c47e3811d1089142e394800111d201840ed84d790a250ac43e44b980d201b4ac544b58fc23f443b9873f0e360934000806900da17641f3886710fa23d47e393eb113e1794241883503c20942241c24d0666178411c90f11a8612d21a8c4d5096d093600088bf06a20004126889125623f2c32995e3070e23bc244890086b7000431e863b1101093645f824d06b50f9e03780690bb247f21bfc86326fa22921adc00106a317ec495424d8fc61ca4126431180d601a440a91d310f909364348891049a00020b8c06b00de05c2178c73f00d601b4188884305e22112188c73f26fa1ca40008875049b0d6ca154197847217c20b8c8512376216a000c483117e00040b8883a800300040ef886880030a8c2aa893d000201ac034806d049a1c7439090170de647041a891d306220b4c444887d01f20f9c946819686a30a8c034806d049a060c3a9884304b221c2188c2b900d201b415181df06a105ce9be855282e3142c000806b00de01a41888917105605c447a91bb0f4a1bd43034171927a05c418889250d320004415850b122e135c035806f00d2241c21884b70f4a1bd40b980f9032d0c460b8891f06fe24f42aa806b00de01a4036873b09ae12e43ab874923f20c443a184270de605cc07c905711dd1d2649e86990c5e1d2444784eb11c11d5e39d806b00de01a48dd87a50dea) (ReplayFast.packedGroup 6 0x9602b8195004a15543fc8c5504fa3162012c63302c603f49af8c5f18c2416c28d86b6801f18cc00682af056646248f68e2d2242090c8c687a5190230d46598cad18a614643ee87f914f22edc1f083e304910036147860f0c2242ac00386310c5e16f44b482e52775001e003800d001e0354068918907820ef424280250c62184430786850c5e1a046c7879d03a61694747402586ee18cc8f680d101aa029405086310c5e0aac3d38c03141e1e6c61a8c53185232a46568bc51d1e463c1f885750d6e1d7c1ca8399086649d2007c6110d0254b415880250c221a04a96800f000e18c430786150d0a19e431786131d1e3f3c2d28e1f140a074c47590a10ba600640178df707a601540459107034e2d74a1083be80ab546ca604025801e0034003868300aa1edc0128d210f5a2e043d540558f36090c68886110d0254b430786151c3e281402a85750b4a426447590a1196a33640dc80c101e2340c13f82e9045631fc38a81a724761d8c690923f18f103c61a08cf6818318c43178b2703c628ca02ac62f183e081c7f28ccb0afe348a007c6110d020152006c00f000e1844340800d007a0156a9682b2807b129c31886830c221a1433c8681125248c45b182eb069214146ba87910dad003631880b1180e00341bb8633256218c405892f70caa1f8c39491ed0c22183c30a861300aa0ef420b8b6709e21c0c6278403007a299c56788b528f226544fe82292a360dfc3d28a96807b18cc958863101624bdc32a87e30f0e47b480e80f90c664ac431880b125ee19543f687550fc61cfc39491ed0d061a143408613082e2d9c278870309ee13245418f2d15c6062c0aa947927de2ca4508920105d60c92006c633256218c405892f70caa1f8c3c3803d00aa18cc31880b125ee4ac432a87e30f0e00f439f91ed0c2a1a14309800d2682114c5338be3159e2f2c07c80fd132a08a4881903f2b122c5202ac633256218c405892f70caa1f847e887e30e5218545cf8bbf14b22b0c450925d28f20c3458791c713e5003e3188633000e028c05080a501aa462471683c1077a47b42428377256202c432a87e30f0e003c01e8055173e2efc87b85b10bca50e45dc40558c6200342298a6701f203f472b8994807b18cc8f68631176e39a45e9400f81aa029405086311b1e4e7415587a714ca32d2003c6310c2218cc340952d000e42ac84687ef0172462400783d7007a076c8f083c3090a03043f187290c5e18c401686151b1e0b9c0588a97245d00f6068862f0c6200b48c48e2d2156017c340868504de08dc35686830eb216b443f400f8c221a04a9680072156423405c91890fde03443088681007a076c3c885cf29ea38b40078c951896317468b8cd91996348402b918f04fa03c435b400f8c6218bc007824301a203fc3358c25184e01543fc40ff8c5e18c4917863323da1a0414e86830d0a19e43128b5f01fe2cbc0a3830d16a63f8a07fc62f226a308a01ecd8f007a328410d8c3c807b18bc17240078c221a04a9686830c2a1a1433c862f0c6600f48c48b81094e27ec3f7923122d20f5c50284f1022206ac36b8133000e1e4447580f9030e017c5d28db30c6218bc9178b2f0f8e46645ff403d807a1844340952d0c62183c317850701fe3a3c7e7812f074e43640f68a0f0fde143c6408cb30a3232b21d3c62f0c221a04a96861505562814597862f0c6248bc31991ed16a61e341a3412f807a18bc3188c1a81ff00f428383330c62185431786330f3604bc6048be1177a2a0468e83a719ee312c68483410076340c8e38c95032603fc892412f807a1844340952d0d0618c4342862f0c662fa41fb93d5178a48b43c68cf71a3a0ae465a89cf025e428c98945078c5e304201ec03d0c62130e0588c06807b18c41998633007a130c67b83411a063254058819325ee34741d38c4b1c023422261c6330c6202c497b86110d0254b430a862f130e48bc3a98b6305d628140ed885d164900f601e80b10c6618c4317898f245d00f631986830c621a1433c86810c2633dc64a80b125ee34741d5812f273a31a4208803d0a0e130c3e5c16518fd0156317863317da2a345e4805518291f1e31789ac8dc31fe43ee83e10491009605a80a5016e184434080250dc11ede308868128211eb6308860f0c2a184c1e78c4e8e0718c4317870301622eaa3d5c6310c5e2fe23d3c63124e6387c0f641618c6218bc0f681608f4b18bc172879d0d021a14308952d224237740e9820d00091e76855862f05ca18c40f68ca113ba26c4a758167063233aa3cdc6310c5e48123c9c62f1d1d1e463188e388f1b18bc0f183f68dc31c942e644fd8c6207b4227ccaf1992083462342cf846654b4867416fa8ae504c0b7428589da1b8208dc319057210a416787270e5e1ca458e878b0e9e113c19c84e106321cd43a788052016046c19b938527d60a1406584fd0aa51e0639086768eff18a42ed944c8efb13ac1c2477b860605f40cb42c18606065a06fc1fb28962e9c3b58639108e0b0411682a1054a179c06f84b883df07bc77c471b8c5a50b480b871a8ee70abc76d476f858a4e8a3b6c0bf1a7a57dc8ad426b83b609aa3b5c8ed0ce2159a3b0c66d296d1d763f1872902e3193c0b84759830e4acc0c54373851e0dca1bfc37f1c3d1d5e07c940b017d1d4e1558b6282e705cc05f417182e202fa377c06317ca)))) (q (q (ReplayFast.packedGroup 6 0x337c0198c5b04860b8a007c0010c621a1434080930002003c0128c3a80730144889400f843a000431886850d0208640498c34801b112c223927e800f0034003821d001e001c00080258436327200ac8eb04d1001e00383b71896003c01e40078c221a0401c800f000e04bc6574007801a00540078025022200f41d98007008a033435b875f01b2000410b80ff841a32ea022c00f002a00340128111007a0ecc0038045039e419a066c00121ea321410b8c80808b0004342868104d2011435b80cd01c318c43178a0f05d600b2022c29707661d7c06c804519a2334c40883571a76335c1ca8cd5035a0ffc03b890d07ce336a06ccca9194e0d5c69d8811072a32ac65983ff00ee038465b40458ebe015c00081bd042e338466f835726c612dc23a80d92ba631c2012c00d001e000401283ad01e2339a012c045077e15d400a8df32a4244f401240458aea011201cc40308121732006c00f186a000461d8023001e30d400086310d0a18bc3408c3d11d609a400682e4802b00e400a83b71895005601c800101fe0edc00a40ff8072003c1db8cb4807303fc2ba800f0002044401c8c9d186a32d465483b3000e329c1ab80cd0d6e1d7c1ca83ff196e163c0a3c211192d03360009191193900e608880ff0aea000401c8c3b189630fc62183b300ba31041ab820b186e163c62683ff072a1d8c0008c3b019a045c61940cd832630ca01cc111000200e410b8ce0807300e41d980cc807303fc0888001077e00e410b8cde807300e42ba800106ae085c1068cbb0b1e33a41ff83950ed21afc87a8c84825f0004623821719c9044600783ad189600f601e8cb481ff00040228ce71896003c078c21719690356121802c808b18c431785bc800f001c620804518690336625803d8002005610b8ce6801f00540074025999a4fea007c0010c621a143408093001e00f40124055800208541098c3a804b033407c80250b561844307805504061692066c0250002033406a8c3b042a32ea06ac025019a03541098c3681c31a0c33c829b035a57bc1f340d5843a0092066c0010c62425c616821d18c5015601286310f25009600086830c621a1433c8681004a0eb46258ce700aa31a484b80718422332a02ac025001e00041d683ab1a3a4d2407c8c4b19ce031c02a857d026648ec3e58c9480ab036c01e8c78804b009402a80708193000431886850d02024e0e388eb012347ec0f6407180e202449b48cca812300041088ce680e3184430794392232169202ac6310c5e0edc2de8055001e024431881ed24e6000434186110c1e1a1433c862f0d02425c8da85a90df210240698425246224bc9d040558c62003c0008055212e04a4637821118e1015600783b7026600f6318936b00021a1433c862f05ca574c1a74025801e18c43178c431882312c1ab83b726d616f46238575004a30bc0948c2d260a11bc3e78c48804b18c49b581ed00021a14319868108ea4c141cb8c2d0eca46d49af85910df2047c0bb8c30801f003c676801580a218c43198d75071d003e00086310c5e337461e800f19ee16f41d6857519de00541088004802b000466e80c71ad24ddc67c400f8002087466e400d96c6283a003c03b0072329a000c001002a01d40138071251249e2000c0070002184434088eb2712173a000c001001a001c318835a800300040068631001e0aac5b18160801f003c0008055004a1a140068679069a001c2ba803d230e0fb41d09501076a321c61e8ced19e233bc06691aa807b1a1433c834d0c22183c09c83af12d20f9c6438c3d19e233bc639958d19e9003e342800d0cf200041a680070c621844307862f01aa0edc9cf90bf02710006003857500aa003419986830c6219e41a080010a2646242538b810a5a0ac401e95ef22d20eb408881ab031a04cc37391b5001e113c0498c37188630fc6178c3105060382049c0c9012603146418c8d191231ac63d80e18376429a064ce810d7a1bf43cc81b7092a323423a8c6a801f31f461a8c6d192e320465280e1018a244a000c00d0682001c317863300020eb41d4858d075e4f546238d071a2a340402b80c9268a1aec0074001800e03fc0c680b5014200341a0857501e204bc21286850cf20eeca10812d0002323c6228cc719fe319c0a38c76800300046198c8b191a032438440019a9e00046218c6518ea331467e814785ae070a000c0cd07e2051c0008cc3235630da0a3cc3f235633ea000c3f1019a0a0c000850b0d6e1da4193839521be3102097c3b50766311c6488d1519923404686805701920a0c1f8850b09061da496c40ff801a001c2d5863101e204bc07f92b10bf619443f18787028e387c0b941478bf618cc308860f0b5215d431886150c260fb42078415189e1eac3838c931892343c6008bbf018a46ac9a040ff81e204bc318862f01fe306a097c00d000e0ebc1d08e1f09f903fe308860f0b5203c42f2863323da18bc6088be918462f14adc8e2881e318bc31993d481834bdc60440558c221a04a9640258d0619e4253822f0a590036006828b0c5e18c43428681005a44840e9400f9922345468f81930a710036003800d231a0abc12182b3224202ec8c48e2d001e1e446ee863126d618bc02a802505ca33d202ac62f05ca33c2012c0251a3614641da8c512b02322a012c3f30c6647b453c8bb7004a31443ee83e30dc1) (ReplayFast.packedGroup 6 0x9fe000950484fb0004981427580022252136c0010a3d0986000858684b30004972425380020cf2127c001202909260008f98847700045f8422f80021312116c0011ccd08ae0008828845300049e04217800252fa10ac0011ffd083600092c48407000493641c380023fc20dec0010d1906ee0008622836f0ca43778eb710ca2a642798f40836b39e48e589b0835b219c0a34193847a05220c6ca9d12fa472a0bcce9f1cde12bc74d4177a5fe00ca014c02f00523f0a064c5df0a7a03220b9c1c90dad059684a8a0b0ca5058631d94c8828f00e4570412fa7fa35ac357412d8802154a088d1dd15e903fe5f19233162903c63ae865480e3177c2918014806701c401983ef169d01c60388a70819b1a543c48d5a813f518c31084a309de1a64ab4809f243a29bc288407195aa30040668033066601c490e88fd09e20a7c97840e185720c6439540d983be0a8c316824f1fc500f6999833f007900ce07080d917fe2d3c56a8033053e30041ac8a7080672ffc31e80d9169e14f42ef807102fa01845388b1b03b60ae42c2830f28fa1d048a58033180103865ff8bf70a12451453840df9da605e206ccbff0bf629c40388bff17ee01840ed8fb517e6096456a40d58a7a177c36b924b057a3bfa064c6d704da08ec92540938a7a177c8a786d706ce0f3400d81b5024501c60388bff15aa30043358a710572024c4ce892d175a035425486990c860364316831909d626347fa40938192024c14f8b4f180229c456a911d1405032603880d501921a645ff40c980e22ffc284800101aa12a406480d90bae475c275826515aa2eb46008a71133a2fec07e81fb045903260498b4f00e22ffc0648a711802037c2eb8bf715aa2c6c4a98bfb03c60c3c3219135205a150c01940df980219c45fb8ad503c6037a064c0d5095209946008a7115aa267458d895317f6190c187935103f608b40b28db080e301c406440db893a1df206cc093169d03566008ad501262d3c53880cd879618e2049c3ef01262ffc064c86717ed024e1f78bff00e329c402f81db15aa26749fe8101175a4c845e740458c5217643028fe31c7e3fdc35986092be900e601c886716ad00e601c898712aa02fa01cc0cd10ce011403880c90632024c94a80cb0c7a193c74790e501f6249ca9e821305420afc01c40cd863201c42f29461100a1ca4327805f03b650ac91740c9a9d2024e3a887e51f961d3418c864f25f62c7415c922e8123219c4d24071808a0c6431e865306564c743f087ed0e661d5419b827b08020c6494a819500b7032c02ac5ed0e961ea424684d700b60b62022c05510ce0c642ba863d0c9e3a3c87289270ca60cac98e8f3903f617843f487e10bce2c9485287c51fa21ccc11c8195022e2a4c16c8d990dba011202ac5750c7a193c747954c808b0b0c99b8582807b08e42f0830305fa1ab404b805e80472aa432783f7164a254c01e8a0d0bc2008a01ec64f01a900e68718db1224610042f681950f520fea011cae116ae008c2ba8ea8804718dc60b8543004600cc8a5914912121d043a2873f0e6e20343a794a10a661a4c8208261067209dc06d840109f100ce11285cf0bca4f8410590e2804718dc97791350e7a4bc420081bd0e31005647592ce801f1e0c24640078d822b0a000c033002a15d400780070c221a040118039000230dc61e8c3900b60154625803d008a310c2c685ce808b0ddc62280cf07220fc419383bb0ec604b49b88c2f032230ca01ec6311aea18cc8f08c4080031a0400086850c6207b48fd81b91aea08446638cb904ea090c01e8cc3268a1adc388822a807b18c431991e0807300cc0008631001e008c6ba8015000e18cc6718c3b199e32eca11805519ce00e48f08cde807315d4000803b00721c2467040398c624dac000858d19d20fd403286b70a3606340938c7103223212019c007000218c401c81ed0392432c12191b100a200cc6718c3b18b6560466f4033807207248d880510c6207b412190cb001e001c0198211198e3154ac08cc28067001c01c90cb039246c402880330c6207b41218015001e18bc6228c371856310402a91a107c2312c363875b0f06310c8fb858d189900e600780238072008c0a38c348047085c0114039800230ec07f8c9c802b003c00086310c5e16f47478c4b00e2339a007c0010c6218bc00785bd1d1e08246258ce701e2000431886850d02071c048400f8c6218bc01c801503da003c61a802586e20fda007c00f007200540128007007a18bc318802d03da01142c782eb0f3501163178631005a07b4308860f0b3e0ed410b8caf0d0618bc3198b8127a900f63188039002a07b40128575000e0ef42c78045007a342a022c001000e508c2ba8045042e32da022c3f5042e32a48d58ca68073009400785951896085c0648cb4802b00940078575000e000430886850d020054625858f189a011401c82711bee1732022cc4504f6310c1f88c410ece0c9a00ac025002a085c0648ca8802b00940078007002a163c1de803901e100562ba8007002a00f41f88001000e508c2ba8045235633b2022c0010d0a19e4317868105ca094c1a7403d8002508c68c93771a09005600086850d0200e400a4025801e001c00086850d02339c671859519c2009400a8001000e003c673859519c2338c01280e11939009600086310c5e00e488986b503da)) (q (ReplayFast.packedGroup 6 0x1c40d80ff092200fc2f08023000e0b0402f81db017e0394a5280de81cb008ca4b803f0bc2001c160805f03b602fc35080e50e62450c3f6848929fa194a07fc007017e00fc01180ff02020e1c93d87e30e521bd405f805f03b6008c93d87e30e52423c3f587b10f3e03fc003829500660b4c1258b19163e122c2cc40ff80be076c00380bf007e178401182c101ca03fc93d87e30e52423c12b40ff807e178401180070582017c0ed80bf01e34e0c8028b4510b9039601f85e10046001c160805f03b602fc9e7927b0fc6214c58840df8d5649ea003c0bf004600f40038bdd159e16c44aa4007807a008c5b480bf01be017c0ed8007090a122407283151585001e02f81db007a34f4003940881bf06b405f803f0bc2008c01e841b00be076c06f848b15ae442460240df807a04443f1872900be076c05f942b15c100fe05f84790046525c01f80df270500fe0119497007e077c9fe8aeb01bf19ac01f81df0046189c06f93fd0ade52940ea950881bf008c5898971157657dc439403f8046017c0ed938d007d0306afb8f392bf9026e05b81928123284c1518b5a810b271c038c2a3155900e62d881fb216a4cf2011c269004603ec2fa8543060608e401c904f007a01c48af8d7516e60ab40a3915f0a8635d45b9823901f607d4a0a83030bc202149bd91fb0092072c3b78e41042212f4129858b1ad9021618182ab1c3e36040ab82fc80730bac0a2402380460c1c2f0803904fa00f40388189010a0244592831b15c1024601e88a117bd021603884c2807301c401e8c1d007a01c4a1480330bc2150c01c80851336026c27d80912a7a194c9d587e30bca1e7c0fe409180e20c6c2598090813700f45ef408580e200f45ef802304fe00cc01c803d00e250a42f0854308620214a9e8b1f0e8e194a042d15f0bc20c6c19f809a807300f40388ae0804701c401e8627155202140198023133600e45718ab9159e0a34a024023810a01c401e86e701822aa401180f1007a50a4373803322be17842a182d10b9a08941e285270b4616a42d586190ca61f8c39f879f01be2644ae7818909f608bc56740f1807a2aa42f0864f0d3e46f404d40c18a8623ac83285f505a1026e01e8b7f0066193c04d8bab018203fc088843101e10216038803d15520214011c5e50312008c195422f969a3f1c58a409b807a295c57140858a860b4447580710bc2457c119822f0b9a0f3c13086190c6a09ac2d18329007a2aa40a385430bc217341e783d105a208bc1198d7722be01c432781631f6213a412c869f0a261bac48680b901760214ace910105ca3d947b48f6f1bf20fd404d426b807a193c2d586530fc61ca40d684e904b21a7c37580b90eae5672130c5430bc2173416888eb045e35dc1948071007a2aa42d085a912d20ea41d6920f04d613940d6852b097e4dfc130426b845e00f4327869f25ee09646c9825500bd09a6038825b8c9e2d8c016422f84b60c2c02f4211860607d411c822e81e31f847e887e30f3e00f40198bab09620f148d785e526123072064cdf1042237d2038c5df2622076c2a1951f0b6e0b5474192b104d201c407885df048e076c40d8d33096a432436b826d0eda25ac69e895680e309a42a185df0b6e091c16a9311103601c469984b5219207ac36b8e4709ca08ecaef95c680e309a42ef951f26224ac42a185b7048e3a0c16a81db103601c486481eb019207e472385e5017e0d54a6893e12bbe09f459140718c9e0fdc2ef951f06aa09a42ef951f26224ac474183770b6e076c038908f05761c9c7e8907929a209ac2f293e128c22c8c18d8fb5158e2b44358897084d7177c8f581f90b464a8411290070a4e3cfca83827d155909a62ef951f1f9a206c2db854304d23c3ca7c85df2a3e47b498892b11d060ddc0ed86550fc61ca43c380bf211e1c1458842698bbe547c8f6931103b63f343b64257a55a0c7c58f424b817e0d744bd40018c9a00020c7d0ff1c29062601e8c1c82e713a40aa817282274e5c08988f082e70c140c4913882cb10d421b861d0bc21bdc125403d807a17648a280be828b1784134825704dd04bea4d86e68163213c019403d807a17ec59e403d973200f490c80be807b2c242d9812f0cae178431b83330162219c24c910b055a05cc01e412f8b66059432b85fb04864ac455d8b9911ae2cf432983190fc61f843f6832b263a1cfc3998755080204bc58492c32aea511c7e390b1031e0bda097c12f0289059643386570bc21c0431385d904d60ab4019866d09aa0d642d9909d02c909ae1ac835b0bf62a8c2d985fb168e189c0b287e30fc21fb43f2873f1fa21d5442a833700660a745e388670cae178431b835f260e4d0c278826a86b72c441acc5d906f2137c2d9855a83fb07f4a374357878a0d362638032838307040194349951e2b0219fc4ef0942092c3738f5d0b1105ce2778e13110600bc2a58172867b2b7c53e8b550e423062193cec11f6d0b76218921b1706201409e879f05ba3cea192c66b09a213d47df87f30bfa40843e6417f82a208e40bf81f50ba202642a188dc863b18b43f942e98856136446542ad82aa13a411c8d4321fa0ab44a78d8085c71a6448a42d99382289c521870f150d0b5e419909085931a1cb0e42a7863a031c15342c3a9ca2f92000c00105910af60008e08856300041b7429f8002165a147c001111d) (q (ReplayFast.packedGroup 6 0x8042a180ff0806186421c845b1ab216947018147209e349c10d8860880705c4336803d28b6051c524929f01264dec01c4201870e0ec413082a700420e5423280f9080608040aa809324fe0fda100c02107620e5423285ab074a0e1c003804f0f92098420182a702e2109497c92610c5208049bd9214880749940e04201828e105c1bb803907be1dd49bc80fe839f04047e281ac809f080405684050b5610242d18403003a013c22f84610a8a382c0e785d4840302b420285ab0812168c05a80b7083a0804093441d876204ca1fac39506990a5614a811085e318a42fc40ad815a0e1c74740ad85e20e1c1fa83a50b560ec43e48343015e4164197841d182e2d5c60e8319040e02b220ec0af0f920d0c197918d040e16bc6b88c2106322d6a20dc5af159d0fee010839508c90bc61d8838707ea0bc453f85af15090bc62d58e8f104203e4178869909d60fec5ab930b18390fee17883fb0b5e2d6a1fdc5ab104203e434c84eb12224bb42d78c2087eb0e1c1f6cae507cf16bc570430f96c22fac5988aeb061e018a1f1c4030de10f76203919c87a708bc06f84f301c90f4626884d502d90f3e256843e879b12b47ea4033899200ca1e5c4cb00650efe2668032876f0f3c019414f829e00ca0abc15700650ed61e88032875f140c01943ab8a0a00ca1d3c4c1006505560aa8032873710ec0194399887a00ca1cbc4e900650e56273803286ff139401943758bbe1dea1adc53d06b50dc63148854813f550404f42cf8bc20b3a1b7c647204d0576026815c8257457c095409b8146026a014c01b00510d7e2f0870086bb15241ba410389b2040a1adc5df1fc10d66181896286ab19bc86a43459fb600ca1a0c0fd26010cfe33a945c867b05c4271814686673e9c23a8e62865725bc0fd89a2863f0aec15c8084862b29e48f88b1e85ef15340f1922e85d750945c342dd8bca0b7216ac81b0e750b4e181834485831cfc394908f2022452a0a9c15300650ab626d8a2a800f001c60d418d800e0632155c0071389012e003804a8553001c3614273800e09ca153c0071ce50a5600389c8851b001c94d4281800e307a13ec00724a909e600393a884db001c581426b800e56e2134c0072bc109860038b5284b7001c5994259800e52ca12bc00722ed092e0038aae845f001c5ec4227800e24fa111c0071271088600389468423001c24741fd800e124a0eac007092d06b60038be88327001c569418f800e29aa0c4c00716bd06060038abc82f7001c5284173800e2de20b8c007172d05b60038b8a828f001c4d64145800e28ca096c0071449044e0038ac88223001c50d4101800e304207fc007184503c60038b9a81cb001c5f640df800e305206ac00715d903260038bc88183001c58540bf800e2742049c007165d02160038a9c80c3001c546405f800e25ca021c007178900f60038ae88073001c50b4023a7fe00ca010c4350065004e065827b0259001e05f8043000e004c01e806103ce181c40d8588802700e40118021002600f403081db1c2a2c42011c02100464f3a01cc03d00c2076c0098b31211e1cc43f68021007a010c003806103ce1784011927b267a15cc5e14021888200f4003806103b6004c011805f06663ed405f80f10026010c01e80bf0046525c03081db048649ec84d87e30fd21ca4386908f16562cc44538b1f153600840fd94a10072088413c82a680bf02142d88023007a018493d87e30e52017a042c0430bc200f429e8023000e01841cd864f05ca0014131825500260ca454c816a807b02140098023007a193c7478c1d164a063c1fb4085812600cc0c480850182004c011803d0c9e3a3c5928b5706264f12042c00709da0212060c013004600f46028b1f1e722b5a049c00709d2021601e8013000e010c18580230c9e3a3c60e8b2507ee2d5c93d831315961f8a021c25b0046193c03080130086412c3268f3301a9010e00380431f6a47b40428023292e004c04980c901822782064c0131e2657046d6409380462e54610841d1e25021600380431f6a004c01185b1271a54240808b4516562f0460685dd09b619bc089405f83b6004c0b840438c9e008c03081db055e004c19495eb05ca001405f804300be3d2410993fd0109017e009802315564ff470a8a9a80870abc19494c91e922a6401fc1fb15d5004e02180330026121401f80610c9e001c0be881b0a7a177c0118093047e08f482591b912760a045ce91eb1b824164209817a808700fc030800702fa05ca009c023000e00fc0be8bd10fc61e1c0099293095a1ca403081db176a008c11385b12796587a009c0df004600fc5e887e30f0e017c2ef80610a7a0e6c01e80e526820f141bb8043229e47ac4c58dc1219641641f68fb900260f741ea80c881bf03e406f800702a219b4256803f00c205f41828093047e0a048f285ab099e13bc5b5939681bf00fc030800702fa0c143b780de81cb03e42568007007e05f4030802326820ddcaf1927b0fc61e7c8dd813d0126432c0c040dfa0d6060202fc03f00c2001c0be90ef0a7a177c0b9802302da370201fc25b0472178400381630046193c74785bd0e020ab493d87e90e1a00fc53d805f01321bea02fc1db0472090c14e82a904be087c111926906821b147a3403f8c9e008c747803d24f61fb42de85e1000e0c141ec82e5067a49f45704007807e) (ReplayFast.packedGroup 6 0x3fc3a7953682ff01bc00b8093031203e427681090b2604f407f867702fb1d14aa183f6822703e400b806f012613b41348593027a09cc08941518c5a00e40b884e304d2042473c8dc500de0962084c66b01fd03de01c82a704d218b401e94790e6250bc07f40178136177c00b40d3828e06cc021408d89420eea006c00d02e21764003853d011a1a1c00b84ef072e0fdc13480ff00860624049826306260aec112914b0d2e1d0c2f287a306221732006c4ef008613b4277839702e20fdc06984cf14be023434380170202068409e866d05d2024c93f800d01f2239c94e40d389da0e5c33684cf09de297c3f99021011a05c4021841907aa4f54a20408d89da0f4c1cb4017812e09a404680170086134c336809900eb00f404083f6802f0fdc00b81df0131005e04c826d002e093c06984ef00ea04f404683d307ee19b4316867727da1d8200bc08d002e03ae26a8170802f06bc34f808d0cda005c07c809d9cf20fda00bc08d01361c0427783052a7e005c0c281510a7a05fa00bc4ef002e0e3451793c70ae1026e04c83f7007a51e4397878b202e1cc4075809b01a6026400385db0c5206b410083710cee356c3358221013a0322075c09b0201034e06991ec80ef01dc1df40d387a20c5c04e409b812e00b40be80d309da0c1433d8109041a02a42a1809b0c360b147e080eb0a5e1b3c37440eb8a4a13b4918409b812e05f407f84ed041a150c33d80d30212221c075809b01ee243429740f78dd2418420a90ef0baa0bd407b40a9815214b20bec24f02f905fe018823f297a174c085c40f0de103ae0698007060a0bec18680990bb618a40b894df0359034e276830502aa02340bf876f01a654e417f85c3077e0e644fc810b0061034e18281550ede13b40bf8621058e0efc03b826a81a339e422582f0815329bc374409d860a05540108ed909de0c140aa817f0ede446c0c2408d82aa027203ac097060a01d4052917480eb0c1404b81870c0201d48c2808d013a1bc41b3836b0776121406883c5030a03e4054825307a62a54a48804281530c140c3918506ce0dac1dd91cd069501d604e9229012e073c70883050e02061430081870ede027405480d301a2066412981bd0c3a47440758dc10b9a0f3c1b4836d00ea0ef47af858f1af506f60e78e1105e60c14300870108fe09d43b88dc10b9a162c2cd8d6c83330c140e781870c0202a4708809d07a60c1417d8185030e03441a5812903320b1c04b86010e021b6406981cf0ede058c8e6906523ca01d401283d71daa3a7c7748efd1e063c047828d4f05061a8a054c097011902761cb823d00ee027405380a90156442c0de824f0a1909ae3008030847b0c141cb817f0ede180423f8030839f0c1411e82ff05fa187ca56417f87360ed41df4075847e01d449d9139024505f604b802c813300e404bc1cf04fe09ac0a68151012e0cb42f0910b29d6420404c411381fe06b4a778170812f073c13f811304d613b40be830504720be485686210dbe025a089d1c7039e09ac0aa813d04fe0bdc3d088070bc205fc87883c50bca46ec0648b4727d6044a17bd017039e0fdc15b826b04fe507404bc5e12216025c35642dd84720bf2135c1cf05ee3ff40e784ed0b2603e40be800705ba09841fb826b02e2010c26a920285ef18848f742dd839e13b41828187039e13b413f910b010e0b74011803307361b9216ec1cf04fe237a0e7c1cf072e055418282391e760a7c17e8077076e153c34f41cf81fe19ac0be80070c520c140e7823923de0bf430f830d239e040413085e50ac1073e08083f709a203fc09e866b02fa098416e90f10bca073a16ec17d04c203fc09e80070c520c3419241cf8d220c7204cc09911f106f60aa8397079504d60738e02822b40847e88543020206b40e783c50b9a179490d80fe811f040407d82dd01fd01ee2148450800708342ef853d1b82000c184812307061bc41bf8b808007083429e85df1b820bb434e800300f606f41bf904b0de101ee3458b80800708347da82ed011e076c29e85df1b8201bc2118115060246e4825825b07c601ec001834526bd01ee134833d00f5045629e85df1b82206c34e81bd06fe1bc401781152b7a0dcca9681f920260d3a08ac13502290bb610685e305ee08541ba82ec86134d941d98122842b0dfc10a42f7884208342f1853d0a62103451d42ed841a09fc183821d23d60004378421d8bc636fc2f8420d800e0984140806f05da0fda09ac69d0269080658280f083e7051c04991d9035906ee07781ba83b314dc19f85be822b02e4180869d06462ea40f9406f822a01bc2a8828c80df01bc07c81d90a4a13b45c041d9aaaa3fcc2768309030a069c13f90d3002e579a08ac0f9128902b61c385ab009e02b43258eb907620e942ce83430cf6076430e80210b3e169408a88eb081245820ecc0ad009e0e241d883a50b56167433e864b1d720d0c234859d0cfa16ac325801d1c16151457c822d041a080c0ec41e1932a25e44cf89a71b562602027c389009d01ee73c804a809f0e1c00382f7009e001c03d81e104c20ddc19e80ff0cd60bc41fb41e184fe0b9459f407b82e2001c027841706ee544401c81e100f6051ca93802c80f716ac1ef807b0ef21c8c971829d043a34b48888d2a809f013c1c380070c5202b420b85ab06ee0ec41d287c906860984930842525f2))))) (q (q (q (ReplayFast.packedGroup 6 0x201ec00d0002279c01c803d02e101860069527000100f61fb800100de177426a866d1d9d0006047803d0002003407680072352098403a806100d62c7c042871b017d01ae047800d000203b413091a9007a01d4030800700d6037c088871b01a901ae006800101da46a404783d304c20f4401e825b00ea1ecc402809700c20c7c33b873100d6537c0bf82cc812f039492d819280eb003400080ed04c2023c1e8803d2352178412d8074811f0034010945b011d0186030817a811f00340108395007a096c000833d011e0c1c1fb83630c5a0c7c13086770e6217841af907d09422fbc1fd823701f20b2ca67408f801a0004076800d04d200f419e91a900d6018425083fb01f205f201ec03d00020d7c1fb862d01f617942a181f5001a005c5c3833d01fe06b40808171011e0fac1da826129f2431a01ec269002e0cf401e408d894210dc47f810f136901d608a87f280d703c40b9816d030228ac0604061831e018453c8145055a04b2021d2b90375000e1ca812a8003010c00182ed011a01d41a190590a7a473c8f5806b00020f8a046c00d00860e1c1ad917280eb010c0018075011a00341c38541103614f49d68e0a811b00340218003070e150440d8fd7060e13bc10e835d1f3d01d60218003001a0e1c2a0853d10364eb403a84a120ed01d6021800d070e01d422e83ba80eb000c176800d00860fdc29e91cf00d60f4caf481f9219608940ed80751c6e04f49db809280eb03e40f9406b801a0e1c2a0881b0a7a4eb41ca8e0a80070034021838700d6000c2f285df0a7a57a40fc835b23d6412c86492b501620f8c25086cc8007003403a808d09d612648fa8002811b010c00680752bd2412c0ed806b06b6177c2e38387011a07ac864912d0396103c08581490162096c07c82a704d20272046c00d008657a4825853d0bbe0e1c95a80b10216262c82c808c80eb003402180752bd2432c0fc407580d6003402180752bd1021e01083f480eb010c2b28569209600341c381f923d6432495a88d301620f4c91483e31f7a3eb470283e102e101ae0068241008703fc335820d1d1e0fdc00381010aae05c2011c0b320750036035800d0486010c0b884df0c56008c07f866b00ea026413f80930202021c0d6407587ee008c064406b808605c426f8023007b03fc3358075007100361fb803d001a0cf4011827924fe020c049403d87ee00b400681470086008c01e810912fd00f6006827900860cf4011806a801b005c021824b07ee0c7c00681892b3600e2006c24b01260fdc011862d001a00f40b884df24fe03e4aa78354810f28ac081407b83f6438a011c02304d1014e07e807a8047008c02181ad07ee014c07f86410046020c04981890626098429e817107ee021c8a49037044a1c9ca5c82d0810f021c14640538106024c0c480ff02022bdc0ab402381fe00f432180970bae0854080830704c2089c069838b0236024c15f831b02264c4414083f703f60ad489190e30bd61cd427885e5051a0b046bb91eb0046014a089c31b057e190c12181db07ee0b343938fd10e6641e492d869306de07da069c2610bae048c74181db05020dd41fb809305760b3483682b4812f0fdc0898097012605c413080ff0086034c7da810109ea057401e831b27aa499a0aec37707b6048c20c81db1521025e0898261060e175c04b82d50b6e065a089c083012603fc021815d02020fdc139826101a6098c1128113229105762898189101e055e12b869f028e0034147412b82be0efa08dc53d096a062c0fa40e9a3f6071ca9440c9867a00f414691ca81070aa404194f3012e08e42f08303267e03a40418ff9061a025c08d815d0472001c314833d112e0fdc30f82d104c217940a390490192035451a80f081d3020ca79916726f5020e04b811b02ba08e418194c305fa020c35680e905ca555a041c23921e22364207830305fa178438080830256055c045801b0de104ae11c90f111b2103c18185e1025649aa041c23929860b1c18182fd010623620aec2390bc21c0418181850c3e0b1c2e9818705fa057417580838142020c701818b876a34ca0aec61f058a188418186ad26f60b3c15980a102ba07c20c3c239030a187c168941529e644f409582eb21564dea0c2c2390bc20c0c17391c71a62028ca75933e8237061408d8042830b178c04b830301da065a08dc0ff08820fdc04b814704f2088c0c4803d27ae046c0d6403382aa00ca02fc2b90c8636c2025c5630f7a1efc3bb8731030a4a8c1ef804b27ea017a0c2c18127ea05ea0bfc2ab052905f619e927f04b606320b4cdfd1d0a05a4712415380560b1480481c9034a380a0a7c2af21ca0cac76340b993ba29940b389b102b63afa043c06f01f213b4113817f002e024c1398187031606140be814f02a6175c13482612b3a021c131853d046608dc12e85710172367c01883af07360d320c3c18902120c2cab483f7007209a402184df00d20d1c3548745048905f6037817f01fe062407c84ed0212062c0c28079027a0554049818722de010c0be8068830f0554049813d01fe13b40848377030e3ff4021862b09be3a942ff877509e20d5c1f4418786ee042401083a7008614c431584df13e105fe07c84ed002e05fc02195691ca23ff41fe849d030a059407a95110a5505fe00b84d50c56044c0bf803900de024c0c481090f66) (ReplayFast.packedGroup 6 0x84231838106ee0fec07c8f5d005a167406488c301b6037c2e382492b1d036e037832906ee0f046be80ad01b5037e000806f065216ac32d800502d6036e4b28aa915321b8c04b40d780de0e540108f5d08c60e04016808d030e0352001c021076e000a06acd33046a530a030c0b5014a02dc203806081a701bc1fd8107072a00847ae908d00020e54010802d011a17846bb80d30c360af47f2867f2089034e03780011aee09d432588dc819300041ca802108c60e042ce83c711c6021a060c00109460e54010802d070a0004037839500423d7498781e70b6a35dc11b88dd0b8e563a05fc001149602bc1ca80210162118c94083fb02ce07b405c812900de07b40b3844129920abc04e8de71c7a358405e803500ca1af43cc81fd03aa11cc289959524ca3ba205cc06f29921dca058c4a3000102be000802128c5028603781ed02ce53241578c9e813b01bc0f6816729920abc773408d811a2fba04bc0971515026e0378a4081330b8c000409780de290451180011496025c53c8699013213c471d40998c860c6457e8a7f20de293a04bc001093e41fc27884f503820fec09e80f902dd024e5d1808f178e01bc5a38bb721ba2b1a047cbc714ba2e8c563806f00022d1c31c84fb06fe0df2042d17313d1020e9b6800480670e5c019407d8c7e19045f2407785760ae454f407589ee3032037c3ef000101ae103800480c31c94043404f82aa1202025c207040a02cc4bb404797ca2b6427b8ae6807b1ae4556401f88ea2f9200dc3d71a25005e2d78aa8801b000433e801b1fd20e5427586630c9618d430d861909de02bc0068a4b055e48a433684cf017227a40f6801f002e532464d8ee90cee0f2439883e728560b645414017855e133c00b8b4d17ca106c8488c9b24bd005e15784cf0d1610c427d8ee919621d847fd90e5027a0c3417d8016803f0abc77581611e0d006e000867d0036199430b839509d6167400f93bb016a1f241dd89490095007e023801b800213bc00d8a4b13d219f42ce83950cda13ac267865b003e115c23092810456000405781ed055e04cc91d804f02b61b2a00fc0010cb6292c00d80af0cfa16741ca84ef09d61104267806f007a03e422c8107025208ac7019391017207b4035801f00c101ae00081ed015e0abc4a483bb06860f7439280bb00d601d49098ee11dbe3ba428b827c80eb00040f680af055e0b5a035ce931d2239bc7188e9902963a7a030c17907ba018201ec03d08cd007e00080af13d216ac336801f00d618240da940f2581007e00081ed015e0abc1d683dd00ea424400f8129106501d60008ee31c3a484c6f38ee11ac201f40948d4680d7000405781ed13d20abc2d5866d00d601d47718d611dca035c76f4075800207b44f4866d015e439403a855d14f101d600080af036215743688a371d9a35fc768406f8002196c33e859d072a13ac05a87c90776252410b861f009501ae93b895e80c33a7474b8d5701ae3a6a027c1ed0b5621840a7855d12bd012e3438dc08037000433e859d09de13ac00d800d0872115c22c8133024e02d43e48e068037000433e86650c32006c023c461027500f695c8132807313d4a6940178b5e2a62006c01700360e542758029001a000434580af26d607c40e181c70392054c325865b245200e47dd90ab211a23740939137036d00e68db90e126b900360008017003613ac230867d005200f41ca84cf0d161a1c1bb80af299e23ac01c91b722f2028c05080a5026646742e5923b0b3a421c2d5865b258e14d4b0d8331001a2aa479588f3181500e60008017003619f4343868b299e23ac2758461005200f41ca84cf06ee02bc1388133053a37a4855908d247646742e5859d210e16ac32d92c70a6a586c0068038807b00043458687015e186c15e81f1026603bc09380a12156022c164403991560782006c66d1c7e2bf45c481e30019006e00084630d161a1c90b846725a602bc00d871f005237a437c91b504e100a652580008037000400b801b149604bc0f8401b8786000423192d3002e119c33e859d00521c5c05080a50776006c1d140298002118c33e859d25a6005c05782c9215642341dd83a30002006e9dd865b28ca0ac200bc001015e006c7ae86870cfa1a2c2ce838908ce013402382c904de0a248c6908d07460eea006c1790d360c9c78284af1cf9001e0f18b248003000400b800d000e05947fe4007801a001c00b853d275a000411384eb0bc600a424e80db0056079c6bb82370dfe174c33f810b07f614b4aed83ab04ce391448a4001800e206c0008007001a005c1c38fae8003001c00b800d070e15047eb800101fe020c1fb84a117de119c1ca80f9045e07ca00bc017007a0fdc01c814703be054201ec0f707ed005e0068007002e00f41c380b0807b0434006402d80e601da00bc26901d60fdc0d6801709f603fa00bc4310cda18b418e8fd110f6005c9b980fe802f0f141488007805a00340038001002e13bc34f829e805b0034003809b002e13bc086849d286e53540d18132804b190481784f109f60702003c001002e020c19e826107ee024c003862904b61f6480b8d28802f00b4000c00d000201bc275803d0042018411d85d70bc2005c2ef833d000e009424e893108c6105c0278377009600e2030c06b04b60004037803907ee018419e81df04d239e2035c00d13ce)) (q (ReplayFast.packedGroup 6 0x3e0c20681ff0a1e002c0d58e5a80133e547c085c10b8a172400441bf80ea055c10e8221000a09dc02e80231f2a3e042e4948d1e8a3db40df87131d0e48ec72c9583033a01c46de42218442008c14c8f948443055c103420b80ea055c007806b043a08841058005040e008c14b8f6c841715fc105811518422a14a658ae48443055c03a822108ea089c08a8c2106322b92113c57f000a088e0ab82070046012c72c4221861a17940d990f102e507fe03a8eb51d62008c206934d03fe143c73a8ead035638cc10384750ffe001210ecf4d1ea61034932821703fe143c0038eab1eae3d240d5828700163922035c157001e01d42378be500d6001c28a8bd680d7055c1a19059040e00142bf8094801f055c7a5800f000e49941a187c91ef641647bf905f04f601ac7ba91850e4a37ec05d90691b0e3abc01a8195043901ae0ab834304423df4109806a844349947bd8157068641647bf827b07f20ecc8348d871ee2031c11081951d5d088601d821d8906439a007c075001e1474757400f9e96033c6098bd701de246c150821d07e613fc007841e843b29e40778c130c722b6a0bdc46f036501d603a81578222055a04ed52326d2362a03ac0751f1a38b40118121042e027410e817b0412548a10ec40d1d6505ee2e885d50cf6185c07b409d99e60454077809b043a3e3c09781010aae048a03ac09d17ca01d4610409d843a3e3c04e8d2502f6548a04ec4f10442217c04e90f9175d027610e8f8f020202742f08209044603dc30b85ce844719fc104809d0bde49c4074422189e208747c7860d0442065c5d780dd81ba2baa110c3a3020235d4857421d843a08847c885770af23de44128004844316ac0a8867b1186006c43b421d816e06dc10394cd1ea1086e077831915b5085e011920a842b3dfc3478f66808f05c4023418f829214b2013c02b004e00643b8823f0b9d011e0178019004e34cc0158771047e011c17c40518c5618b4028409f813e063c55f420f92462a2a04bc09712bd01be0a4806f0a5908362b5822c840310440fec00d074644dc21b846280df01bc5b6403d80de00f2038c06f00e1005e037801683ef01bc6ed41f580de0c3a0c2c06f030902460378090813f01bc1a44001813e00020f9c285000107c6876800083cf1bb400041e185de00020eac06f06a1073e1e38000839b099400041cb8b3a00020e4c06f2991071e4378000838701bca7541bd881600020ddc06f21c906e60379072836f01bc84641b580de4ec20d9c06f212106be03790aa835b459400041a580de0d620d1c06f2a6506860379286833301bc6f4419780de3fe20c9c06f10c9063e0378a8e831b2084000418ba42600020c4c91d0001061e84f8000830301bc554417f80de2a620bec06f13b905ee03788dc82f33ae4000417380de3ada0b8c06f29e505be995800082db5394000416988aa00020b2c06f2421058690e800082bf481c000415da08a00020adc6690001055e7f5800082ab12ac0004153895200020a8cfe90001053e33180008297197400041498d3200020a3c65b0001051632c80008277192c000413780de2d1a097c06f167904b60378982825701bc194412380de2d5a090c06f0565046e037832e822b01bc5ad41138b6a0002088c5b9000104360378aac821301bc15741018b76000207fc661000103ee333800081ef199400040f180de277a077c06f16a103b60378b6081d7197c00040e58936000206fc06f15f5036e03790e881af0b0c00040d38002241430f8617042e4f32060c5590001024e0498992817b01bca0b408380de2d32028c09312b101361bf8528808f1a24ad04007800201342dd80471de2001c02881e3183901465458007800201bc02685b9008e3bc400381e3017a01440418f8a817b0004037804d0b76011c77882af13ba3bcc7a74051808e17946bb8051000201342dc8204800f0004037804d0b7616e40238ef1017a370c53f8b57141a35dc0608f4f2666082c0038005062654847b440c1800201342dd80471de2370c50685e10b72305c9a380dd15c102f6000806f009a16e40238ef1010723747a7820b11860012026cf89008e3bc410d8d88808f000471580468093019417081fc808f012491d8001008e3e242dd936903da01242558f85026e07c40e481cd009a3e1c83085e1147501367a180051caa090c0cf847305a217849dc80090e2a0a6c36e95ad0241011e000806f0b5648ac024923b26d200141098f4f11ba42ac8468f8b29d6143c2bc95ad008e3e1a024c0011c5601247c4804d26d2001404182131e9d020e000806f1c5612ac024804d26d20014333861b1f120abc46e825521563e2c80190b90af22a647b4404d800201247c48e2b1de2086410780831e9d0126000806f0b760124778804d055e27747a78eed20650136024804d00a31a94002404d800201bc02484ab1f0a38ac2f085ef060643e4102804b040e3da40178e55016e3adc1d18f76809300042dd92731aea4dac0f680490dca00c40dc81c9038e3d0c03782431d0a3624a338f4f2156097c85c8dfd1ed202f401a916a809300042558f851d0a0144024804d1b123dcc6fe81691c4a02f43fd40bfa45200b2057c00d06060a3a016c0af017e030405883fb020e0e540108f5d005a023406980d70bc235dc11b80db000219fc99f82bd0c96171a06dc001072a) (q (ReplayFast.packedGroup 6 0x35dc02e8074804f009c01185e500d607e42ef853d26ca08940eb824703b6288c0f5902d06a501ae04485af00d502260118ae080d701ac011866b00eb2b1c037c131157501ae00f80230bca35dc02ec893016200340464027821a008e01380230135009e0aa8023004e090c18c85750bca0a8c0798a6902124bc438784f709f629fc53c95eb03f20dfc786829300dd009e01185e5004e0c6453f81f90a7a26f411291cf146242dc9428f3e804f18a429b802700ba0afc15b854d0046179451889bd060608e48e38d770bc2019606d91fa80bb18fc33587d50e6a2a4a013c3190bce18fc30581fb1526448c6d887390e6e06543e287511c9a0cdc02e836108ee045c3b183928047009c01181fb00c9008e013876b004600fc01382b9084e01ac09b800d08ca118c07c83772552157a033c5212855017e05883fa804707ec013806500be009c29b82b90c5a179403a80670c7e19ac16d87350e721acc3ea87c5101a160c041869508f610c4214846d004604dc736800507f501d62d7802680d710a40414067861a03c487881d480bf009c15c862d0cd650b42ed81e50e5a1c9c80b87bb0e6628a42809225084e0ddc2bc900b0fb2133c2219195026d009e03381230202019c2f285df00be07e411294790e4e41e479f80df004e14f412194bb26c9019e18c84a500bf0ae42f385e90bca07ec03583190c722a4c02f87350e6e0654394873f0ea250ac19b81db03ba0a9403a81bb00ce249c0448b2480cf179403340899b7a3cfa03ac10126c901ae2ba812301e207e41ba822503aa037c8a5928506dd019e99990f1239e08e40e1861f1a61019615c83190c7e0b6c39a87292acd0016094800480b3052c002404d828e0012025c145000900fe07f8004807b03ac0024037839206cc32084f7006a121c3c24035826e0a8c4fb402382a602c45db401381c2532c4238ba72896065402c8012803f02c401188e5004219b4000801f021a03c4077809b09a206d4040401f8046000400f803514122b6c53c81df2896304a01ac023003e02c44728021006a271c50084f325e2286201ac023003e02c44728021006a00dc53484f325e22a2a01bc023003e00d405888e50042134433681df0102512c4f040358a2602c401188e5004204245688a2309e6077c9148ee9005207b2011c023012e18b40ef8035007a0a8c01b81df0e3a512c0d889ae807b025c316810d025a03b4a3c84dd0cd6405c0da87d8806b025c0118035021a03bca3c81490e5a1eec0ae8029022a4dbc09140358046025c0ef862d006a00de4b88aeb00ce2aea01ac0230546025c0ef947928961cb44d7818325c62e62011c94d1402271c4de80f10162003450c863921ba13c40c78a08803f0a8c00f80011411007e05888e5004206cc15189c71de613cc31c8a1880370c0c0b2400f8cd629a45ef8ad1010628042ed87808017048c4d28ae117be437460e400582aa0012004c67f0cf623ac074828b213207da003c1b106810016007800502b604040f68007075a00f40ab8009013a00d46bd8eef009611d46a64005807a001c0078075000a04041d681ed006a0024777847508de353495d8ef48013370c36a400580ea055c003815101f619fc30d800900160e44237801b000a008c20380bd2336085c4e581ab003d008e01e8157001e05640488f528037002403a800b08de11d4111400b81f6186c0a8867f0cf6055c007800b0036024401b8207040a43e430688c31b72008c6bc82151f36005c7be4037807a35b200dc0fb0c2e054433d803d02ae006a004c0fb0c2e054433d803d02ae003c5f281b31eaa002400dcf4b11c6006c2e64009807a055c2bd8577000a230c7ab400782ae003c0058109000e056c2d5810103da00d400480651dda3b6c04889e9244a1ed47e88037021a159c04d403785464e144e34035801e07b4084803703663b6a004c14909e213ec0264007800e00fc0078109006a040400483c51f4100d601f8035001e07b4084800b00ca3bb477a8edb0046085c048820729c101960dd8ae125e2048a01fc00f0212183401f83a3209635ea01fc4130822065c471800f007e04047d0403f80ea003c00581ed03de26c40be8a65063214547b64035801e07b403a81090a2a2994777817b1db5003e01a8139001e02d40db81271af635b4080936a801f00f40358065027200d40ab8d7b007e35b41d18101001e4dac12885f6801f00140b5800f02fd01ae032813924760c0c16e4065827248ec0cb817124c604ac1269002807f35b46bd81011ae900f60d793ba803f0014005803d1ca61e3c7b3801f1ed500f60bf81fb007900d601a88eb007e019409d81ad01ee1ad4a944065840a230c6bb403f835e06dc879403591d612ec09d81ad01ee19ec33f81d301d1002e005815726da001401f8c208017055c6108035016e01940a880fb02b619ec30b800b0ada44dc00483c51315002e03281510cfe19ec00583d901b9019606e8035052e02dc0328f491ea208140e8802f0412040400594c30746012ca0f817280cb00d410282991aee072201ac20701b9003e0028095011215fc96e400b83da059c05c4009801e01740ab807500d60874005926506861f247c080090e4a461482f80bb1bfe36340ff803500ca1adc29f811b1ed9002e03a8157001e01ac10e8007019e0fc41058221000a09dc0df8009042e) (ReplayFast.packedGroup 6 0xca00ec001004a47b400e8aeb183a078c4b69450805700048f681b1067603f419c8175053a005403c937a804b00045e381c7027600745758beb1842307421488ec803b00045758155004a178c00e8149038e057c30b81db03122414047837728561cbc3c58beb135e1384029401d95d6304c076801d003e2fac22689ae803b0094015802d003e0074609930f040a2bac0aa8beb1842121c0fd8031043250ac3938ea70e660cd41b74031a61e081461081fb02aa3b147888b31036e036c0cc811901a500b6000802518264c3c015820502aa2f1c5758beb090e3cf40fd8c208057178c0aa81cd037a061c741867f06ca068486380298a7604ec1148133024a010a012c00115d6009450c81df13c22e640008aeb28561cc4034808e804b47b44f080811431008e065831905721cd440291f320164fac9c2819104ee100425c86950aa5008618c89110e4e1ca47e887330e9e4fac9c291f3066e0ce4013840104f6067c02d401f80022f1a00dc01b0105005600a804a80372fac50080d7002f009c03f4015a7ce3eca006c12f0bb2048a002c0010126020c04d810d089a04b2000c02b000a000409d80148003001400681790c3600ac00081f1030a007a006c021002e001400080b1001a118c7ae84650702008c00d90868047005c058800d08c60e042328f5d00420004011801b815602d40cb86d9026a0014058802b029e02d430d801b0001008e01180b1005600140a7861b00021f2400dc01b003d008e00b80b1001a118c1c084651eba000403980e7004600c2010c017000a00041ca80210382021c47180b10a8e0f040308023884a0d0c02340218042018400280b129fd008601080010606007a010c02b000200144e5861b0029005e002802b0c320056058814e800b00fc00f8001005602ba001c4070dd100060158001002a144c9148017000600a40c0815d02fe027c31485d9005a009c1f5400380020054058812b0a2648a41fd8005002e016400080150162003428992290042118c1fd802b02ba0804716957b28b6023408380030e2e0f04287804d041a080c0d78267003d005e0008513002a48a4010802b02ba13c40418173005a01f4817880d0eaa516c19c81b113310056058800d000204ac00a801711e6008c5c980390041005e00a80b100560004095817309e613dc1fd80c9000a07d200ac0b1001a00ac0ae8029000204ac00a802107f6118c07c8377004a06040bf820f002e1b8a00ac66d005605740148001025600940b9818102fe027c21886450bb2083c00b81e300da1dac6dd87b500ee3f4400a9372804b02c40068513088223cc7d28ebb1b2a031401183b308d63e5c002803b00b20122011c8f3001a00ac0a780230c3202b423140238da63e9a000c00103260264072802b005205740c0817f0046053c0c6861901f2377c1bb80ad0dc6083a011c0010052060404f85d902e600ac0ae817f0c8a18a40c984eb013203940c7803d0b562e4c2138021126e19b405484d5016606bc103883303b648946dd820f0f722c1403b4001804a00ac014815d17ca000404c8bd3159a2f6c5b886290bb253740118b7720910006015815d025600940208bd7084602c400683b308d600145c98021075a110471d8001003e02a407a8717097602cc0d790591b26084402f87971c5e38d472e8e4b0336399202fc2110f2a1e6436d86bd023e35540c780f51cee030c7444041816200340158441029e18642348463000a02b47d38e631b2e3af410880c503221e5402486db2af90096095802b004a0104058800d00b200142358465076605a202cc0b100b20eb4932806280b302c4006802b029e186423183a5015a0ccc7ce4041825613ac072818f007a010405683b301ca06347ce80050665010607284eb005652bc90b8021086e02a405380b3008241640878d77003d0106015815c807b039401583a5039e10dc90b4025813229e404c8b1f0256110480f80590162017c01e8075027e05040a18c1309f600947d28ebb1f46201439485f30d4e0104aa288f680eb3a2c746956b09f611c4239874120362b7201ec00d013200ac09e923b007a018c07c846b08ca0ea40b4405f813207041fd813d01f200f202cd22909e202fc320902f100a1ca435380f900bd012e0ea810c807b23cc18a402b803e00ac02c8149007a012c03a9261078101d633e867b0cfe068404680190056016401e86f925f23264045404b8cfa19ec33f81a1011a00bc00c803d014a02d40cb81b701aa1be4a6a952f011500ae33f867d00b219ec01e804b0402238c0fe80870156029405a8197036e10141ce92af003e023401586f901aa01d48db83cd2a5d012e33f867b0096068400f404b803e0e841cf80290cfa0164025803d011a151400480190b42022404880a30166022c82694b4812319f404680190cfe012c33d8c99046e0af48b0810b0041022603a80190cfe19f4025867b007a1be40d7904d117a04cc22d82bc80eb19fc33e8059029219ec01e948908d60f0c0cc871f0df101c65ef806b83c62e9c18c80272ace078c31c872701c2512c2008733032a09ec02d4015804e1794572813b02aa04440a7867b002a150c0f04065958e040c568405d9aee1784181823900ca43c2013c5e50046009c08085ab0cd62b8451181e300ba271c00f810903da01c436481d9158e11240c5405d8cd6)))) (q (q (ReplayFast.packedGroup 5 0x7418c8ba72896211c07094cb1526100413d82a503220152004c01d0006026c53f886b0632001c54280f3004e438c15f82d51461001e2f18e83030e0d9486381550051000e000800b0006003c0b691ed02aa072c2a68007003a19ac00680db017a006404d8a5d14f229a43bf848709ee26f40048d4a803300040058003001e05b400680bd02aa00740f18019026e03bc041848709ee3c1200cc0010006002c007816d0a9a00740358ac715b62b44afd8102801f16bc2a6801d07da2a140358114801b0004005800302aa18a42a68007003a19ac0e5816d23da006401081e31dba3bec0068009001e00d406884872b6900860008019001605b48f6815503961534003801d0cd6026c52e8a7914d21dfc24389bd0012047200cc16d003a0a740db81af0a1e006404d8a2314f24f0c5344019801605b40aa8007003a078c74a8efb1dfa145c56d944b01dd003676e82131d95002e005813b001a360c33d816e801b002c09d81c7003a29fc570812327a218e2005c007003a4d9453f8ae1182e0ae4013807a800f002c00393650245001e000800b0006001c00e866b021a559c2d78731022a05b48f68605025d002e005854d003a0c64afd80010006007418c800b0a9a0fb409d81c700ca086a005c01d0632002a003c09b298e0072002c1c70276007431a8a8501e6009c40485808007001c00a8007061a4d9400281c70c3604ec0a9800d03464b5ca6181a90462000c00c8d5f26b6048200cc00102a6069c00c83af080e1044701911f077100660a981490dd20dfcaf7400381820584027814d000500369b28005038e04ec0a981090002357c1028019005e0e3c8974007800a071c30b813b001a001cad588eb11860b42003c1c70276036c003400d838e04ec08480079b8e3592002c005000e002e9b28ae0800f00040028a2323da007433595ed1b510016000800502c6001c8f6801d0cd6190c9b2800b0632003452e8a7f149e0de4022400d803a18e427b8070801700048f6801d0cd6026c091800d1b51001e00e8a7915b603bc00981e326ca301a002c001003a00145db8a7915b603bc4d080fd00410016012800b0002024c00e8005000e26643a48970800f0074003945715a1002e000802500a247b400e866b0e9e1ca43d993650016559cafd4025803a288c04d895f21ba29a200eca8b00022bac00e866d0ce219bc3018673004a2f1c598917306ee0f9490189af01f205da012c02b004a03b2015c01d0ce22bac0e3813b183a159c610402580020074050866f0ce219b45758bc71826307459895670ace178411c805d0e5e1ca461086f30e9e06942fa802b0c420b4c09089af1c5a) (ReplayFast.packedGroup 4 0xc003866b001201ac0418429090e510c09740098006001c00e8ad12bda040a001c0010006076c00e8009001a47b400580130f5e02140da944b108e0ddca6581b308fa00da009c001001a47b40048f2f0006076c00e866b0fb2405ca15809b1de6497a006c00303da177c000800303da079c9b481c70c2e144c00481091e5e076c00e856d06ee006c0068093287a10a400a80131de61ebc92f401387ca004a00ac0010126026c1f2812c801b07cc09580151af9002e004800303b6007410d80ef14f219248a340098002288c00181db021a00744e382a3226a2a6c563866b2bee2aec4bf806909be25c43988305059a0adc06c40078006076c00e8009144604345708893000e2b9431f802727c20dd454d40098002000c0ed801d0012058c0058a7f0246249c5c88bbb2856512c42380e12996004c26f872f0e52008c28b878b01c5002e1858003003a178c98781e90342001c005809b150a03cc18c8027249e438c4038609057e1f0c9108a3117aa0414190400b80060c2c2f181a1000e0032004c0011e5e000c0ed801d0cd6024ca1e800928561cc4005813b038e19dc2eb80190e02001a00cc00303b6007409181b901c1002e00181db001250ac39387330016048c006c00303b650ac3938733001604541b783750029002e15c800303b6)) (q (ReplayFast.packedGroup 3 0x1b740ce81c507fe45b2005c02703f60c640064005951600144de80030016044c04d8a23002e2a12002c003000a002a006d3eb21c6201c3048da4800b044c1ba8004801729fc545800114ba19ac00185ab00122a140988a4e8013044400140078202000a002ca8b041e2a1451180f31462009c15f90e280070024511801d01360c640018007001629e40e380050276003a005c00914d200040048a23003a026c18c8a5d0006001c0668a4e801300040018007003a002409b806b158d00260048003000e0074335800b15b6071c09d800f00de2b92005c003000e0074335806b01de071c041813b085223b408a4009803a) (q (ReplayFast.packedGroup 2 0x34003800f0002000c2d5800b15c1003e0008c1c801b001c09140018002003409b800f0b5e002c563400f803e00362d7800d15d619ac037400d800a14dc2d781e300ce1dac214842d085e07ec0f185af0c8e0ae429b837b088a4fd498685a70e4e015c38587350f82087c1b7889d05be00445268e4d018e) (ReplayFast.packedGroup 0 0x12000c0008115000a001c60b806b15c9000e61080018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33282 : (runProg 6 (evenMask 217) (s33282,get4 s33282 0) p33282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 46] [57] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h56 h64 h68 h76 h80 h84 h90 h91 h100 h102 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33282 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5282 u56 56) u107 107) u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1997 7),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2942 57),(R Z6999 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z270,(R (R Z4335 u91 91) u107 107),Z270,Z270⟩,⟨(R u7 Z1145 7),(R Z5406 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2210,(R Z6294 u80 80),Z2210,Z2210⟩,⟨(R u126 Z3204 126),Z7329,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4611 u56 56) u107 107) u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 Z1530 126),(R (R Z5533 u102 102) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2425,Z6586,Z2425,Z2425⟩,⟨Z3477,Z7554,Z3477,Z3477⟩⟩,⟨⟨(R Z699 u80 80),Z4985,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u100 Z1740 100),(R (R (R Z5729 u56 56) u102 102) u120 120),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2635,(R Z6835 u68 68),Z2635,Z2635⟩,⟨Z3692,(R Z7756 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4110 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z5321 u90 90) u91 91),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u100 Z2061 100),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2963 121),(R Z7097 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4386 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z1187 20),(R (R Z5432 u91 91) u102 102),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z6362 u28 28),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨Z3317,(R Z7412 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z518 u12 12),Z4666,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1578,Z5570,Z1578,Z1578⟩,⟨(R Z2477 u64 64),Z6702,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3533,(R Z7594 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5039 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1797 100),(R Z5756 u107 107),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2661,(R Z6878 u68 68),Z2661,Z2661⟩,⟨Z3737,Z7787,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4254 u90 90) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1070,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1070,Z1070⟩,⟨Z2136,(R Z5998 u68 68),Z2136,Z2136⟩,⟨(R u57 Z3030 57),Z7216,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4462,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1250 57),(R Z5466 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2334,(R Z6411 u28 28),Z2334,Z2334⟩,⟨Z3373,(R Z7475 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z615,(R (R (R Z4726 u56 56) u120 120) u127 127),Z615,Z615⟩,⟨Z1637,(R Z5608 u107 107),Z1637,Z1637⟩,⟨(R u121 Z2542 121),(R Z6735 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,Z7631,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5207 u90 90) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 (R Z1869 u68 68) 100),(R (R Z5780 u56 56) u120 120),(R u100 (R Z1869 u68 68) 100),(R u100 (R Z1869 u68 68) 100)⟩,⟨(R u117 Z2748 117),Z6898,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3786,Z7852,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4288 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R (R Z5381 u90 90) u127 127),Z1115,Z1115⟩,⟨Z2180,Z6122,Z2180,Z2180⟩,⟨Z3117,Z7262,Z3117,Z3117⟩⟩,⟨⟨(R u1 Z398 1),(R Z4555 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1366 u28 28),(R (R (R Z5496 u56 56) u91 91) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2367 62),Z6506,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3428,Z7515,Z3428,Z3428⟩⟩,⟨⟨Z651,(R Z4950 u90 90),Z651,Z651⟩,⟨(R u1 Z1674 1),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2585,(R Z6795 u68 68),Z2585,Z2585⟩,⟨Z3644,Z7727,Z3644,Z3644⟩⟩,⟨⟨(R u20 Z877 20),(R Z5258 u102 102),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1937,(R Z5805 u107 107),Z1937,Z1937⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6937 u80 80),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3884,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z969 u91 91),(R (R Z5295 u56 56) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2013 71),Z5841,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2946 57),Z7054,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z294,(R Z4343 u91 91),Z294,Z294⟩,⟨(R u71 Z1158 71),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2245,(R Z6314 u80 80),Z2245,Z2245⟩,⟨(R u126 Z3208 126),Z7362,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z473,Z4624,Z473,Z473⟩,⟨(R u126 Z1542 126),(R (R (R Z5539 u56 56) u102 102) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2449 u107 107),Z6622,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3505,(R Z7568 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z703,(R Z5005 u102 102),Z703,Z703⟩,⟨(R u100 Z1753 100),(R (R (R Z5735 u56 56) u102 102) u120 120),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2643,(R (R Z6843 u28 28) u68 68),Z2643,Z2643⟩,⟨Z3710,(R Z7761 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4118 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R Z5327 u90 90),Z1044,Z1044⟩,⟨(R u57 Z2086 57),Z5899,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7155,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4411 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R Z5437 u91 91),Z1210,Z1210⟩,⟨(R u76 Z2287 76),Z6374,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3324,(R Z7420 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4682 u56 56) u120 120),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5576 u127 127),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2501,(R (R Z6716 u68 68) u80 80),Z2501,Z2501⟩,⟨Z3564,Z7601,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5048 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1847 100),Z5761,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2665,(R Z6886 u80 80),Z2665,Z2665⟩,⟨Z3756,Z7794,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4263 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,(R (R Z5366 u90 90) u102 102),Z1082,Z1082⟩,⟨Z2149,(R Z6018 u68 68),Z2149,Z2149⟩,⟨(R u57 Z3034 57),(R Z7238 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4516 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5471 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2344 u125 125),Z6434,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3382,(R Z7491 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z623,(R Z4921 u90 90),Z623,Z623⟩,⟨Z1650,(R Z5616 u127 127),Z1650,Z1650⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6751 u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3611,(R Z7688 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z843 65),(R Z5220 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1894 u53 53),(R Z5788 u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2761 117),Z6918,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3822⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1124,Z1124⟩,⟨Z2187,Z6162,Z2187,Z2187⟩,⟨Z3123,Z7284,Z3123,Z3123⟩⟩,⟨⟨(R u65 Z421 65),Z4567,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1461,Z1461⟩,⟨(R u126 Z2384 126),Z6530,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3446,Z7519,Z3446,Z3446⟩⟩,⟨⟨Z657,(R (R Z4955 u91 91) u102 102),Z657,Z657⟩,⟨(R u65 Z1694 65),(R Z5711 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2599,(R Z6802 u68 68),Z2599,Z2599⟩,⟨Z3651,(R Z7736 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z909,(R (R (R Z5265 u56 56) u102 102) u120 120),Z909,Z909⟩,⟨Z1949,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1949,Z1949⟩,⟨Z2843,Z6953,Z2843,Z2843⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3967,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z976 20),(R Z5302 u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2021 71),(R (R Z5850 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2951 121),(R Z7068 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R Z5421 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6334 u80 80),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R Z3232 u64 64),(R Z7398 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z484,(R (R Z4640 u56 56) u120 120),Z484,Z484⟩,⟨Z1555,(R (R Z5548 u56 56) u120 120),Z1555,Z1555⟩,⟨(R (R Z2453 u107 107) u127 127),Z6646,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3517,Z7584,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z710 7),Z5015,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,(R (R (R Z5740 u56 56) u102 102) u120 120),Z1765,Z1765⟩,⟨Z2647,(R (R Z6847 u28 28) u68 68),Z2647,Z2647⟩,⟨Z3718,(R Z7765 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4211 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1051,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1051,Z1051⟩,⟨(R u57 Z2095 57),(R Z5966 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7188 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4430,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5454 u91 91) u102 102),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2316,Z6389,Z2316,Z2316⟩,⟨Z3337,(R (R Z7447 u28 28) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),(R Z4690 u127 127),(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5585 u56 56) u120 120) u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2505 u80 80),(R Z6720 u68 68),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3570,Z7609,Z3570,Z3570⟩⟩,⟨⟨Z774,(R (R Z5193 u90 90) u91 91),Z774,Z774⟩,⟨(R u100 Z1855 100),(R Z5767 u127 127),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u20 Z2675 20),Z6890,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3762,Z7827,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4275 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1101 u30 30),(R (R Z5371 u90 90) u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2161,(R Z6042 u80 80),Z2161,Z2161⟩,⟨(R Z3092 u64 64),Z7245,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4527 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1312 u28 28),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2351 62),Z6462,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3388,Z7496,Z3388,Z3388⟩⟩,⟨⟨Z631,(R (R Z4937 u90 90) u91 91),Z631,Z631⟩,⟨(R Z1657 u80 80),(R (R Z5635 u56 56) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2567,(R Z6761 u68 68),Z2567,Z2567⟩,⟨Z3616,(R Z7693 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z851 65),Z5233,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1914 117),(R Z5794 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6923,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4311 u90 90) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1128,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1128,Z1128⟩,⟨Z2195,Z6190,Z2195,Z2195⟩,⟨(R u62 Z3181 62),(R Z7294 u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4582,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1472 u30 30),Z5511,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2401,(R Z6550 u28 28),Z2401,Z2401⟩,⟨Z3454,(R Z7526 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z676 u30 30),(R (R (R Z4963 u56 56) u91 91) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1703 65),(R (R Z5718 u102 102) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,(R Z6809 u68 68),Z2611,Z2611⟩,⟨Z3670,(R Z7741 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5270,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),Z5818,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2851 u53 53),Z6966,(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4079 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z983 20),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2045,(R Z5856 u127 127),Z2045,Z2045⟩,⟨(R u121 Z2956 121),(R Z7079 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4371,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R Z5426 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2279 100),Z6351,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 Z3302 126),(R Z7404 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z509,Z4651,Z509,Z509⟩,⟨Z1560,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1560,Z1560⟩,⟨Z2463,Z6686,Z2463,Z2463⟩,⟨Z3525,(R Z7590 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1790 u36 36),(R (R (R (R Z5751 u56 56) u102 102) u120 120) u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2656,(R Z6857 u68 68),Z2656,Z2656⟩,⟨Z3729,Z7778,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4227,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u117 Z1058 117),(R Z5342 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2119 121),(R Z5982 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z7202,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4443,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1239 57),(R (R Z5458 u91 91) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2321,Z6402,Z2321,Z2321⟩,⟨Z3352,(R Z7457 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R Z4721 u56 56) u120 120),(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5600 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),(R Z6729 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3577,Z7624,Z3577,Z3577⟩⟩,⟨⟨Z811,(R (R Z5199 u90 90) u107 107),Z811,Z811⟩,⟨(R u100 Z1865 100),Z5774,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u100 Z2700 100),Z6894,(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3778,Z7837,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4282 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1106,(R Z5376 u90 90),Z1106,Z1106⟩,⟨Z2169,Z6054,Z2169,Z2169⟩,⟨Z3104,(R Z7254 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z387,(R (R (R Z4542 u56 56) u102 102) u120 120),Z387,Z387⟩,⟨(R Z1362 u28 28),(R Z5489 u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 Z2360 62),Z6486,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3415,Z7503,Z3415,Z3415⟩⟩,⟨⟨Z644,(R Z4942 u90 90),Z644,Z644⟩,⟨(R u1 Z1666 1),(R Z5642 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2579,(R (R Z6780 u68 68) u80 80),Z2579,Z2579⟩,⟨Z3633,Z7701,Z3633,Z3633⟩⟩,⟨⟨Z859,Z5239,Z859,Z859⟩,⟨Z1928,(R Z5800 u107 107),Z1928,Z1928⟩,⟨(R u62 Z2789 62),Z6931,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3839⟩⟩,⟨⟨⟨Z247,(R (R Z4327 u91 91) u102 102),Z247,Z247⟩,⟨(R u7 Z1137 7),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2202,Z6226,Z2202,Z2202⟩,⟨(R u126 Z3200 126),Z7308,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z440,(R Z4594 u107 107),Z440,Z440⟩,⟨(R Z1495 u125 125),Z5516,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2409,(R Z6566 u28 28),Z2409,Z2409⟩,⟨Z3470,(R Z7530 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z684,Z4973,Z684,Z684⟩,⟨Z1729,(R (R Z5723 u102 102) u107 107),Z1729,Z1729⟩,⟨Z2620,(R Z6816 u68 68),Z2620,Z2620⟩,⟨Z3679,(R Z7750 u28 28),Z3679,Z3679⟩⟩,⟨⟨(R u20 Z922 20),(R Z5276 u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u7 Z1992 7),(R Z5827 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2938 57),(R Z6992 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R (R Z5289 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2007 71),(R Z5837 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2943 57),Z7031,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z285,(R Z4338 u91 91),Z285,Z285⟩,⟨(R u7 Z1146 7),(R (R Z5407 u90 90) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2212,(R Z6298 u80 80),Z2212,Z2212⟩,⟨(R u126 Z3205 126),Z7332,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4614 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1535 126),(R Z5534 u102 102),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2429,Z6594,Z2429,Z2429⟩,⟨Z3500,Z7558,Z3500,Z3500⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4988 u56 56) u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u100 Z1741 100),(R Z5730 u102 102),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2637,(R Z6837 u68 68),Z2637,Z2637⟩,⟨Z3696,(R Z7758 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4111 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u100 Z2074 100),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7104,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4387 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u20 Z1193 20),(R Z5433 u91 91),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u76 Z2284 76),(R Z6363 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3318,(R (R Z7413 u28 28) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z519,(R Z4670 u127 127),Z519,Z519⟩,⟨Z1581,(R Z5571 u127 127),Z1581,Z1581⟩,⟨Z2482,Z6710,Z2482,Z2482⟩,⟨Z3534,(R Z7595 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z742 71),Z5042,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1817 u107 107),(R (R (R Z5758 u56 56) u107 107) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2662,(R Z6882 u68 68),Z2662,Z2662⟩,⟨Z3739,Z7788,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4255 u90 90) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,(R (R Z5351 u90 90) u127 127),Z1076,Z1076⟩,⟨Z2141,(R Z6002 u68 68),Z2141,Z2141⟩,⟨(R u57 Z3031 57),(R Z7217 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4466 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1251 57),(R Z5467 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2336,Z6418,Z2336,Z2336⟩,⟨Z3375,(R Z7476 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z618,(R (R (R Z4727 u56 56) u120 120) u127 127),Z618,Z618⟩,⟨Z1639,Z5609,Z1639,Z1639⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6737 u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3595,(R Z7647 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5211 u91 91) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 (R Z1870 u68 68) 100),(R Z5782 u127 127),(R u100 (R Z1870 u68 68) 100),(R u100 (R Z1870 u68 68) 100)⟩,⟨(R u117 Z2755 117),Z6899,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4291 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1119,(R (R Z5382 u90 90) u107 107),Z1119,Z1119⟩,⟨Z2183,Z6126,Z2183,Z2183⟩,⟨Z3118,Z7263,Z3118,Z3118⟩⟩,⟨⟨(R u1 Z402 1),Z4558,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u76 Z1439 76),(R (R Z5498 u91 91) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2368 62),Z6514,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3441,Z7516,Z3441,Z3441⟩⟩,⟨⟨Z652,(R (R Z4951 u90 90) u127 127),Z652,Z652⟩,⟨(R u1 Z1675 1),(R Z5652 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2586,(R (R Z6796 u28 28) u68 68),Z2586,Z2586⟩,⟨Z3645,Z7728,Z3645,Z3645⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z5259 u102 102) u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1940,(R (R Z5806 u107 107) u127 127),Z1940,Z1940⟩,⟨(R u126 Z2816 126),(R Z6940 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3885,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z971 20),(R Z5297 u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2016 71),(R Z5842 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2947 57),Z7055,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4347 u91 91),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2248,(R Z6318 u80 80),Z2248,Z2248⟩,⟨(R u126 Z3209 126),Z7366,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4627,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u126 Z1546 126),(R Z5540 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6634,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3509,(R Z7578 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R Z704 u80 80),(R Z5006 u102 102),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u100 Z1754 100),(R Z5736 u102 102),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2644,(R (R Z6844 u28 28) u68 68),Z2644,Z2644⟩,⟨Z3713,(R Z7762 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4119 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1046 u53 53),(R (R Z5329 u90 90) u102 102),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u57 Z2089 57),(R Z5954 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7158,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4412 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,(R Z5438 u91 91),Z1222,Z1222⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6378,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3326,(R (R Z7434 u28 28) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4683 u56 56) u120 120),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5578 u56 56) u120 120),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R Z2502 u80 80),(R Z6717 u68 68),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3566,Z7602,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z749 71),(R Z5050 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1849 100),Z5762,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2666,Z6887,Z2666,Z2666⟩,⟨Z3758,Z7796,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4271 u90 90) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,(R (R Z5367 u90 90) u102 102),Z1088,Z1088⟩,⟨Z2151,(R Z6022 u68 68),Z2151,Z2151⟩,⟨(R u121 Z3046 121),Z7239,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4518 u102 102) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1309 u28 28) u30 30),(R (R Z5472 u91 91) u127 127),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R Z2345 u125 125),Z6442,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3384,Z7492,Z3384,Z3384⟩⟩,⟨⟨Z625,Z4931,Z625,Z625⟩,⟨(R Z1653 u80 80),(R Z5618 u107 107),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6753 u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3613,(R Z7690 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5221 u91 91) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1897 u53 53),(R Z5790 u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2764 117),Z6919,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,(R (R Z5388 u90 90) u107 107),Z1125,Z1125⟩,⟨Z2188,(R Z6174 u80 80),Z2188,Z2188⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7287,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4570,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1469 u30 30),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2386 126),(R Z6534 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3449,Z7520,Z3449,Z3449⟩⟩,⟨⟨Z663,(R Z4956 u91 91),Z663,Z663⟩,⟨(R u65 Z1698 65),(R (R (R Z5714 u56 56) u102 102) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,(R Z6804 u68 68),Z2602,Z2602⟩,⟨Z3661,(R Z7737 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5267 u102 102) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1950,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z1950,Z1950⟩,⟨(R (R Z2846 u53 53) u56 56),Z6959,(R (R Z2846 u53 53) u56 56),(R (R Z2846 u53 53) u56 56)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4062 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z977 20),(R (R Z5304 u56 56) u120 120),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2022 71),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2952 121),(R Z7069 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4360 u56 56) u91 91) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),(R Z5423 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6338 u80 80),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R Z3233 u64 64),(R Z7400 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z491 u90 90),Z4642,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1557,(R Z5550 u127 127),Z1557,Z1557⟩,⟨Z2454,Z6650,Z2454,Z2454⟩,⟨Z3519,Z7586,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5018 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1787 u36 36),(R (R Z5742 u102 102) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2648,(R Z6852 u68 68),Z2648,Z2648⟩,⟨Z3722,(R Z7766 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z35,Z4214,Z35,Z35⟩,⟨(R u117 Z1053 117),(R Z5338 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2097 57),(R (R Z5970 u68 68) u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7192 u28 28) u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4431,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5455 u91 91) u102 102) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2318,Z6390,Z2318,Z2318⟩,⟨Z3339,(R (R Z7449 u28 28) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R Z4698 u56 56) u120 120),(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,⟨Z1606,(R Z5586 u127 127),Z1606,Z1606⟩,⟨(R Z2506 u80 80),(R Z6723 u68 68),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3572,Z7614,Z3572,Z3572⟩⟩,⟨⟨(R Z779 u12 12),(R Z5195 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u100 Z1856 100),Z5768,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u20 Z2681 20),(R Z6891 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3763,Z7830,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4276 u90 90),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1102 u30 30),(R (R (R Z5372 u90 90) u102 102) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2162,Z6046,Z2162,Z2162⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7248 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4528 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5479 u91 91) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2354 62),Z6466,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3390,Z7497,Z3390,Z3390⟩⟩,⟨⟨Z632,(R Z4938 u90 90),Z632,Z632⟩,⟨(R Z1658 u80 80),(R Z5637 u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2570,(R (R Z6764 u68 68) u80 80),Z2570,Z2570⟩,⟨Z3617,(R Z7694 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z853 65),(R Z5236 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1919 u102 102),(R Z5796 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6925,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4314 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R (R Z5396 u90 90) u127 127),Z1129,Z1129⟩,⟨Z2196,(R Z6194 u28 28),Z2196,Z2196⟩,⟨(R u62 Z3182 62),(R Z7295 u80 80),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4586 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1484,Z5513,Z1484,Z1484⟩,⟨Z2402,(R Z6555 u28 28),Z2402,Z2402⟩,⟨Z3456,(R Z7527 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z677 u30 30),(R Z4964 u91 91),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1704 65),(R (R Z5719 u102 102) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2612,(R Z6811 u68 68),Z2612,Z2612⟩,⟨Z3672,(R Z7743 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R Z915 u90 90),Z5271,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1986 7),(R (R Z5820 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2863 117),Z6969,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4080 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z986 20),(R Z5312 u127 127),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z2052 u36 36),(R (R Z5860 u56 56) u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2957 121),Z7082,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4379 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2280,Z6357,Z2280,Z2280⟩,⟨(R u126 Z3303 126),(R Z7405 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z512,(R (R Z4661 u56 56) u120 120),Z512,Z512⟩,⟨Z1566,(R (R Z5563 u56 56) u120 120),Z1566,Z1566⟩,⟨Z2469,Z6690,Z2469,Z2469⟩,⟨Z3528,(R Z7591 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z720 7),Z5030,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,(R (R Z5752 u102 102) u127 127),Z1791,Z1791⟩,⟨Z2657,(R Z6858 u68 68),Z2657,Z2657⟩,⟨Z3732,Z7779,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4243 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1062 117),(R Z5345 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2126 121),(R Z5986 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),Z7203,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z334,Z4444,Z334,Z334⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2323,Z6406,Z2323,Z2323⟩,⟨Z3353,(R Z7458 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R Z4722 u56 56) u120 120),(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5601 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R Z6732 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,Z7627,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z814 1),(R Z5201 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 (R Z1866 u68 68) 100),(R (R Z5776 u56 56) u120 120),(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,⟨(R u100 Z2706 100),Z6895,(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3780,Z7843,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4283 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1107,(R Z5377 u90 90),Z1107,Z1107⟩,⟨Z2171,Z6058,Z2171,Z2171⟩,⟨Z3106,(R Z7256 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4543 u56 56) u102 102) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),(R (R (R Z5491 u56 56) u91 91) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2362 62),Z6490,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3422,(R Z7512 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z646,(R Z4945 u90 90),Z646,Z646⟩,⟨(R u1 Z1668 1),(R (R Z5644 u56 56) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2581,(R (R Z6782 u68 68) u80 80),Z2581,Z2581⟩,⟨Z3635,Z7703,Z3635,Z3635⟩⟩,⟨⟨Z864,Z5240,Z864,Z864⟩,⟨Z1930,(R (R Z5801 u107 107) u127 127),Z1930,Z1930⟩,⟨(R u62 Z2790 62),(R Z6932 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3840⟩⟩,⟨⟨⟨Z267,(R Z4330 u91 91),Z267,Z267⟩,⟨(R u7 Z1139 7),(R (R Z5402 u90 90) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2204,(R Z6234 u80 80),Z2204,Z2204⟩,⟨(R u126 Z3201 126),Z7309,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z450,(R Z4598 u107 107),Z450,Z450⟩,⟨(R Z1496 u125 125),(R (R Z5518 u56 56) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2413,Z6570,Z2413,Z2413⟩,⟨Z3471,Z7535,Z3471,Z3471⟩⟩,⟨⟨Z686,(R (R Z4976 u56 56) u120 120),Z686,Z686⟩,⟨Z1732,(R (R (R Z5724 u102 102) u107 107) u127 127),Z1732,Z1732⟩,⟨Z2623,(R (R Z6829 u28 28) u68 68),Z2623,Z2623⟩,⟨Z3689,(R Z7751 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u20 Z926 20),(R Z5278 u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1993 7),(R (R Z5829 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),(R Z6994 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z967 u84 84) u91 91),Z5292,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u71 Z2010 71),Z5838,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2944 57),Z7035,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z287,(R Z4339 u91 91),Z287,Z287⟩,⟨(R u7 Z1148 7),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,(R Z6306 u80 80),Z2242,Z2242⟩,⟨(R u126 Z3206 126),(R Z7357 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4618 u107 107) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1536 126),(R Z5535 u102 102),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2431,Z6610,Z2431,Z2431⟩,⟨Z3501,Z7561,Z3501,Z3501⟩⟩,⟨⟨(R Z701 u80 80),(R Z4990 u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1746,(R (R Z5731 u102 102) u127 127),Z1746,Z1746⟩,⟨Z2640,(R (R Z6839 u28 28) u68 68),Z2640,Z2640⟩,⟨Z3707,(R Z7759 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4112 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z5325 u90 90) u91 91),Z1023,Z1023⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5875 u68 68),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z2965,(R Z7132 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z322 71),Z4399,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1199 20),(R (R Z5434 u91 91) u107 107),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u100 Z2285 100),Z6366,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3319,(R Z7418 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z520 76),(R Z4671 u127 127),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1582,(R (R Z5574 u56 56) u120 120),Z1582,Z1582⟩,⟨Z2485,(R Z6713 u68 68),Z2485,Z2485⟩,⟨Z3550,(R Z7596 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5044 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1845 100),(R Z5759 u107 107),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2663,Z6884,Z2663,Z2663⟩,⟨Z3741,Z7791,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4259 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,(R (R Z5363 u90 90) u102 102),Z1077,Z1077⟩,⟨Z2145,(R Z6010 u68 68),Z2145,Z2145⟩,⟨(R u57 Z3032 57),Z7223,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4467 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),(R Z5468 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2339,Z6422,Z2339,Z2339⟩,⟨Z3378,Z7489,Z3378,Z3378⟩⟩,⟨⟨Z620,(R Z4730 u127 127),Z620,Z620⟩,⟨Z1641,Z5610,Z1641,Z1641⟩,⟨(R u121 Z2547 121),(R Z6745 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,(R Z7649 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z833,(R Z5216 u91 91),Z833,Z833⟩,⟨Z1871,(R (R Z5786 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u117 Z2757 117),Z6900,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3789⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4292 u90 90),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1121,(R (R Z5383 u90 90) u107 107),Z1121,Z1121⟩,⟨Z2185,Z6142,Z2185,Z2185⟩,⟨Z3120,Z7264,Z3120,Z3120⟩⟩,⟨⟨(R u65 Z415 65),Z4562,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5500 u56 56) u91 91) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2377 126),Z6518,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3443,Z7517,Z3443,Z3443⟩⟩,⟨⟨Z653,(R Z4952 u91 91),Z653,Z653⟩,⟨(R u65 Z1689 65),(R Z5709 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2590,(R Z6797 u68 68),Z2590,Z2590⟩,⟨Z3647,(R Z7733 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z882,(R Z5261 u102 102),Z882,Z882⟩,⟨Z1942,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1942,Z1942⟩,⟨Z2825,Z6947,Z2825,Z2825⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z973 20),(R (R Z5300 u56 56) u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2018 71),(R (R Z5844 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2948 57),Z7056,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4350 u91 91),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1163 71),(R (R Z5417 u90 90) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2254,(R Z6322 u80 80),Z2254,Z2254⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7367,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4638 u56 56) u120 120),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1553,(R (R Z5541 u102 102) u127 127),Z1553,Z1553⟩,⟨(R Z2451 u127 127),Z6638,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3512,Z7579,Z3512,Z3512⟩⟩,⟨⟨Z705,(R (R (R Z5009 u56 56) u102 102) u120 120),Z705,Z705⟩,⟨Z1758,(R (R Z5737 u102 102) u127 127),Z1758,Z1758⟩,⟨Z2645,(R (R Z6845 u28 28) u68 68),Z2645,Z2645⟩,⟨Z3715,(R Z7763 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4191 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1047 u53 53),(R Z5330 u90 90),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u57 Z2091 57),(R Z5958 u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7173 u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4418 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5440 u56 56) u91 91) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2295,Z6382,Z2295,Z2295⟩,⟨Z3328,(R (R Z7444 u28 28) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4684 u56 56) u120 120),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1603 u127 127),(R Z5580 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2503 u80 80),(R Z6718 u68 68),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3568,Z7603,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5054 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1850 100),(R (R Z5765 u56 56) u120 120),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2668,Z6888,Z2668,Z2668⟩,⟨Z3759,Z7816,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4272 u90 90) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1097 u30 30),(R (R Z5368 u90 90) u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2157,(R Z6026 u68 68),Z2157,Z2157⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7241,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4523 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5474 u91 91) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2346 u125 125),Z6446,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3385,Z7493,Z3385,Z3385⟩⟩,⟨⟨Z628,(R (R Z4934 u56 56) u120 120),Z628,Z628⟩,⟨(R Z1655 u80 80),(R (R (R Z5622 u56 56) u107 107) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2560,(R (R Z6754 u28 28) u68 68),Z2560,Z2560⟩,⟨Z3614,(R Z7691 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z847 65),(R Z5224 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 Z1909 117),(R Z5791 u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6920,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4306 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1126,Z1126⟩,⟨Z2191,Z6178,Z2191,Z2191⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7288,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4578 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1470 u30 30),(R (R Z5508 u91 91) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2390 126),(R Z6538 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3451,(R Z7522 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z667,(R Z4958 u91 91),Z667,Z667⟩,⟨(R u65 Z1700 65),(R Z5715 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2607,(R Z6807 u68 68),Z2607,Z2607⟩,⟨Z3663,(R Z7738 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5268 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1977,(R (R Z5816 u107 107) u127 127),Z1977,Z1977⟩,⟨(R (R Z2848 u53 53) u56 56),Z6960,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4063 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z980 20),(R Z5306 u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2023 71),(R Z5852 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),(R Z7070 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4362 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),(R Z5424 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6342 u80 80),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R Z3234 u64 64),(R Z7402 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z493,(R Z4646 u127 127),Z493,Z493⟩,⟨Z1558,(R Z5553 u107 107),Z1558,Z1558⟩,⟨Z2459,Z6674,Z2459,Z2459⟩,⟨Z3521,(R Z7588 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z714 7),(R Z5023 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1788 u36 36),(R (R (R Z5744 u56 56) u102 102) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2649,(R Z6853 u68 68),Z2649,Z2649⟩,⟨Z3725,(R Z7767 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4215,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1054,(R (R Z5339 u90 90) u127 127),Z1054,Z1054⟩,⟨(R u121 Z2115 121),(R Z5974 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,(R Z7193 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z331 71),(R Z4434 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5456 u91 91) u102 102),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2319,Z6394,Z2319,Z2319⟩,⟨Z3341,(R (R Z7450 u28 28) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z4699 u56 56) u120 120),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1614,(R Z5598 u102 102),Z1614,Z1614⟩,⟨Z2507,(R Z6725 u68 68),Z2507,Z2507⟩,⟨Z3574,Z7615,Z3574,Z3574⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5197 u90 90) u102 102),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1858 100),Z5769,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2694,Z6892,Z2694,Z2694⟩,⟨Z3775,Z7831,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4278 u90 90) u107 107),Z88,Z88⟩,⟨Z1103,(R Z5374 u90 90),Z1103,Z1103⟩,⟨Z2164,Z6050,Z2164,Z2164⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7252 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4531 u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1353,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1353,Z1353⟩,⟨(R u62 Z2356 62),Z6470,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3412,Z7498,Z3412,Z3412⟩⟩,⟨⟨Z635,(R Z4939 u90 90),Z635,Z635⟩,⟨Z1659,Z5638,Z1659,Z1659⟩,⟨Z2572,(R Z6770 u68 68),Z2572,Z2572⟩,⟨Z3619,(R Z7695 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z854 65),Z5237,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,(R Z5797 u107 107),Z1925,Z1925⟩,⟨(R (R u117 Z2771 117) u125 125),Z6926,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4315 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5397 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,Z6206,Z2198,Z2198⟩,⟨(R u62 Z3191 62),(R (R Z7297 u28 28) u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4587 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,Z5514,Z1487,Z1487⟩,⟨Z2404,(R Z6558 u28 28),Z2404,Z2404⟩,⟨Z3458,(R Z7528 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4965 u91 91) u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1706,(R (R Z5720 u102 102) u107 107),Z1706,Z1706⟩,⟨Z2613,(R Z6814 u68 68),Z2613,Z2613⟩,⟨Z3675,(R Z7748 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5272,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z5821,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2864 117),Z6987,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4095,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z989 20),(R (R Z5314 u90 90) u91 91),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z2053 u36 36) u56 56),(R (R (R Z5861 u56 56) u120 120) u127 127),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u121 Z2961 121),Z7084,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4382,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,(R Z5429 u91 91),Z1182,Z1182⟩,⟨(R u76 Z2281 76),Z6358,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3306 126),(R Z7406 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4662 u56 56) u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1572,Z5566,Z1572,Z1572⟩,⟨Z2472,Z6694,Z2472,Z2472⟩,⟨Z3530,(R Z7592 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5033 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1792 100),(R Z5754 u107 107),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2658,(R Z6866 u68 68),Z2658,Z2658⟩,⟨Z3733,Z7780,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4244 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1064 117),(R Z5346 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2128 121),(R (R Z5990 u28 28) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),Z7204,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4458 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),(R (R Z5462 u91 91) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2330,(R Z6409 u28 28),Z2330,Z2330⟩,⟨Z3355,(R Z7459 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z599,(R (R Z4723 u56 56) u120 120),Z599,Z599⟩,⟨Z1633,(R (R (R Z5605 u56 56) u102 102) u120 120),Z1633,Z1633⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6733 u68 68) u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3589,Z7628,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 (R Z1867 u68 68) 100),Z5777,(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6896,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3782,Z7847,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4284 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1108,Z1108⟩,⟨Z2175,Z6094,Z2175,Z2175⟩,⟨Z3115,Z7258,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z392 1),(R Z4546 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),(R (R Z5493 u91 91) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2364 62),(R Z6494 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3425,Z7513,Z3425,Z3425⟩⟩,⟨⟨Z647,(R Z4946 u90 90),Z647,Z647⟩,⟨(R u1 Z1669 1),(R Z5646 u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2582,(R (R Z6790 u68 68) u80 80),Z2582,Z2582⟩,⟨Z3641,Z7714,Z3641,Z3641⟩⟩,⟨⟨(R u20 Z866 20),Z5241,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1931,(R Z5802 u107 107),Z1931,Z1931⟩,⟨(R u62 Z2792 62),(R Z6933 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3841⟩⟩,⟨⟨⟨Z268,(R Z4331 u91 91),Z268,Z268⟩,⟨(R u7 Z1141 7),(R Z5403 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,Z6238,Z2207,Z2207⟩,⟨(R u126 Z3202 126),Z7316,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z459,(R Z4602 u107 107),Z459,Z459⟩,⟨(R Z1497 u125 125),Z5519,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2418,Z6574,Z2418,Z2418⟩,⟨Z3472,Z7536,Z3472,Z3472⟩⟩,⟨⟨Z687,Z4977,Z687,Z687⟩,⟨(R Z1734 u36 36),(R Z5725 u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2625,(R Z6830 u68 68),Z2625,Z2625⟩,⟨Z3690,(R Z7752 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z935,(R Z5279 u107 107),Z935,Z935⟩,⟨(R u7 Z1995 7),(R Z5831 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),(R Z6996 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z968 u84 84) u91 91),Z5293,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u71 Z2012 71),(R (R Z5840 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2945 57),Z7037,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z290,(R Z4340 u91 91),Z290,Z290⟩,⟨(R u7 Z1149 7),(R (R Z5411 u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2243,(R (R Z6310 u28 28) u80 80),Z2243,Z2243⟩,⟨(R u126 Z3207 126),(R Z7359 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4619 u107 107) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1541 126),(R Z5536 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6614,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3503,Z7564,Z3503,Z3503⟩⟩,⟨⟨(R Z702 u80 80),(R Z5002 u102 102),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u100 Z1752 100),(R Z5732 u102 102),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2642,(R (R Z6841 u28 28) u68 68),Z2642,Z2642⟩,⟨Z3708,(R Z7760 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4114,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,(R (R (R Z5326 u90 90) u91 91) u127 127),Z1025,Z1025⟩,⟨Z2083,Z5879,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7149,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4409 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1206 u56 56),(R Z5436 u91 91),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6370,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3323,(R Z7419 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4681 u56 56) u120 120),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1600 u91 91),Z5575,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2488,(R Z6715 u68 68),Z2488,Z2488⟩,⟨Z3563,Z7598,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z746 71),(R Z5046 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1846 100),(R (R Z5760 u107 107) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2664,Z6885,Z2664,Z2664⟩,⟨Z3754,Z7792,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4262 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R (R (R Z5364 u90 90) u102 102) u107 107),Z1079,Z1079⟩,⟨Z2147,(R Z6014 u68 68),Z2147,Z2147⟩,⟨(R u57 Z3033 57),Z7224,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4515 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2342 u125 125),Z6430,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3380,Z7490,Z3380,Z3380⟩⟩,⟨⟨Z621,(R Z4732 u127 127),Z621,Z621⟩,⟨Z1643,(R (R Z5614 u56 56) u120 120),Z1643,Z1643⟩,⟨(R u121 Z2548 121),(R Z6750 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,(R Z7650 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1893,Z1893⟩,⟨(R u117 Z2758 117),Z6901,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3821⟩⟩,⟨⟨⟨Z194,(R (R (R Z4302 u56 56) u90 90) u120 120),Z194,Z194⟩,⟨Z1123,(R (R Z5384 u90 90) u107 107),Z1123,Z1123⟩,⟨Z2186,Z6150,Z2186,Z2186⟩,⟨Z3121,Z7275,Z3121,Z3121⟩⟩,⟨⟨(R u65 Z418 65),Z4566,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R (R Z5502 u91 91) u127 127),Z1447,Z1447⟩,⟨(R u126 Z2380 126),Z6526,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3445,Z7518,Z3445,Z3445⟩⟩,⟨⟨Z654,(R Z4953 u91 91),Z654,Z654⟩,⟨(R u65 Z1692 65),(R Z5710 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,(R Z6799 u68 68),Z2596,Z2596⟩,⟨Z3649,(R Z7734 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z897,(R Z5262 u102 102),Z897,Z897⟩,⟨Z1948,(R (R Z5810 u107 107) u127 127),Z1948,Z1948⟩,⟨Z2842,Z6948,Z2842,Z2842⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3939 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z974 20),Z5301,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2019 71),(R Z5846 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2949 121),Z7059,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4358 u56 56) u91 91) u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1165 71),(R (R Z5420 u91 91) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2263 u36 36),(R Z6330 u80 80),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3231,Z7392,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4639 u56 56) u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1554,Z5545,Z1554,Z1554⟩,⟨(R (R Z2452 u107 107) u127 127),Z6642,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3515,Z7581,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z707 7),Z5014,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1763 u102 102),(R Z5738 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2646,(R (R Z6846 u28 28) u68 68),Z2646,Z2646⟩,⟨Z3716,(R Z7764 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4195 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1049 u53 53),(R Z5333 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u57 Z2093 57),(R Z5962 u68 68),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7179,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4427 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5441 u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2310,Z6386,Z2310,Z2310⟩,⟨Z3333,(R (R Z7446 u28 28) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z588 76),Z4686,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5584 u56 56) u120 120),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2504 u80 80),(R Z6719 u68 68),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3569,Z7604,Z3569,Z3569⟩⟩,⟨⟨Z773,(R (R (R Z5055 u56 56) u120 120) u127 127),Z773,Z773⟩,⟨(R u100 Z1852 100),Z5766,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u20 Z2670 20),Z6889,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3760,Z7824,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4274 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1098 u30 30),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2159,Z6030,Z2159,Z2159⟩,⟨Z3071,Z7244,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z344 7),(R Z4524 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5475 u91 91) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2348,Z6450,Z2348,Z2348⟩,⟨Z3386,Z7494,Z3386,Z3386⟩⟩,⟨⟨Z629,(R Z4936 u127 127),Z629,Z629⟩,⟨(R Z1656 u80 80),(R (R Z5629 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2566,(R Z6757 u68 68),Z2566,Z2566⟩,⟨Z3615,(R Z7692 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5232 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1911 117),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6921,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4310 u90 90) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,(R Z5390 u90 90),Z1127,Z1127⟩,⟨Z2194,Z6182,Z2194,Z2194⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7293 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4579 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1471 u30 30),(R Z5510 u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2393 126),(R Z6542 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3452,(R Z7524 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R Z675 u30 30),(R Z4960 u91 91),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1701 65),(R (R Z5716 u102 102) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2608,(R (R Z6808 u28 28) u68 68),Z2608,Z2608⟩,⟨Z3665,(R Z7740 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R Z913 u84 84),Z5269,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1981 7),Z5817,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2850 u56 56),(R Z6961 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4071,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z982 20),(R (R Z5310 u56 56) u120 120),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2030,(R (R Z5854 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u121 Z2955 121),(R Z7073 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4366 u91 91) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),(R Z5425 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2268 u12 12) u36 36),Z6350,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R Z3235 u64 64),(R Z7403 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z506,(R Z4647 u127 127),Z506,Z506⟩,⟨Z1559,(R Z5554 u107 107),Z1559,Z1559⟩,⟨Z2461,Z6682,Z2461,Z2461⟩,⟨Z3524,(R Z7589 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),(R Z5024 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1789 u36 36),(R (R (R Z5750 u56 56) u102 102) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2651,(R Z6854 u68 68),Z2651,Z2651⟩,⟨Z3727,Z7773,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4223,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u117 Z1056 117),(R (R Z5341 u90 90) u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2117 121),(R Z5978 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),(R Z7199 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4436 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,(R (R Z5457 u91 91) u102 102),Z1235,Z1235⟩,⟨Z2320,Z6398,Z2320,Z2320⟩,⟨Z3351,(R Z7456 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4706 u127 127),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5599 u102 102) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6726 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3575,Z7623,Z3575,Z3575⟩⟩,⟨⟨(R Z783 u12 12),(R Z5198 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u100 Z1861 100),(R (R Z5771 u56 56) u120 120),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u100 Z2695 100),Z6893,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3776,Z7833,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4279 u90 90) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R Z5375 u90 90),Z1105,Z1105⟩,⟨Z2167,Z6051,Z2167,Z2167⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7253 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R (R Z4541 u56 56) u102 102) u120 120),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1358,(R Z5488 u91 91),Z1358,Z1358⟩,⟨(R u62 Z2358 62),Z6482,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3413,Z7499,Z3413,Z3413⟩⟩,⟨⟨Z641,(R (R Z4941 u90 90) u102 102),Z641,Z641⟩,⟨(R u1 Z1663 1),(R (R Z5640 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R (R Z6779 u68 68) u80 80),Z2576,Z2576⟩,⟨Z3620,(R Z7696 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z856 65),(R Z5238 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1927,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1927,Z1927⟩,⟨Z2772,Z6930,Z2772,Z2772⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4318 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5398 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2200,Z6214,Z2200,Z2200⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7298 u80 80),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z436,(R Z4590 u107 107),Z436,Z436⟩,⟨Z1490,Z5515,Z1490,Z1490⟩,⟨Z2407,(R Z6562 u28 28),Z2407,Z2407⟩,⟨Z3469,(R Z7529 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z683,Z4966,Z683,Z683⟩,⟨Z1712,(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),Z1712,Z1712⟩,⟨Z2619,(R Z6815 u68 68),Z2619,Z2619⟩,⟨Z3677,(R Z7749 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u20 Z919 20),(R (R Z5274 u56 56) u120 120),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u7 Z1990 7),(R (R Z5825 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6990,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4099,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R (R Z5316 u90 90) u91 91) u102 102),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R Z2055 u36 36) u56 56),(R (R Z5866 u56 56) u120 120),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u121 Z2962 121),Z7096,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4383,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1184,(R (R Z5430 u91 91) u127 127),Z1184,Z1184⟩,⟨(R u100 Z2282 100),Z6359,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7408 u80 80),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4663 u56 56) u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1574,(R (R Z5569 u56 56) u120 120),Z1574,Z1574⟩,⟨(R Z2475 u64 64),Z6698,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3531,(R Z7593 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z723 7),Z5036,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1794 100),(R Z5755 u107 107),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2660,(R Z6869 u68 68),Z2660,Z2660⟩,⟨Z3735,Z7781,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4246,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1067 117),(R Z5347 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2131 u107 107),(R Z5994 u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3029 57),(R Z7205 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4459 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5463 u91 91) u102 102) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2332,(R Z6410 u28 28),Z2332,Z2332⟩,⟨Z3359,(R Z7471 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z609,(R (R Z4724 u56 56) u120 120),Z609,Z609⟩,⟨Z1634,(R (R Z5607 u102 102) u127 127),Z1634,Z1634⟩,⟨(R u121 Z2541 121),(R Z6734 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,Z7630,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z823 1),(R Z5206 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 (R Z1868 u68 68) 100),(R Z5778 u127 127),(R u100 (R Z1868 u68 68) 100),(R u100 (R Z1868 u68 68) 100)⟩,⟨(R u117 Z2746 117),Z6897,(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3783,Z7849,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4286 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R Z5380 u90 90),Z1114,Z1114⟩,⟨Z2177,Z6118,Z2177,Z2177⟩,⟨Z3116,Z7261,Z3116,Z3116⟩⟩,⟨⟨(R u1 Z396 1),(R Z4554 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1365 u28 28),(R Z5494 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2365 62),Z6502,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3427,Z7514,Z3427,Z3427⟩⟩,⟨⟨Z650,(R (R (R Z4949 u56 56) u90 90) u120 120),Z650,Z650⟩,⟨(R u1 Z1672 1),(R (R Z5650 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2584,(R Z6793 u68 68),Z2584,Z2584⟩,⟨Z3642,Z7715,Z3642,Z3642⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z5244 u56 56) u120 120),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1936,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1936,Z1936⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6934 u80 80),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3854⟩⟩,⟨⟨⟨Z269,(R (R Z4334 u91 91) u107 107),Z269,Z269⟩,⟨(R u7 Z1143 7),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2209,Z6286,Z2209,Z2209⟩,⟨(R u126 Z3203 126),(R Z7322 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z460,(R (R (R Z4610 u56 56) u107 107) u120 120),Z460,Z460⟩,⟨(R Z1498 u125 125),(R Z5532 u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2420,Z6582,Z2420,Z2420⟩,⟨Z3475,Z7537,Z3475,Z3475⟩⟩,⟨⟨Z695,(R Z4978 u127 127),Z695,Z695⟩,⟨(R Z1735 u36 36),(R Z5726 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2632,(R Z6832 u68 68),Z2632,Z2632⟩,⟨Z3691,(R Z7753 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z943,(R Z5280 u107 107),Z943,Z943⟩,⟨(R u7 Z1996 7),(R (R Z5835 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),(R Z6998 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33282 ok33282)
