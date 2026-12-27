import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s24142 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139646432870411) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 17046683734) (lf 15235113123) (lf 15235113123)) (node (lf 16040845519) (lf 828752500516749320) (lf 16040845519) (lf 16040845519)) (lf 14093884496544902398014)) (node (node (lf 900799099506311300) (lf 1116978477548142616) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 1026943867054456884) (lf 3154468903) (lf 3154468903)) (node (lf 15101321433) (lf 891813890684928012) (lf 15101321433) (lf 15101321433)) (lf 3309867)) (node (node (lf 1450129) (lf 10469687324) (lf 1450129) (lf 1450129)) (node (lf 12685107357) (lf 1144037459110920278) (lf 12685107357) (lf 12685107357)) (node (lf 7047258185) (lf 8191093041535610290198) (lf 7047258185) (lf 7047258185)) (lf 3309923)) (node (node (lf 121506572230797) (lf 11543429164) (lf 121506572230797) (lf 121506572230797)) (node (lf 1035941177349128326) (lf 1103509463195516966) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007267) (lf 122060287705182) (lf 2007267) (lf 2007267)) (lf 136348502523928))) (node (node (node (lf 1204359) (lf 105558753935371) (lf 1204359) (lf 1204359)) (node (lf 1324114368157466630) (lf 94563637559340) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 46734814781461) (lf 972885280778911752) (lf 46734814781461) (lf 46734814781461)) (lf 3252619)) (node (node (lf 81000833945388945089052676) (lf 94561490010136) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751783085) (lf 9150611983537613340730) (lf 106114751783085) (lf 106114751783085)) (node (lf 15504023779) (lf 6493974571253223391252) (lf 15504023779) (lf 15504023779)) (lf 3440955)) (node (node (lf 46732801122323) (lf 864776894657495068) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115288670369) (lf 1144050653250650218) (lf 106115288670369) (lf 106115288670369)) (node (lf 1941613) (lf 1044953870872936470) (lf 1941613) (lf 1941613)) (lf 3408241)) (node (node (lf 2080595991) (lf 868404) (lf 2080595991) (lf 2080595991)) (node (lf 15638012101) (lf 134704671522884) (lf 15638012101) (lf 15638012101)) (lf 2023543) (lf 1144000075715018763))) (node (node (node (lf 2483134469) (lf 139646433132555) (lf 2483134469) (lf 2483134469)) (node (lf 837764100167843978) (lf 1116987273641623596) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14967087307) (lf 666609714825691148) (lf 14967087307) (lf 14967087307)) (lf 3211535)) (node (node (lf 647215) (lf 1116994970222805016) (lf 647215) (lf 647215)) (node (lf 12550824083) (lf 1026930672914825288) (lf 12550824083) (lf 12550824083)) (node (lf 128108474179749) (lf 101165002375188) (lf 128108474179749) (lf 128108474179749)) (lf 3227975)) (node (node (lf 10256777031044682629126) (lf 9150449837458353291292) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15235326147) (lf 134704671064076) (lf 15235326147) (lf 15235326147)) (node (lf 8523735147) (lf 972886381901168672) (lf 8523735147) (lf 8523735147)) (lf 3391869)) (node (node (lf 53330676293661) (lf 12885606464) (lf 53330676293661) (lf 53330676293661)) (node (lf 927853687049044106) (lf 828739306377019400) (lf 927853687049044106) (lf 927853687049044106)) (lf 206716307161204) (lf 15033491552))) (node (node (node (lf 1105927) (lf 139646433312779) (lf 1105927) (lf 1105927)) (node (lf 103915728511141) (lf 1026930672914726964) (lf 103915728511141) (lf 103915728511141)) (node (lf 1826911) (lf 6272586616372495335436) (lf 1826911) (lf 1826911)) (lf 3473693)) (node (node (lf 1187857) (lf 1026943867054456856) (lf 1187857) (lf 1187857)) (node (lf 16644571321) (lf 1035940071595622476) (lf 16644571321) (lf 16644571321)) (node (lf 128108608413863) (lf 1071975468502990868) (lf 128108608413863) (lf 128108608413863)) (lf 3424597)) (node (node (lf 12550643867) (lf 8412724189696705167388) (lf 12550643867) (lf 12550643867)) (node (lf 918844288368394372) (lf 1103469879702585366) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 202317522370608) (lf 8560081977201117233194) (lf 202317522370608) (lf 202317522370608)) (lf 1105944)) (node (node (lf 1008911880453062800) (lf 125358016593996) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1695823) (lf 6493929528659879837704) (lf 1695823) (lf 1695823)) (lf 2105589) (lf 94563637493771)))) (node (node (node (node (lf 155659) (lf 102260219002891) (lf 155659) (lf 155659)) (node (lf 10773132750418740527108) (lf 136354475212896) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13758963857) (lf 8560054936911655288840) (lf 13758963857) (lf 13758963857)) (lf 140754603131102)) (node (node (lf 106507) (lf 12482723864) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 139646433312820) (lf 7449468967) (lf 7449468967)) (node (lf 141302345490593) (lf 6051207677487115059220) (lf 141302345490593) (lf 141302345490593)) (lf 3522861)) (node (node (lf 1812127763) (lf 136349911810076) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956091) (lf 1144040757645852758) (lf 69823350956091) (lf 69823350956091)) (node (lf 136904835915977) (lf 7231916392896497319958) (lf 136904835915977) (lf 136904835915977)) (lf 3457381)) (node (node (lf 121506840682637) (lf 11543593004) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729259986953) (lf 101166881923120) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023635) (lf 1071978769453793374) (lf 2023635) (lf 2023635)) (lf 85770967089180))) (node (node (node (lf 1335435) (lf 1116998268757737483) (lf 1335435) (lf 1335435)) (node (lf 15503581351) (lf 1116987273641361452) (lf 15503581351) (lf 15503581351)) (node (lf 1531287650685190164) (lf 8560181037701221892104) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3482023)) (node (node (lf 95118293049477) (lf 102258474123288) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318457409680) (lf 8412634137495366893632) (lf 97318457409680) (lf 97318457409680)) (node (lf 15504007331) (lf 972865490374623252) (lf 15504007331) (lf 15504007331)) (lf 3244351)) (node (node (lf 46732801187861) (lf 1026906483658752028) (lf 46732801187861) (lf 46732801187861)) (node (lf 1153027620096901296) (lf 1103469878763061256) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315742765) (lf 7453250302382673575962) (lf 7315742765) (lf 7315742765)) (lf 3391859)) (node (node (lf 6375596055) (lf 109963645616186) (lf 6375596055) (lf 6375596055)) (node (lf 15638143177) (lf 134704671572042) (lf 15638143177) (lf 15638143177)) (lf 8523800679) (lf 425995))) (node (node (node (lf 4630814725) (lf 136347495612427) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 8412724198492798189612) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966939803) (lf 972858892767887372) (lf 14966939803) (lf 14966939803)) (lf 3326223)) (node (node (lf 1302673) (lf 1035933474257109016) (lf 1302673) (lf 1302673)) (node (lf 12416606375) (lf 8412724213885960978504) (lf 12416606375) (lf 12416606375)) (node (lf 9003074083391570215076) (lf 999900282278887444) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457353)) (node (node (lf 13745439023113) (lf 918820093004709916) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 1103469879568367636) (lf 1613893) (lf 1613893)) (node (lf 140203773452463) (lf 8560054952304818077732) (lf 140203773452463) (lf 140203773452463)) (lf 3506557)) (node (node (lf 87046201075363972919820304) (lf 12885770304) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1495254455082893324) (lf 5903624711100845686792) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 136905775325369) (lf 15301640203))) (node (node (node (lf 581639) (lf 1144050653250650123) (lf 581639) (lf 581639)) (node (lf 103915460010125) (lf 112157300195380) (lf 103915460010125) (lf 103915460010125)) (node (lf 12913288357382309134366) (lf 828750301761896460) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3211553)) (node (node (lf 2214731785) (lf 1035953265466703896) (lf 2214731785) (lf 2214731785)) (node (lf 11585104751532957909018) (lf 126450683002964) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 131407143297191) (lf 6125039690877872898070) (lf 131407143297191) (lf 131407143297191)) (lf 3359063)) (node (node (lf 1286173) (lf 8486529180390187106332) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 134704671146006) (lf 47834058006599) (lf 47834058006599)) (node (lf 1007735) (lf 891813893100847152) (lf 1007735) (lf 1007735)) (lf 9060122648)) (node (node (lf 6644080675) (lf 704596) (lf 6644080675) (lf 6644080675)) (node (lf 6375989319) (lf 7453160220494521352200) (lf 6375989319) (lf 6375989319)) (lf 2007277) (lf 1116987273641295879)))) (node (node (node (node (lf 548883) (lf 102261695397899) (lf 548883) (lf 548883)) (node (lf 94569074278532) (lf 139653278580836) (lf 94569074278532) (lf 94569074278532)) (node (lf 113263389507728) (lf 101164197068808) (lf 113263389507728) (lf 113263389507728)) (lf 17249067233)) (node (node (lf 1155211) (lf 688152) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 918836584336949306) (lf 16040468655) (lf 16040468655)) (node (lf 15101272225) (lf 7231799298206673846292) (lf 15101272225) (lf 15101272225)) (lf 3375413)) (node (node (lf 14161191059) (lf 7379472334386467536924) (lf 14161191059) (lf 14161191059)) (node (lf 1581121) (lf 9371972933313251541088) (lf 1581121) (lf 1581121)) (node (lf 128108541542600) (lf 118759605059606) (lf 128108541542600) (lf 128108541542600)) (lf 3359083)) (node (node (lf 8117414157133615939732) (lf 12885426228) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 119310502125765) (lf 1103509463866605616) (lf 119310502125765) (lf 119310502125765)) (node (lf 1728691) (lf 972886384317087812) (lf 1728691) (lf 1728691)) (lf 918820090991050763))) (node (node (node (lf 1597603) (lf 1144026463994478603) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 837764095804915756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12618104422856248672326) (lf 5534689831825006821388) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3211529)) (node (node (lf 7526974222789667537028) (lf 7113965592) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 8412724209487914467392) (lf 1466419) (lf 1466419)) (node (lf 59930162274341) (lf 8191093040436098662420) (lf 59930162274341) (lf 59930162274341)) (lf 3408193)) (node (node (lf 10470203538) (lf 1144000075715215388) (lf 10470203538) (lf 10470203538)) (node (lf 9445602263833815416992) (lf 1103489669972656136) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7315693645) (lf 7231916398394055458848) (lf 7315693645) (lf 7315693645)) (lf 3424633)) (node (node (lf 14966595743) (lf 125356808634426) (lf 14966595743) (lf 14966595743)) (node (lf 8560262138234951729288) (lf 127557845344360) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16712130791) (lf 12886007872))) (node (node (node (lf 13221568645) (lf 1117015860944044043) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 9372062976718496792620) (lf 59926403915789) (lf 59926403915789)) (node (lf 120960373571738) (lf 5903633720499123699724) (lf 120960373571738) (lf 120960373571738)) (lf 3277079)) (node (node (lf 1695883) (lf 125351037141016) (lf 1695883) (lf 1695883)) (node (lf 12013854871) (lf 1117004865827668044) (lf 12013854871) (lf 12013854871)) (node (lf 61029942616103) (lf 972885281584218132) (lf 61029942616103) (lf 61029942616103)) (lf 3260747)) (node (node (lf 1269787) (lf 1035913683047972892) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 1103478675661520916) (lf 55531042054213) (lf 55531042054213)) (node (lf 139654017433774) (lf 8560081973902582349860) (lf 139654017433774) (lf 139654017433774)) (lf 3408255)) (node (node (lf 106113677893777) (lf 13422477384) (lf 106113677893777) (lf 106113677893777)) (node (lf 15906480331) (lf 7305577260705321746440) (lf 15906480331) (lf 15906480331)) (lf 9445854497302812360888) (lf 868363))) (node (node (node (lf 1630343) (lf 837755296490422296) (lf 1630343) (lf 1630343)) (node (lf 8707655931444491223180) (lf 126450682986548) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1144037465621381278) (lf 8560027917512914272268) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3162407)) (node (node (lf 10805715085) (lf 139646433312792) (lf 10805715085) (lf 10805715085)) (node (lf 102816351084699) (lf 1035953265466703956) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076843046387410583718) (lf 7231844335302459260950) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3318163)) (node (node (lf 18143888187405) (lf 1144000075715657756) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 118757994176544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007715) (lf 972886382974910512) (lf 1007715) (lf 1007715)) (lf 105557411430411)) (node (node (lf 11208532131) (lf 868436) (lf 11208532131) (lf 11208532131)) (node (lf 1695943) (lf 7453178234893030866952) (lf 1695943) (lf 1695943)) (lf 1941693) (lf 9060384820)))) (node (node (node (node (lf 1138821) (lf 1116994970222805003) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 16643981418) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728595) (lf 1044936277747367944) (lf 1728595) (lf 1728595)) (lf 17248821441)) (node (node (lf 1155085) (lf 15435874328) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1116994970223018042) (lf 1450033) (lf 1450033)) (node (lf 6913040483) (lf 8559964871516177481748) (lf 6913040483) (lf 6913040483)) (lf 3506485)) (node (node (lf 14161240211) (lf 8486276978811053899804) (lf 14161240211) (lf 14161240211)) (node (lf 175926222913568) (lf 1117018059967381604) (lf 175926222913568) (lf 175926222913568)) (node (lf 109412288176133265261609034) (lf 8191237156723686408214) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3506539)) (node (node (lf 1302559) (lf 704564) (lf 1302559) (lf 1302559)) (node (lf 13490512009) (lf 134705745166440) (lf 13490512009) (lf 13490512009)) (node (lf 958549) (lf 1044953874094161990) (lf 958549) (lf 958549)) (lf 85771235803164))) (node (node (node (lf 1409359877) (lf 7114227723) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 918828887621337132) (lf 102815948431523) (lf 102815948431523)) (node (lf 16644833497) (lf 6124985642184786214924) (lf 16644833497) (lf 16644833497)) (lf 3178765)) (node (node (lf 253969) (lf 102260219002904) (lf 253969) (lf 253969)) (node (lf 1532083) (lf 9371972915721065496640) (lf 1532083) (lf 1532083)) (node (lf 107598678076773038304034852) (lf 972870987932844052) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3522881)) (node (node (lf 1237015) (lf 837755299711893532) (lf 1237015) (lf 1237015)) (node (lf 5033746499) (lf 666609718516678668) (lf 5033746499) (lf 5033746499)) (node (lf 15906676909) (lf 1071957877122252832) (lf 15906676909) (lf 15906676909)) (lf 3539321)) (node (node (lf 1318945) (lf 139650460008506) (lf 1318945) (lf 1318945)) (node (lf 99740291179273090748661770) (lf 5460866824533992112136) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023655) (lf 688139))) (node (node (node (lf 11074183301) (lf 1144039658738401380) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 102261695397940) (lf 97318390292645) (lf 97318390292645)) (node (lf 1810589) (lf 7453160222693544607756) (lf 1810589) (lf 1810589)) (lf 3195163)) (node (node (lf 1433759) (lf 139646433132568) (lf 1433759) (lf 1433759)) (node (lf 135252279705750) (lf 8412724216084984234060) (lf 135252279705750) (lf 135252279705750)) (node (lf 108203214782563847118798886) (lf 8191246162823429537812) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457357)) (node (node (lf 102815008792731) (lf 1026906483659030556) (lf 102815008792731) (lf 102815008792731)) (node (lf 125907840344261) (lf 1103489670777962516) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944113) (lf 972886382303821862) (lf 7449944113) (lf 7449944113)) (lf 9059893259)) (node (node (lf 1008894837821505680) (lf 136352864600136) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15906480325) (lf 5682272789415183171592) (lf 15906480325) (lf 15906480325)) (lf 1007723) (lf 17046683659))) (node (node (node (lf 9740205138888510980100) (lf 1008892084880637976) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 125351037157428) (lf 1433647) (lf 1433647)) (node (lf 193520556818464) (lf 7231916387398939181068) (lf 193520556818464) (lf 193520556818464)) (lf 3309863)) (node (node (lf 11879456905) (lf 105563585773596) (lf 11879456905) (lf 11879456905)) (node (lf 846779546229620890) (lf 1144040757645852756) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7047274597) (lf 8560009908611962896406) (lf 7047274597) (lf 7047274597)) (lf 3440993)) (node (node (lf 1279038238836817932) (lf 105564659515436) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 927851487757353094) (lf 1103489671851704356) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 811059) (lf 1071964475802632260) (lf 811059) (lf 811059)) (lf 5637341195)) (node (node (lf 11476983971) (lf 15301640278) (lf 11476983971) (lf 11476983971)) (node (lf 14966972619) (lf 7305631303900850290696) (lf 14966972619) (lf 14966972619)) (lf 69826975096895) (lf 126452897726516))))) (node (node (node (node (node (lf 155653) (lf 864793387331960843) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 125359358771296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893214409) (lf 8560027915313891016712) (lf 13893214409) (lf 13893214409)) (lf 14093884496544365527102)) (node (node (lf 109960357789828) (lf 1144000075715018776) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228243499) (lf 1035953265466703924) (lf 4228243499) (lf 4228243499)) (node (lf 123710025179297) (lf 972886380558991372) (lf 123710025179297) (lf 123710025179297)) (lf 3375405)) (node (node (lf 1204243) (lf 123155772080156) (lf 1204243) (lf 1204243)) (node (lf 12953559213) (lf 125351439925334) (lf 12953559213) (lf 12953559213)) (node (lf 8121032777) (lf 7231871356900223533078) (lf 8121032777) (lf 8121032777)) (lf 3375461)) (node (node (lf 88521223348365) (lf 123156845821996) (lf 88521223348365) (lf 88521223348365)) (node (lf 1646665) (lf 1103509463463952426) (lf 1646665) (lf 1646665)) (node (lf 2007251) (lf 127557845844072) (lf 2007251) (lf 2007251)) (lf 139647037456408))) (node (node (node (lf 1335431) (lf 105562176667712) (lf 1335431) (lf 1335431)) (node (lf 1324114368627269638) (lf 94563771777068) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1531287650685304900) (lf 8191237149027105013768) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3260675)) (node (node (lf 81000834017446539126980612) (lf 837764092583575576) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751766673) (lf 1144016568390074426) (lf 106114751766673) (lf 106114751766673)) (node (lf 15369789635) (lf 828750302298767380) (lf 15369789635) (lf 15369789635)) (lf 3473723)) (node (node (lf 29139004497941) (lf 85767544537116) (lf 29139004497941) (lf 29139004497941)) (node (lf 141300197695665) (lf 16443179131) (lf 141300197695665) (lf 141300197695665)) (node (lf 893035) (lf 8560289131788860375062) (lf 893035) (lf 893035)) (lf 3457393)) (node (node (lf 4228112411) (lf 16643981364) (lf 4228112411) (lf 4228112411)) (node (lf 13490495625) (lf 1103509465208782916) (lf 13490495625) (lf 13490495625)) (lf 8523817079) (lf 11543830572))) (node (node (node (lf 4630618117) (lf 125353386082390) (lf 4630618117) (lf 4630618117)) (node (lf 837765199679471754) (lf 1144008871808499756) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14967087259) (lf 7231790286609372577804) (lf 14967087259) (lf 14967087259)) (lf 3244303)) (node (node (lf 81605370723245044590002182) (lf 1144016568389681176) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387172460461703204) (lf 1117002666804412488) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9003074085041039229124) (lf 882806691967041556) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3260743)) (node (node (lf 10671546515) (lf 8412616103305648078876) (lf 10671546515) (lf 10671546515)) (node (lf 13624729795) (lf 1103509461450686476) (lf 13624729795) (lf 13624729795)) (node (lf 8523735143) (lf 999917875270238240) (lf 8523735143) (lf 8523735143)) (lf 3416479)) (node (node (lf 53330676293657) (lf 123158187999296) (lf 53330676293657) (lf 53330676293657)) (node (lf 1679437) (lf 972854494452875272) (lf 1679437) (lf 1679437)) (lf 206716307144808) (lf 15033171979))) (node (node (node (lf 73735) (lf 139647305891946) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 1117002666804314164) (lf 97318390243469) (lf 97318390243469)) (node (lf 69825498701911) (lf 828747003226963980) (lf 69825498701911) (lf 69825498701911)) (lf 3490077)) (node (node (lf 1140957193) (lf 1035951066443415576) (lf 1140957193) (lf 1140957193)) (node (lf 1531963) (lf 1117004865827848268) (lf 1531963) (lf 1531963)) (node (lf 131407143526567) (lf 8560289130689348747284) (lf 131407143526567) (lf 131407143526567)) (lf 3473749)) (node (node (lf 12550660251) (lf 8486511165991677591580) (lf 12550660251) (lf 12550660251)) (node (lf 1026930679425286276) (lf 1103472078725873686) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 202317388120112) (lf 972886382572257322) (lf 202317388120112) (lf 202317388120112)) (lf 196619)) (node (node (lf 1335331) (lf 13691076684) (lf 1335331) (lf 1335331)) (node (lf 5302214727) (lf 828744803935240200) (lf 5302214727) (lf 5302214727)) (lf 2105581) (lf 94567060389932)))) (node (node (node (node (lf 286731) (lf 102263641784378) (lf 286731) (lf 286731)) (node (lf 10773348923200854310916) (lf 126459138850916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15101141137) (lf 828759097586614280) (lf 15101141137) (lf 15101141137)) (lf 140754603065566)) (node (node (lf 221195) (lf 12885426200) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 1144050653250650164) (lf 7449600047) (lf 7449600047)) (node (lf 15101305049) (lf 6124994653782087483412) (lf 15101305049) (lf 15101305049)) (lf 3178801)) (node (node (lf 10134659219) (lf 139648446742556) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956079) (lf 1144050653250650198) (lf 69823350956079) (lf 69823350956079)) (node (lf 136904835899593) (lf 972874286601994262) (lf 136904835899593) (lf 136904835899593)) (lf 3506533)) (node (node (lf 103914386137229) (lf 136350985551916) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259970569) (lf 1103489672657010736) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023603) (lf 1071984267011932264) (lf 2023603) (lf 2023603)) (lf 85765396856843))) (node (node (node (lf 1597579) (lf 1144019866924613643) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 1144008871808237612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 52232641470487) (lf 999917873659625480) (lf 52232641470487) (lf 52232641470487)) (lf 3514795)) (node (node (lf 112711552835717) (lf 123151745187864) (lf 112711552835717) (lf 112711552835717)) (node (lf 864788446912544912) (lf 9150503900445091135552) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1876069) (lf 8191075026037589147668) (lf 1876069) (lf 1876069)) (lf 3277119)) (node (node (lf 46732801122309) (lf 1035913683047710748) (lf 46732801122309) (lf 46732801122309)) (node (lf 1153027620096901280) (lf 1103472077786349576) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 893029) (lf 891813891624452122) (lf 893029) (lf 893029)) (lf 3252619)) (node (node (lf 6375858207) (lf 112162668904506) (lf 6375858207) (lf 6375858207)) (node (lf 14564270217) (lf 1103509465611436106) (lf 14564270217) (lf 14564270217)) (lf 8523800663) (lf 1138740))) (node (node (node (lf 9463472261) (lf 139647037456470) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 1008900881645305900) (lf 24741897609229) (lf 24741897609229)) (node (lf 122060556353738) (lf 8191020978444014092300) (lf 122060556353738) (lf 122060556353738)) (lf 3162391)) (node (node (lf 1433745) (lf 1116998268757737496) (lf 1433745) (lf 1433745)) (node (lf 12416606359) (lf 9150611991234194735176) (lf 12416606359) (lf 12416606359)) (node (lf 9003074085041038983332) (lf 1071957876316946452) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162443)) (node (node (lf 18143619768329) (lf 9150503880653881835548) (lf 18143619768329) (lf 18143619768329)) (node (lf 46734412128323) (lf 720657312494387220) (lf 46734412128323) (lf 46734412128323)) (node (lf 139654017630414) (lf 828759099465662500) (lf 139654017630414) (lf 139654017630414)) (lf 3539325)) (node (node (lf 87046201075363972919787536) (lf 136352327729216) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1495254455082844172) (lf 6124985639985762959368) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 141303956185273) (lf 15436144742))) (node (node (node (lf 1122439) (lf 10469212184) (lf 1122439) (lf 1122439)) (node (lf 130303739076749) (lf 1117004865827602484) (lf 130303739076749) (lf 130303739076749)) (node (lf 17114603743) (lf 972865489837752332) (lf 17114603743) (lf 17114603743)) (lf 3244321)) (node (node (lf 3288473609) (lf 125351439925272) (lf 3288473609) (lf 3288473609)) (node (lf 11585104751532957843482) (lf 136347495612500) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9076870068535266394310) (lf 6493974572352735019030) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490135)) (node (node (lf 18143888236565) (lf 1026906484061798428) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630151028807) (lf 1103509462121775126) (lf 56630151028807) (lf 56630151028807)) (node (lf 974947) (lf 118759605272624) (lf 974947) (lf 974947)) (lf 102258473893895)) (node (node (lf 2886000675) (lf 15033172052) (lf 2886000675) (lf 2886000675)) (node (lf 7449731143) (lf 972859992011096072) (lf 7449731143) (lf 7449731143)) (lf 2007261) (lf 102263641554996)))) (node (node (node (node (lf 548899) (lf 102263910383674) (lf 548899) (lf 548899)) (node (lf 125355869642914) (lf 15435907174) (lf 125355869642914) (lf 125355869642914)) (node (lf 123159128408208) (lf 882806691161735176) (lf 123159128408208) (lf 123159128408208)) (lf 17249067201)) (node (node (lf 1269899) (lf 704536) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 918836585679126586) (lf 11745452199) (lf 11745452199)) (node (lf 17248821409) (lf 7305586274501646270484) (lf 17248821409) (lf 17248821409)) (lf 3391797)) (node (node (lf 10403111059) (lf 7527046286976412385308) (lf 10403111059) (lf 10403111059)) (node (lf 35738356162593) (lf 1035951066711900256) (lf 35738356162593) (lf 35738356162593)) (node (lf 136355080093896) (lf 1044936278686892054) (lf 136355080093896) (lf 136355080093896)) (lf 3391851)) (node (node (lf 8117414157133615939724) (lf 13422362676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 128106595147973) (lf 134703329247300) (lf 128106595147973) (lf 128106595147973)) (node (lf 1108019663920054450) (lf 1044953873959944260) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 85770967351324))) (node (node (node (lf 7158066364012550996100) (lf 9060401236) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 9150449846254446313516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104422856248672278) (lf 5682263784414951669772) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3227913)) (node (node (lf 7527046280383705464964) (lf 136347495333912) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 8486511185782886891584) (lf 3959857203) (lf 3959857203)) (node (lf 107598678076773038304280644) (lf 7305658332095684329492) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440961)) (node (node (lf 10000416900) (lf 7527109337371195686940) (lf 10000416900) (lf 10000416900)) (node (lf 4765294659) (lf 1103490769484300296) (lf 4765294659) (lf 4765294659)) (node (lf 7315693613) (lf 882806692772347936) (lf 7315693613) (lf 7315693613)) (lf 3449251)) (node (node (lf 10671579287) (lf 126456320278586) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 134706148081774) (lf 1663051) (lf 1663051)) (lf 2040055) (lf 13422878792))) (node (node (node (lf 10000375941) (lf 1144037459110920203) (lf 10000375941) (lf 10000375941)) (node (lf 11068532859376786292748) (lf 102260219002932) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 122059885199514) (lf 6124994649384040972300) (lf 122059885199514) (lf 122059885199514)) (lf 3293463)) (node (node (lf 1302663) (lf 126450682986520) (lf 1302663) (lf 1302663)) (node (lf 16577257623) (lf 1144026463994544204) (lf 16577257623) (lf 16577257623)) (node (lf 57731273252903) (lf 8191237155624174780436) (lf 57731273252903) (lf 57731273252903)) (lf 3342667)) (node (node (lf 10404098780955983101962) (lf 85769021194268) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 55531042086981) (lf 792714906532446228) (lf 55531042086981) (lf 55531042086981)) (node (lf 1144045712428351662) (lf 1044953871812460580) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3473791)) (node (node (lf 123708011454621) (lf 123158724870216) (lf 123708011454621) (lf 123708011454621)) (node (lf 13758980237) (lf 972858892499451912) (lf 13758980237) (lf 13758980237)) (lf 9445854497302812229816) (lf 16644104312))) (node (node (node (lf 1122313) (lf 918820090991050776) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486540) (lf 7114227764) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1843297) (lf 7453250294686092181516) (lf 1843297) (lf 1843297)) (lf 3211559)) (node (node (lf 11879456909) (lf 94568469331996) (lf 11879456909) (lf 11879456909)) (node (lf 103366643826858) (lf 125351439925332) (lf 103366643826858) (lf 103366643826858)) (node (lf 9076870068535266164902) (lf 7305631311597431685142) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342687)) (node (node (lf 10477894764999764770828) (lf 9372062967922403770396) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 98531217821735768226848774) (lf 134704671227936) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1007699) (lf 1044953872617766960) (lf 1007699) (lf 1007699)) (lf 109960223064088)) (node (node (lf 11476967587) (lf 16643981396) (lf 11476967587) (lf 11476967587)) (node (lf 1827023) (lf 6125039683181291503624) (lf 1827023) (lf 1827023)) (lf 1810621) (lf 5637570571)))) (node (node (node (node (lf 1204357) (lf 1144016568994218042) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 17046683754) (lf 125355869642884) (lf 125355869642884)) (node (lf 5839167571) (lf 1071957875511640072) (lf 5839167571) (lf 5839167571)) (lf 3187075)) (node (node (lf 42333143932933) (lf 868376) (lf 42333143932933) (lf 42333143932933)) (node (lf 4362477615) (lf 1144016568389894202) (lf 4362477615) (lf 4362477615)) (node (lf 7181475939) (lf 828747003763834900) (lf 7181475939) (lf 7181475939)) (lf 3522869)) (node (node (lf 7748434236364146507923) (lf 774704904928591900) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115557171377) (lf 1144039658134257764) (lf 106115557171377) (lf 106115557171377)) (node (lf 109412288176133265261609002) (lf 8560172038198548529174) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539307)) (node (node (lf 2214846487) (lf 15033172020) (lf 2214846487) (lf 2214846487)) (node (lf 128107668906183) (lf 130854232694894) (lf 128107668906183) (lf 128107668906183)) (node (lf 958517) (lf 8781695123058330501190) (lf 958517) (lf 958517)) (lf 85769020735499))) (node (node (node (lf 2483101701) (lf 136348502523988) (lf 2483101701) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 8412634126500250615852) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16644776136) (lf 6272559594774731063308) (lf 16644776136) (lf 16644776136)) (lf 3195149)) (node (node (lf 647185) (lf 102260353220632) (lf 647185) (lf 647185)) (node (lf 1466531) (lf 1035933474525855808) (lf 1466531) (lf 1466531)) (node (lf 128108474425541) (lf 828759098391920660) (lf 128108474425541) (lf 128108474425541)) (lf 3547567)) (node (node (lf 10256524826167014998022) (lf 9150422815860589019164) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 13356277955) (lf 1103463281961631756) (lf 13356277955) (lf 13356277955)) (node (lf 15906480301) (lf 1044923081460006944) (lf 15906480301) (lf 15906480301)) (lf 3187075)) (node (node (lf 35736342732825) (lf 109964048269376) (lf 35736342732825) (lf 35736342732825)) (node (lf 12175328513094792527882) (lf 5534653800828964536328) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2039929) (lf 1138772))) (node (node (node (lf 13221666949) (lf 1144039658134208523) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 1026926274868150324) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101305037) (lf 972859992279531532) (lf 15101305037) (lf 15101305037)) (lf 3277083)) (node (node (lf 1695903) (lf 123151745466392) (lf 1695903) (lf 1695903)) (node (lf 135252279607446) (lf 9150593979034708475980) (lf 135252279607446) (lf 135252279607446)) (node (lf 128108608643239) (lf 8191264177221939052564) (lf 128108608643239) (lf 128108608643239)) (lf 3490125)) (node (node (lf 10671595675) (lf 1035913683047989276) (lf 10671595675) (lf 10671595675)) (node (lf 125907571875973) (lf 134704671129620) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315726385) (lf 999917875672891430) (lf 7315726385) (lf 7315726385)) (lf 85763786211335)) (node (node (lf 1008911880453079196) (lf 139651399532616) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13758931085) (lf 5903633718300100444168) (lf 13758931085) (lf 13758931085)) (lf 1007675) (lf 94561490010123))) (node (node (node (lf 9740205143287027277830) (lf 1026906483658555416) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3288719399) (lf 126450683002932) (lf 3288719399) (lf 3288719399)) (node (lf 193520556818464) (lf 972874285930905612) (lf 193520556818464) (lf 193520556818464)) (lf 3195179)) (node (node (lf 1187977) (lf 109961632350236) (lf 1187977) (lf 1187977)) (node (lf 102816283967642) (lf 139646433312852) (lf 102816283967642) (lf 102816283967642)) (node (lf 8121032807) (lf 828752501456273430) (lf 8121032807) (lf 8121032807)) (lf 3490145)) (node (node (lf 1279039888305586188) (lf 109962706092076) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8486430125394151096454) (lf 134704671260708) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 679987) (lf 118760544862278) (lf 679987) (lf 679987)) (lf 9060401176)) (node (node (lf 12013854883) (lf 15435874390) (lf 12013854883) (lf 12013854883)) (node (lf 16040714443) (lf 972865489569316872) (lf 16040714443) (lf 16040714443)) (lf 69826438225983) (lf 136348502523956))))) (node (node (node (node (node (lf 286725) (lf 918836583665713163) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 126458870415456) (lf 1351717) (lf 1351717)) (node (lf 15101190345) (lf 972868788104249352) (lf 15101190345) (lf 15101190345)) (lf 1153061708850118878)) (node (node (lf 109960827576454) (lf 11543085080) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449468971) (lf 1117018059967332404) (lf 7449468971) (lf 7449468971)) (node (lf 17248821471) (lf 1044953870201847820) (lf 17248821471) (lf 17248821471)) (lf 3440941)) (node (node (lf 1543675923) (lf 125354795368476) (lf 1543675923) (lf 1543675923)) (node (lf 12953559197) (lf 1117018059967332438) (lf 12953559197) (lf 12953559197)) (node (lf 136904835916005) (lf 972868789043773462) (lf 136904835916005) (lf 136904835916005)) (lf 3391845)) (node (node (lf 103914654638229) (lf 125355869110316) (lf 103914654638229) (lf 103914654638229)) (node (lf 57729259987013) (lf 101166881873968) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007219) (lf 130856380727406) (lf 2007219) (lf 2007219)) (lf 10469212171))) (node (node (node (lf 1597575) (lf 105558888153099) (lf 1597575) (lf 1597575)) (node (lf 11745419427) (lf 1035922479140732972) (lf 11745419427) (lf 11745419427)) (node (lf 1531287650685304852) (lf 8560172030501967134728) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3293443)) (node (node (lf 95118293082253) (lf 94563637493784) (lf 95118293082253) (lf 95118293082253)) (node (lf 864788446912544912) (lf 9372062984415078187066) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15369789603) (lf 7231844334202947633172) (lf 15369789603) (lf 15369789603)) (lf 3506491)) (node (node (lf 46731190542357) (lf 85767678754844) (lf 46731190542357) (lf 46731190542357)) (node (lf 141300197630113) (lf 1103463281693196296) (lf 141300197630113) (lf 141300197630113)) (node (lf 7315742821) (lf 828750302701420570) (lf 7315742821) (lf 7315742821)) (lf 3482023)) (node (node (lf 6375596059) (lf 17046683700) (lf 6375596059) (lf 6375596059)) (node (lf 128107668906181) (lf 134704671539270) (lf 128107668906181) (lf 128107668906181)) (lf 8121147495) (lf 11543085067))) (node (node (node (lf 2483200005) (lf 7114244107) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 94565114232876) (lf 1417261) (lf 1417261)) (node (lf 14832787611) (lf 7305577262904345001996) (lf 14832787611) (lf 14832787611)) (lf 3260687)) (node (node (lf 1187979) (lf 105558753935384) (lf 1187979) (lf 1187979)) (node (lf 1387172460461703188) (lf 1026930672914841672) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9003074085041039229092) (lf 891813891221798932) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3293511)) (node (node (lf 86871553228934) (lf 918820091662532636) (lf 86871553228934) (lf 86871553228934)) (node (lf 14161600707) (lf 1044912087619141644) (lf 14161600707) (lf 14161600707)) (node (lf 7449927727) (lf 8781695102167609573408) (lf 7449927727) (lf 7449927727)) (lf 3441021)) (node (node (lf 87045020344130017658339344) (lf 125357211287616) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 42336231399437) (lf 8559919828922833928200) (lf 42336231399437) (lf 42336231399437)) (lf 136905775456473) (lf 15301640199))) (node (node (node (lf 188423) (lf 1144050653250650119) (lf 188423) (lf 188423)) (node (lf 130304007577765) (lf 112155958018100) (lf 130304007577765) (lf 130304007577765)) (node (lf 12913288357932668928030) (lf 693631312589963276) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3522845)) (node (node (lf 2214731789) (lf 1117015860944044056) (lf 2214731789) (lf 2214731789)) (node (lf 34638576050203) (lf 1144026463994724428) (lf 34638576050203) (lf 34638576050203)) (node (lf 127008828350631) (lf 7231817313704694988822) (lf 127008828350631) (lf 127008828350631)) (lf 3490133)) (node (node (lf 12550627475) (lf 1008892085552283676) (lf 12550627475) (lf 12550627475)) (node (lf 1026932878448541828) (lf 134702523662358) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 974965) (lf 1044953872215113770) (lf 974965) (lf 974965)) (lf 1138712)) (node (node (lf 2617548835) (lf 136353133035596) (lf 2617548835) (lf 2617548835)) (node (lf 6375989323) (lf 7231799291609604079624) (lf 6375989323) (lf 6375989323)) (lf 2105565) (lf 1008900883859898412)))) (node (node (node (node (lf 548875) (lf 102260353220619) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 15301689444) (lf 125905692565667) (lf 125905692565667)) (node (lf 123159128408264) (lf 972874285662470152) (lf 123159128408264) (lf 123159128408264)) (lf 140204243271902)) (node (node (lf 352267) (lf 13422362648) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 9150449853951027707962) (lf 11879702699) (lf 11879702699)) (node (lf 15101304993) (lf 6493929535256949604372) (lf 15101304993) (lf 15101304993)) (lf 3211569)) (node (node (lf 10403094675) (lf 774704901304713244) (lf 10403094675) (lf 10403094675)) (node (lf 11732417495893935505438) (lf 8486529217773582450784) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1117020816129425608) (lf 882806692101259286) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359079)) (node (node (lf 6936696433977169445004) (lf 139649520484396) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1477237857281687560) (lf 134704671359024) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1859795) (lf 999906875724562494) (lf 1859795) (lf 1859795)) (lf 837755296490422283))) (node (node (node (lf 1335443) (lf 112159246434380) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 837764094328520748) (lf 1400875) (lf 1400875)) (node (lf 47834326425623) (lf 1044953869933412360) (lf 47834326425623) (lf 47834326425623)) (lf 3383707)) (node (node (lf 112711552966797) (lf 125351036878872) (lf 112711552966797) (lf 112711552966797)) (node (lf 105564995960976) (lf 105560230494272) (lf 105564995960976) (lf 105564995960976)) (node (lf 55531981545509) (lf 8560009907512451268628) (lf 55531981545509) (lf 55531981545509)) (lf 3309887)) (node (node (lf 85771907383428) (lf 85769020932124) (lf 85771907383428) (lf 85771907383428)) (node (lf 1153027620096835744) (lf 134702523547656) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 893005) (lf 828752502127362080) (lf 893005) (lf 893005)) (lf 3375481)) (node (node (lf 10805829787) (lf 12482936890) (lf 10805829787) (lf 10805829787)) (node (lf 15638012041) (lf 134705074339934) (lf 15638012041) (lf 15638012041)) (lf 7986798679) (lf 12482723851))) (node (node (node (lf 10000343173) (lf 139646433148939) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 1026915280154820652) (lf 26941055082509) (lf 26941055082509)) (node (lf 122060556353690) (lf 8559955859918876213260) (lf 122060556353690) (lf 122060556353690)) (lf 3211543)) (node (node (lf 1695889) (lf 1026930672914726936) (lf 1695889) (lf 1695889)) (node (lf 12416508055) (lf 1026932871938080844) (lf 12416508055) (lf 12416508055)) (node (lf 1892455) (lf 891794094777942036) (lf 1892455) (lf 1892455)) (lf 3195211)) (node (node (lf 18143619751945) (lf 85767679016988) (lf 18143619751945) (lf 18143619751945)) (node (lf 46734412161093) (lf 1103472078591655956) (lf 46734412161093) (lf 46734412161093)) (node (lf 139654017630382) (lf 7231916400593078714404) (lf 139654017630382) (lf 139654017630382)) (lf 3359103)) (node (node (lf 106113677910173) (lf 112163608428616) (lf 106113677910173) (lf 106113677910173)) (node (lf 13758980293) (lf 828743704423596040) (lf 13758980293) (lf 13758980293)) (lf 136904835801273) (lf 15435874315))) (node (node (node (lf 1237127) (lf 774704900767711256) (lf 1237127) (lf 1237127)) (node (lf 6936768500368374268044) (lf 5772050484) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 17114587343) (lf 8781370831999322030092) (lf 17114587343) (lf 17114587343)) (lf 3277089)) (node (node (lf 3288604689) (lf 1144039658134208536) (lf 3288604689) (lf 3288604689)) (node (lf 11585104749883086422042) (lf 123152416637012) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9076870068535266394278) (lf 828750302432985110) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211615)) (node (node (lf 18143888236557) (lf 1035913683316555804) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630687899719) (lf 1103472079396962336) (lf 56630687899719) (lf 56630687899719)) (node (lf 974931) (lf 1044936280431722544) (lf 974931) (lf 974931)) (lf 102263641554968)) (node (node (lf 3422871587) (lf 15301640276) (lf 3422871587) (lf 3422871587)) (node (lf 7449862223) (lf 8191029983444245594120) (lf 7449862223) (lf 7449862223)) (lf 2007229) (lf 102258474123275)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116994970222804999) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 136354877866086) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 123159128375440) (lf 891813890416492552) (lf 123159128375440) (lf 123159128375440)) (lf 17249018081)) (node (node (lf 1400971) (lf 15033171992) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 102260353433658) (lf 16040452267) (lf 16040452267)) (node (lf 9445746397716005191840) (lf 972859992816402452) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3424565)) (node (node (lf 12013723795) (lf 774704903452196892) (lf 12013723795) (lf 12013723795)) (node (lf 175926223028272) (lf 9371981940512506298464) (lf 175926223028272) (lf 175926223028272)) (node (lf 136355080077512) (lf 891795194289569814) (lf 136355080077512) (lf 136355080077512)) (lf 3441003)) (node (node (lf 8117414155484147122316) (lf 13690830900) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14564270279) (lf 16443441336) (lf 14564270279) (lf 14564270279)) (node (lf 991349) (lf 972888583474593862) (lf 991349) (lf 991349)) (lf 85767544340491))) (node (node (node (lf 1089541) (lf 125351037141003) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 8412616112101741101100) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 136904298930377) (lf 5903624713299868942348) (lf 136904298930377) (lf 136904298930377)) (lf 3260681)) (node (node (lf 7527046286980976582794) (lf 139646432870424) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3557187619) (lf 9150593972437638709312) (lf 3557187619) (lf 3557187619)) (node (lf 107598678076773038304280612) (lf 972868788909555732) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473729)) (node (node (lf 85771907383428) (lf 837755298235498524) (lf 85771907383428) (lf 85771907383428)) (node (lf 5033730115) (lf 134704671031304) (lf 5033730115) (lf 5033730115)) (node (lf 7315497005) (lf 891813892027105312) (lf 7315497005) (lf 7315497005)) (lf 3473785)) (node (node (lf 14966579355) (lf 12483117114) (lf 14966579355) (lf 14966579355)) (node (lf 58829174317131) (lf 1103509466953613406) (lf 58829174317131) (lf 58829174317131)) (lf 17114783975) (lf 13690830859))) (node (node (node (lf 11074117765) (lf 125351439925259) (lf 11074117765) (lf 11074117765)) (node (lf 11068532857727317475340) (lf 102260353220660) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1843421) (lf 6493929530858903093260) (lf 1843421) (lf 1843421)) (lf 3326231)) (node (node (lf 1433735) (lf 7114227736) (lf 1433735) (lf 1433735)) (node (lf 101167016493206) (lf 112157300277324) (lf 101167016493206) (lf 101167016493206)) (node (lf 61029808136231) (lf 7453376399873705295892) (lf 61029808136231) (lf 61029808136231)) (lf 3375437)) (node (node (lf 10404224882845061103626) (lf 1116978477548601372) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 125907571876035) (lf 134702523645972) (lf 125907571876035) (lf 125907571876035)) (node (lf 7449976937) (lf 972885282792177702) (lf 7449976937) (lf 7449976937)) (lf 3506559)) (node (node (lf 123708011454609) (lf 125357748158536) (lf 123708011454609) (lf 123708011454609)) (node (lf 112713566560397) (lf 8191020976244990836744) (lf 112713566560397) (lf 112713566560397)) (lf 9187586568371679461560) (lf 16643981323))) (node (node (node (lf 9739988966106397196292) (lf 85767544340504) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707709974640019669132) (lf 136347495596084) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 23623114846) (lf 972870987395973132) (lf 23623114846) (lf 23623114846)) (lf 3227943)) (node (node (lf 1187981) (lf 10469408796) (lf 1187981) (lf 1187981)) (node (lf 103366643826842) (lf 1117018059967332436) (lf 103366643826842) (lf 103366643826842)) (node (lf 9076870067985174806694) (lf 972865490508840982) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375457)) (node (node (lf 1279039888305635348) (lf 11543150636) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 98531217821735768159698950) (lf 1103509462792863776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1007667) (lf 118760410644548) (lf 1007667) (lf 1007667)) (lf 112155286503435)) (node (node (lf 12013838499) (lf 17046683732) (lf 12013838499) (lf 12013838499)) (node (lf 1958095) (lf 828750301493461000) (lf 1958095) (lf 1958095)) (lf 1153055660864929980) (lf 9060401204)))) (node (node (node (node (lf 1335429) (lf 1144016568389681163) (lf 1335429) (lf 1335429)) (node (lf 1324083581831888902) (lf 139654620758136) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 1728707) (lf 118756383113224) (lf 1728707) (lf 1728707)) (lf 3195139)) (node (node (lf 42334217805837) (lf 16643981336) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477613) (lf 1116994970223034426) (lf 4362477613) (lf 4362477613)) (node (lf 7181492323) (lf 7305604288900155785236) (lf 7181492323) (lf 7181492323)) (lf 3359035)) (node (node (lf 1220629) (lf 9150359765465805717532) (lf 1220629) (lf 1220629)) (node (lf 106115557171361) (lf 1117019159479009382) (lf 106115557171361) (lf 106115557171361)) (node (lf 109412288176133265261412394) (lf 972886381230080022) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3285391)) (node (node (lf 4228128799) (lf 15301640244) (lf 4228128799) (lf 4228128799)) (node (lf 128106595147913) (lf 134705744511038) (lf 128106595147913) (lf 128106595147913)) (node (lf 2040053) (lf 1071978771601277022) (lf 2040053) (lf 2040053)) (lf 1116978477548142603))) (node (node (node (lf 4630585349) (lf 136347495596043) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 918828889097732140) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 136354476007624) (lf 6493920523659648335884) (lf 136354476007624) (lf 136354476007624)) (lf 3244301)) (node (node (lf 385055) (lf 1026922976333217816) (lf 385055) (lf 385055)) (node (lf 1466515) (lf 9372062987713613070400) (lf 1466515) (lf 1466515)) (node (lf 130307766132933) (lf 7305703368091958116372) (lf 130307766132933) (lf 130307766132933)) (lf 3162439)) (node (node (lf 84023517438318590189256710) (lf 864776896133988380) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13624713411) (lf 666609718919331852) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 8191237162221244547104) (lf 1957999) (lf 1957999)) (lf 3219847)) (node (node (lf 53328528777241) (lf 112163071557696) (lf 53328528777241) (lf 53328528777241)) (node (lf 13893214411) (lf 5682227753418909384712) (lf 13893214411) (lf 13893214411)) (lf 1693419988264583272) (lf 1106006))) (node (node (node (lf 13221798021) (lf 1117019160485757030) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 1116998268757737524) (lf 130304007577771) (lf 130304007577771)) (node (lf 15101304989) (lf 8191029985643268849676) (lf 15101304989) (lf 15101304989)) (lf 3375389)) (node (node (lf 1695919) (lf 125351037157400) (lf 1695919) (lf 1695919)) (node (lf 135251876954262) (lf 1026932872340865100) (lf 135251876954262) (lf 135251876954262)) (node (lf 131407277777095) (lf 999917874464931860) (lf 131407277777095) (lf 131407277777095)) (lf 3375445)) (node (node (lf 102814874558611) (lf 85769021210652) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907840311429) (lf 118757188919316) (lf 125907840311429) (lf 125907840311429)) (node (lf 202317522370664) (lf 1044953871946678310) (lf 202317522370664) (lf 202317522370664)) (lf 85770966892568)) (node (node (lf 8265006124671624773776) (lf 13690896460) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15906480269) (lf 6051207670890045292552) (lf 15906480269) (lf 15906480269)) (lf 1007725) (lf 837764092583575563))) (node (node (node (lf 79174032212100) (lf 1035913683047514136) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228259887) (lf 136347495612468) (lf 4228259887) (lf 4228259887)) (node (lf 23623114784) (lf 8560081960708442816524) (lf 23623114784) (lf 23623114784)) (lf 3244331)) (node (node (lf 11879587985) (lf 112160655638556) (lf 11879587985) (lf 11879587985)) (node (lf 12953559227) (lf 1144050653250650196) (lf 12953559227) (lf 12953559227)) (node (lf 7047274569) (lf 7231862349700968775702) (lf 7047274569) (lf 7047274569)) (lf 3514795)) (node (node (lf 103914386186389) (lf 112161729380396) (lf 103914386186389) (lf 103914386186389)) (node (lf 1035937878814244998) (lf 1103509463061299236) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 111830139851395718072385586) (lf 999907981276201030) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 125353386082328)) (node (node (lf 15235080355) (lf 868438) (lf 15235080355) (lf 15235080355)) (node (lf 14966972615) (lf 8191075019440519381000) (lf 14966972615) (lf 14966972615)) (lf 14093884496544902529118) (lf 136347495333899))))) (node (node (node (node (node (lf 548869) (lf 102263641767994) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 15033253984) (lf 55528894341157) (lf 55528894341157)) (node (lf 15101173961) (lf 972870987127537672) (lf 15101173961) (lf 15101173961)) (lf 140754603131118)) (node (node (lf 1138699) (lf 426008) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 1144039658134208564) (lf 4228243495) (lf 4228243495)) (node (lf 15101321377) (lf 5903633724897170210836) (lf 15101321377) (lf 15101321377)) (lf 3457325)) (node (node (lf 1812111379) (lf 10469851164) (lf 1812111379) (lf 1812111379)) (node (lf 12684992669) (lf 1144039658134208598) (lf 12684992669) (lf 12684992669)) (node (lf 128108608659657) (lf 8191102048734865047574) (lf 128108608659657) (lf 128108608659657)) (lf 3424613)) (node (node (lf 103914654638221) (lf 126455380754476) (lf 103914654638221) (lf 103914654638221)) (node (lf 40136939708425) (lf 134702523875376) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023651) (lf 1044957171689521246) (lf 2023651) (lf 2023651)) (lf 774704900767711243))) (node (node (node (lf 1204363) (lf 105560230330379) (lf 1204363) (lf 1204363)) (node (lf 15503515811) (lf 94565113954348) (lf 15503515811) (lf 15503515811)) (node (lf 12544308434414017740820) (lf 972886380290555912) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3318163)) (node (node (lf 112710479126669) (lf 94565113888792) (lf 112710479126669) (lf 112710479126669)) (node (lf 105564995961004) (lf 918839882737614912) (lf 105564995961004) (lf 105564995961004)) (node (lf 15504007363) (lf 7305631310497920057364) (lf 15504007363) (lf 15504007363)) (lf 3522875)) (node (node (lf 46732801155093) (lf 1008892084880834588) (lf 46732801155093) (lf 46732801155093)) (node (lf 869298094524989600) (lf 1103464381204840456) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7315742797) (lf 972865490777276442) (lf 7315742797) (lf 7315742797)) (lf 3359091)) (node (node (lf 4228112407) (lf 105565599039546) (lf 4228112407) (lf 4228112407)) (node (lf 119310502109321) (lf 1103509465343000646) (lf 119310502109321) (lf 119310502109321)) (lf 8121147479) (lf 1105972))) (node (node (node (lf 4630683653) (lf 136348502523990) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 1116987273641639980) (lf 26941055131685) (lf 26941055131685)) (node (lf 14967005339) (lf 7453151215494289850380) (lf 14967005339) (lf 14967005339)) (lf 3293455)) (node (node (lf 1187975) (lf 105558888153112) (lf 1187975) (lf 1187975)) (node (lf 1387172460461588500) (lf 1117002666804428872) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9003056068993060733092) (lf 118759605043220) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3342663)) (node (node (lf 18143619768341) (lf 8412634117704157593628) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235342531) (lf 1103464382010146836) (lf 15235342531) (lf 15235342531)) (node (lf 140203773452495) (lf 972870989006585892) (lf 140203773452495) (lf 140203773452495)) (lf 3473789)) (node (node (lf 87046200935750735069642768) (lf 126456722931776) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1495254455082893380) (lf 5534689829625983565832) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 136905775456441) (lf 15301927012))) (node (node (node (lf 319495) (lf 1144050653854679160) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 1026932871938015284) (lf 130304007577741) (lf 130304007577741)) (node (lf 105785658228184424395685918) (lf 972862191302819852) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3178785)) (node (node (lf 3288473613) (lf 1144037459110920216) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957909034) (lf 125351037157460) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 135805726941351) (lf 6051252714582900473878) (lf 135805726941351) (lf 135805726941351)) (lf 3539285)) (node (node (lf 6862900449933387776138) (lf 9150593952646429409308) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1026932878649892996) (lf 1103489670912180246) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 958563) (lf 882806693846089776) (lf 958563) (lf 958563)) (lf 94560952975371)) (node (node (lf 2885984291) (lf 139651667968076) (lf 2885984291) (lf 2885984291)) (node (lf 7449731147) (lf 7305586267904576503816) (lf 7449731147) (lf 7449731147)) (lf 2105533) (lf 94567328989228)))) (node (node (node (node (lf 286739) (lf 1008908580172857402) (lf 286739) (lf 286739)) (node (lf 125905692565637) (lf 136354743648356) (lf 125905692565637) (lf 125905692565637)) (node (lf 1008919579920498832) (lf 8560081958509419560968) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 17249067257)) (node (node (lf 614411) (lf 13690830872) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 918836584202731578) (lf 11879702695) (lf 11879702695)) (node (lf 17248821465) (lf 828744804740546580) (lf 17248821465) (lf 17248821465)) (lf 3309873)) (node (node (lf 12013707411) (lf 6862963500321660567580) (lf 12013707411) (lf 12013707411)) (node (lf 11732696719620923834398) (lf 1026943867457142880) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 136355080093924) (lf 891813891356016662) (lf 136355080093924) (lf 136355080093924)) (lf 3408231)) (node (node (lf 8117288054694580748428) (lf 12482723892) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13490512069) (lf 118759067967536) (lf 13490512069) (lf 13490512069)) (node (lf 1859763) (lf 118760543928382) (lf 1859763) (lf 1859763)) (lf 864776894657298443))) (node (node (node (lf 1597587) (lf 112157300195339) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 837764094462738476) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232641372183) (lf 8560289124092278980616) (lf 52232641372183) (lf 52232641372183)) (lf 3178761)) (node (node (lf 6346382602072256233604) (lf 126450682724376) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105564995944592) (lf 1144019866924777536) (lf 105564995944592) (lf 105564995944592)) (node (lf 57731139018789) (lf 828752501322055700) (lf 57731139018789) (lf 57731139018789)) (lf 3350935)) (node (node (lf 85771907383428) (lf 1116978477548339228) (lf 85771907383428) (lf 85771907383428)) (node (lf 1153027619828400288) (lf 101164197568520) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 892973) (lf 7231871362397781671968) (lf 892973) (lf 892973)) (lf 3408249)) (node (node (lf 10805829783) (lf 123157785346106) (lf 10805829783) (lf 10805829783)) (node (lf 128107668906121) (lf 134705745428584) (lf 128107668906121) (lf 128107668906121)) (lf 17114800375) (lf 12483387450))) (node (node (node (lf 11074084997) (lf 123152416636939) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416781) (lf 1116987273641803820) (lf 59926672416781) (lf 59926672416781)) (node (lf 122060556288154) (lf 8781316788803793485836) (lf 122060556288154) (lf 122060556288154)) (lf 3227927)) (node (node (lf 1433739) (lf 123151745450008) (lf 1433739) (lf 1433739)) (node (lf 16577405095) (lf 112157300260940) (lf 16577405095) (lf 16577405095)) (node (lf 61029942616135) (lf 1044916484390240276) (lf 61029942616135) (lf 61029942616135)) (lf 3244363)) (node (node (lf 1261025489527685140) (lf 1026906483659014172) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 55530505183301) (lf 1103473178103300116) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407076245678) (lf 972874287541518372) (lf 131407076245678) (lf 131407076245678)) (lf 3383707)) (node (node (lf 123708011454623) (lf 13422461000) (lf 123708011454623) (lf 123708011454623)) (node (lf 14832738507) (lf 7231790284410349322248) (lf 14832738507) (lf 14832738507)) (lf 9445854497302812360920) (lf 1106026))) (node (node (node (lf 1368199) (lf 85765396856856) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486564) (lf 125351037141044) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 17114587295) (lf 972867688861040652) (lf 17114587295) (lf 17114587295)) (lf 3195173)) (node (node (lf 9731940489) (lf 126450951569432) (lf 9731940489) (lf 9731940489)) (node (lf 103916399583387) (lf 1117015860944044116) (lf 103916399583387) (lf 103916399583387)) (node (lf 8781695141208057757862) (lf 720658407912374294) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277151)) (node (node (lf 15944730714125) (lf 1116978477548781596) (lf 15944730714125) (lf 15944730714125)) (node (lf 98530627489893313900199942) (lf 134702523744288) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974899) (lf 1071957878195994672) (lf 974899) (lf 974899)) (lf 102258473893899)) (node (node (lf 6644097059) (lf 15435874388) (lf 6644097059) (lf 6644097059)) (node (lf 1695947) (lf 8559964864919107715080) (lf 1695947) (lf 1695947)) (lf 1941725) (lf 105557411659787)))) (node (node (node (node (lf 1106053) (lf 1116994971229945914) (lf 1106053) (lf 1106053)) (node (lf 125355399856260) (lf 139653412798566) (lf 125355399856260) (lf 125355399856260)) (node (lf 123158994157712) (lf 118759604944904) (lf 123158994157712) (lf 123158994157712)) (lf 17249018049)) (node (node (lf 1663115) (lf 15301640216) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 102261695610938) (lf 16040452263) (lf 16040452263)) (node (lf 1859683) (lf 8191029990041315360788) (lf 1859683) (lf 1859683)) (lf 3473717)) (node (node (lf 14161207443) (lf 774704903586414620) (lf 14161207443) (lf 14161207443)) (node (lf 175926223028256) (lf 9371981942711529554020) (lf 175926223028256) (lf 175926223028256)) (node (lf 61030076604459) (lf 972885281718435862) (lf 61030076604459) (lf 61030076604459)) (lf 3457387)) (node (node (lf 8117414157133615890572) (lf 688180) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15638012103) (lf 14497022075) (lf 15638012103) (lf 15638012103)) (node (lf 958565) (lf 999917877820375110) (lf 958565) (lf 958565)) (lf 85770967367708))) (node (node (node (lf 872488965) (lf 126452897726548) (lf 872488965) (lf 872488965)) (node (lf 102816082665643) (lf 900814490588217388) (lf 102816082665643) (lf 102816082665643)) (node (lf 15034163400) (lf 6051198665889813790732) (lf 15034163400) (lf 15034163400)) (lf 3293449)) (node (node (lf 7527046286980775231620) (lf 918836583665713176) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3557187603) (lf 8486529200181396406336) (lf 3557187603) (lf 3557187603)) (node (lf 107598678076771388835266596) (lf 828755799856988180) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506497)) (node (node (lf 10470203524) (lf 837755298369716252) (lf 10470203524) (lf 10470203524)) (node (lf 6644342851) (lf 1103509461182251016) (lf 6644342851) (lf 6644342851)) (node (lf 15906676941) (lf 1044936279357980704) (lf 15906676941) (lf 15906676941)) (lf 3506553)) (node (node (lf 14966579351) (lf 136351925076026) (lf 14966579351) (lf 14966579351)) (node (lf 12175202411205714526218) (lf 1103512766159634536) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2089207) (lf 1106004))) (node (node (node (lf 13221601413) (lf 1117018059967332363) (lf 13221601413) (lf 13221601413)) (node (lf 11068532859376786243596) (lf 1035930175722176564) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1810637) (lf 7231799293808627335180) (lf 1810637) (lf 1810637)) (lf 3408153)) (node (node (lf 1695879) (lf 136347495596056) (lf 1695879) (lf 1695879)) (node (lf 135252279705766) (lf 1117004865827684428) (lf 135252279705766) (lf 135252279705766)) (node (lf 108203214782563847118798918) (lf 972886381095862292) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391821)) (node (node (lf 87421711769747) (lf 1144000075715477532) (lf 87421711769747) (lf 87421711769747)) (node (lf 125907840311491) (lf 101165002874900) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449976881) (lf 8191237165519779430438) (lf 7449976881) (lf 7449976881)) (lf 3539327)) (node (node (lf 864779649745649808) (lf 13422641224) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14832738501) (lf 8559955857719852957704) (lf 14832738501) (lf 14832738501)) (lf 1040507) (lf 17046757502))) (node (node (node (lf 79791760533807327459983364) (lf 85767678558232) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709976289488437388) (lf 139646433132596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 193520556818464) (lf 8560054939110678544396) (lf 193520556818464) (lf 193520556818464)) (lf 3260711)) (node (node (lf 10805715081) (lf 102265050841116) (lf 10805715081) (lf 10805715081)) (node (lf 103366643761306) (lf 126450951569492) (lf 103366643761306) (lf 103366643761306)) (node (lf 1908841) (lf 8191075027137100775446) (lf 1908841) (lf 1908841)) (lf 3408225)) (node (node (lf 1279039888305635340) (lf 102266124582956) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 127007486189767) (lf 134702523777060) (lf 127007486189767) (lf 127007486189767)) (node (lf 811091) (lf 999906881764573252) (lf 811091) (lf 811091)) (lf 9060384792)) (node (node (lf 15235063971) (lf 15033172054) (lf 15235063971) (lf 15235063971)) (node (lf 13893198023) (lf 7231844327605877866504) (lf 13893198023) (lf 13893198023)) (lf 2089087) (lf 5771788299)))) (node (node (node (node (lf 1597573) (lf 918839882200645643) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 918828887084269612) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728659) (lf 1044909887320473608) (lf 1728659) (lf 1728659)) (lf 3227907)) (node (node (lf 80999653353768227677749252) (lf 17046683672) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132681342992) (lf 1026922976736215098) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 106993846205060452603936802) (lf 972862191839690772) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3391803)) (node (node (lf 29139004465171) (lf 837755296490618908) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115557105825) (lf 9372063008604333998182) (lf 106115557105825) (lf 106115557105825)) (node (lf 109412288167125515646877738) (lf 999917874599149590) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3375473)) (node (node (lf 6375612447) (lf 15435874356) (lf 6375612447) (lf 6375612447)) (node (lf 14564270277) (lf 1103490773510832196) (lf 14564270277) (lf 14564270277)) (lf 2007269) (lf 1144000076319801372))) (node (node (node (lf 1409392645) (lf 139647037456468) (lf 1409392645) (lf 1409392645)) (node (lf 837765199746654346) (lf 94565114216492) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 136354476007624) (lf 828743704692031500) (lf 136354476007624) (lf 136354476007624)) (lf 3162383)) (node (node (lf 647199) (lf 102261695397912) (lf 647199) (lf 647199)) (node (lf 12550824099) (lf 9150503904843137646664) (lf 12550824099) (lf 12550824099)) (node (lf 130307766132901) (lf 972874286467776532) (lf 130307766132901) (lf 130307766132901)) (lf 3211591)) (node (node (lf 10256777031044749778950) (lf 8486367050803601473564) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 14161584323) (lf 134702523580428) (lf 14161584323) (lf 14161584323)) (node (lf 7449960551) (lf 8560172043696106668064) (lf 7449960551) (lf 7449960551)) (lf 3375485)) (node (node (lf 53328528777233) (lf 12885590080) (lf 53328528777233) (lf 53328528777233)) (node (lf 13758980291) (lf 6272523563778688778248) (lf 13758980291) (lf 13758980291)) (lf 1693419988264583272) (lf 1138774))) (node (node (node (lf 7231862348606289805445) (lf 136347495776267) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 1144019866924613684) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832738461) (lf 8559964867118130970636) (lf 14832738461) (lf 14832738461)) (lf 3440925)) (node (node (lf 7600842271574581133446) (lf 139646433148952) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16711688377) (lf 9150611993433217990732) (lf 16711688377) (lf 16711688377)) (node (lf 131407277777063) (lf 1044953870738718740) (lf 131407277777063) (lf 131407277777063)) (lf 3391829)) (node (node (lf 10537361555) (lf 1116978477548617756) (lf 10537361555) (lf 10537361555)) (node (lf 1026932878649893058) (lf 1103509461987557396) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1657385143260479536) (lf 972874287944171562) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 85763786211339)) (node (node (lf 1008911880453079184) (lf 13690912844) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8707854107422429315212) (lf 6124994647185017716744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 208915397509228) (lf 864785690750451723))) (node (node (node (lf 900799099506311300) (lf 85769020735512) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 139646433148980) (lf 7449485359) (lf 7449485359)) (node (lf 15101321437) (lf 882806691430170636) (lf 15101321437) (lf 15101321437)) (lf 3260715)) (node (node (lf 1319057) (lf 10469670940) (lf 1319057) (lf 1319057)) (node (lf 12685107373) (lf 123152416637014) (lf 12685107373) (lf 12685107373)) (node (lf 8121032805) (lf 972867689532129302) (lf 8121032805) (lf 8121032805)) (lf 3539297)) (node (node (lf 103914386186381) (lf 11543412780) (lf 103914386186381) (lf 103914386186381)) (node (lf 1035941177416278150) (lf 134704671277094) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023669) (lf 1071965575314260038) (lf 2023669) (lf 2023669)) (lf 126452897726488)) (node (node (lf 12013887651) (lf 16643981398) (lf 12013887651) (lf 12013887651)) (node (lf 16040714439) (lf 8560009900915381501960) (lf 16040714439) (lf 16040714439)) (lf 14093884496544902529086) (lf 139647037456436))))))
set_option maxRecDepth 524288 in
private def p24142 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x60c02981369d9f06c424181d8870301c41c046ad9c8e0cbe37886ac864f0cbc2f383269d9b069c33c46d38d5e1b4a09dc105028e04ea765c27501e60ab2764c093036a3b02763c0fd051e0aa2762c1af01bd3a660278de09b5702546d5464581b63a62061c645018501f6025806b00f937060278dc09d8704041f880de9d83040475fc3f301bd189e31380a29d7b0a441564e3780c6030c0318e369d77023472a4e9d82063a7275cc6bd0c5d3ade037839709c20dfa75ac3c308210eee19c83ba9c3b0a0470e4eb382021b0271dc6bf0d9b1cf436646c1812a0a3406f463f80c6030c31f873b0c5e01e4002821a8c87030c71d813c800f030c31f86430e761cac31786c100ee001c1b74eb180de0a3c06f4eaf819a03741544ead88020a5c2a84eab806e028a338c67101853a7e07583e31d3d3aa607583e909a63a7a753c0c30c8618cc03c4ea589221052324c64901853a8e031814b02793a8606480d905510eee28b83ba9d3f0e24310c0630c411aae06186450e3a1aac1864e9d885e395273ac14b1ce93a6e31f80c28437086c10f4e9981b21542394c7430e5215f274bc491072a105274ac063007601d2749c14b01d209ec33c4e9180c600f41c580769c4f066406480d90bf60c3c18882ac8cf3018c72386f10cf2087400780051c4d391e03186370ca6391a338c67104453a3e2fd830e9d1b1c743554e8b81b20ab2340c6f10d013a2603681b702893a1e092812314a53a160f982729d070cb417046c78d5e1b1a740c10b0265189e31380c29cff015412f81f30421190632080c29cfb0c841704e5b9cb6071272ec0591cb939ee084813a84630b941184e7381b239ca73cc08d0461399e2ca8e669cef0c2418a469f8e861a7a73ac06301d2066c0e2813b0c9e19aa739c0c905593856035804d1c29377e035804d1bbd39b60798e6c9ce303f4156437980e20fc419d83789cdf01640994a73851e0ab2496c7310d6522c643f88b114e60494496487f90fe048c093895290ff2354094887e9cdb098c15445bf8b7e39ae2ef872f0e861d02315c62b0dc939a649c8129152d399e2d185be8e631ccc39846478c8e030a375c6eb0dfa1d5236fc7430dbd39962cd82b3058918062d584630c01398e15982c29cc30fd42a84e5f87ea037a72ec1f1042137ee2cd82b31bf537760278ddc8ceb1cac33a4e5b8cd618ce39586329c73019c71c4e5980ca04ea72bc14b0389395603280c31c7605026fdc2c31bf60ba234ec74f0d39394e07f849103bd392e2cd82c31c2216fa71cc03900e918ee39e863a9c6b023403381eb1c9608cc339867b8e7a19ea338ce390ce90cc60e983308c73019c72546278c7e1cec31c461b8ce219e430d86270c5e1b1471a4e518c86030a310c0c30c7e190c30d86210c5e1b0471ace3500f1393e39586c09c9b19e437886c49c9707ac10f4e49867210bc1ba4e4780ea000c09d468d813e0a7c31d873d0d19391604b8e4387de037a720ce3b018538fe71b80c28c9f1cac3274e3d8a82227a71dc64f1c731cac3214e378c8a374409d468f8c4e1a3a71ac00706e1192e39d864a9c6701d470dc0c31c3618ba32dc71d0cb5388e71186709c63068409d4e2f8e7619c232cc73d0cb11af639d86bc9c5b196c38e86d09c57199c0e34e2981da07140618e1b0ccd01f6077807c8ca3194438e86769c4f04ec03a8e258c96388e39d862e9c43189c33c4e1f8ea21c4e3a18712843719e406186270c8d084e109801d04350e9e1d380829c3b07ac10e4e1b8e7618fa041c06b01051c8e2af86298c521c8a6d2cda50b793866038833b06f9385e00f8031042101fe028807e8e9b17fc316c74d0c5a1cfe39f85de9c2b03dc03e4dfb9bf61a720fec1fb03fa164a053c30508be029a315c62b0e6d384e0de84769c231cbc349c7430d25383e2cc841b084910c62d6836d0861383606e84709bff177c23c8dff0e81382e2d9859d0c2e0b7c2e94e098df618ac35bc6b7062d07de0fb80329bfb37f4703c74d0c5a1bd423a4e05838611da37cc4770b32106c37c86e10849380e0e183169c031b7c6ffc7430ded37f62eb86009bf71d3c3484dc9858a1a562ef8dc90d2917062ca85c09bf3197c370c7330dc137de2d786068dd31d3c3744df585ea0bdc15f823c9be71ccc34a4df184020a5411e40a783a2029c0c94daf8b0236ba6f7c3050be937b6149823c9bd711d420bc7310e661be2206c40d019a105a6f4c60f0ba1379e2cc841b0845379600d802f06c1378e0fa81f305f137860358ddf81f201f26eec06b075e020a6edc6131bb30c0c2fa4dd7819a036c0ec4dd580e20de26e9c6c31ba31c743284dcf81a2035c0194dcd8a56165c25c8dcb8bbe1c1c6e4c7330e8907de0fa81f70b25371e03883f706f137162e6843e9b8716c42ea4dc181ee0786035807c83b7078406481da9b7f01ac1d680809b7b16742d785d29b77121c6dcc3f30829124e19082ac890b124c24685f488ff121423f85f487470fc4038838f06760dea03fc06b01f60e8c03f4db78bbe0c543a087430d6136d629d85831b67117c18385f49b63160c6d7c3051b5b117c2fa4dab852a08fa6d4c1f90475369e2ca85bf096a1cbc382c7430e09102e2ef86870e4a1d1a202c4050816037a6d2c72d1b471d3c3a64da18b2a169c2e04d9f8a5e0a742b143c78a5a0f1a2dec5950b79) (q (ReplayFast.packedGroup 6 0x16e42c94f8d81ba0334115801d01013dd61fb8f749c83066c720813e855f08b417942a7855e032c15346b39be61aca7c5c2b905e53e2622f80ad032d3e1e4d184ff13391b7636e8f859b4617f224cc49909693e0e37d8754826f185c2fa4131826e006c0984f818a8217fa7bfc5b30b9d3df6295873e9ef71c347b34f798b321c027bbc0f508253dd61a1837a9ee719940bc43678b361c021afc35f003e0d9a7b8c7010c52158a7b7c0f501653db637287409e6b149479a4f6b8dbe1c14259857708453d9e2918f6685d70c241754f3d8a5a3cf27b4c7010e1a147a350c6a11be639927adcf5b08493d9e2a0851c9ecb074c1954f5d88b23d727b1c6630e813d8637986d49ebf1bdc23a4f5d82c211327adc6e50e6e17027acc6e108493d5e2d185c09eab070c23e4f538a5a0f227a8c4a5094600ca7a7c425023a065c0dc847c9e9b0bfc2fa4f4b853a094a7a4c12902f13d1e38687009e8b1a7432e4f438bbe15a42e04f418e7e0acc34e82ec9e7f0acc1764f3d811e02241e44f35811e023479a4f3b8e621c5279cce6b0b8105de0458089038205da79bc1b906553cd624d851e9e671b6433046c580ce1b147278e211e633944005821e9e5f023c1f386ca9e5b024407880de9e57006c1084ef386760e446ea41c5838a3bcc04f4f2980ae02c2793c059042d3c9619c83891d730dc475c80789e4706c407f8ebe9ba70194217873b1ba60502186c27d06260c32790c59f042d3c7e01e80eb071601e2355c27d06261aaa021c0e7078a010c3134f1d88ba065a78dc03d070e0dc478cceb900ed3c5e0d9811302cd3c5629d83de9e27033406585509e23027c77981c69e1f069c72c4f0d82ce04642254f0b85523c2606e84109e0f014c0994f058756021216dc3a905b53c0e08082a89e0300ec03c4eff87e611c2745ce8b03ad0d1e1a383450b25388e711821e864b0d041b0431f864a0c7c2fa4edf87e60eac20a4e4d83ca3b7c74a42219c9a088277ec10105590e4e1c9837a9df7121c0ef4ef9863617d2715c64b1c553bde14882a89d8b01b47624dc58922371277ac1c701423bce31d86689de30ff41bf4e4d9c9a0dca777c2b305cd36fe07d8dbe9ddb00c410b4eeb87e23752774c651043d063e078818e84d709ac13485f49dcf10bc0a04ee5890210526f1cde304213b8e01182109dc301e47118e1c9dbf18bc717821c9dbb013c0f04edb87e20e02138c3ff01bd09b613885f104d93b6629586fc9d8700b410c4daf86b214dc6d784c29d5713041b14ea98c7a193c72c4ea381ea0f6c0594e9f8d0208ca74dc5df0d720c5a1a0c341067e164a749c0751c4a38c26dec60f1b79392631685fc9c6b1d0437d84748d1b039c020824d0d1937ee36d87408e9f042c0a2474b87360dfa3a4c14b1c610b6e2e68512831f10540c7841085ab0b542c582da8e8f088c3a2ce4d06e11a36044868c8c4f0224313421b80ce086a338c0670ce11d0e0478e9e8e7b09ec754461b80d2186a118c08d04610eee04783ba8e770f94724413b833604ea399c0711d851cae0cd8ea28e4f066c749472581123aaa38ec2811c691c5e2ed8dfa8e230164108407980c601e203ac06300e901de031807680f7018c03d451d8bb2147228fc5d90a3d146e2ec851a8a33176428c44b78b2e12da10ec0670439028e04480a28467023411941538116054a0aac08b02a90dc60348370813f022404f43b9811e0ee21b7c06906dd0dd6034837486e701a41b9422180ce088210fc067043d088e0338222828301940a0413d80ca04f209fc065027d0ede04783b68143022405042c58b360b12163c59b058d10a62cc8428884f166421344258b321092161c59b058508d604682348bfb175c2fe42e78bb60b9a176c5db05d90bae2ed82ea85d3176c17445c38b2a170a211c599084517fe2eb85fe8c07175c30144b98b2e12e2259c597096512d62cb84b48e0f1ccc38346fd8e861c9a36bc7430dad187e395861e8d971cec74d46bb8e761b2a35cc6bb0d711a9e35d86a68d371aec34d46898d761a22332c6bb0cc91bee37e86fa8dcb1bf437246db8dfa1b6a331c6fd0cc51c3639287168db31c9436c46c98e4a1b22384c7250e1115f63a7857c8de71d3c38846f18e9e1c32357c6af0de5127e378849e8ddf1c74377466d8e3a19b230ec73d0c3919be39e866e8bbf1d2c2ef47418e92177a393c7410bbd1c063a385de8c4b1d142ef457d8e4e15f224fc701093d005631280148c47188c00a461f8c3e005230ec61d0029396e07480631cb538760338e1c9c6304240328e309d6f0fc475b4e638b36398a300c5d70c0137c604a8df09bdb02546f64de98b3a37a26e1c59d1b8536ee07f8dba816f024405b40b3812202ca262c59f09890f0604b83c0845701bc1154243812a090a11dc095047508f604a823c847f025411f4da9812a36a2120c0950481173e2ce85ce86f701c41bd408580d60212058c091016102be04880ae816b024405a414580da0512261c59f0985132e2cf84ca898f167c26344c98b3e1322040c06b010117462ce85d08bab16742ea45d38b3a174a0b3c09302cd0df6038837c86ff01c41bf4dc78686371a76bc6110be93b5629b85f49cb7396c03a4ed387b61042343c7250d0d38e60758e38831f0f74242418d831e17cc0c64ed184fa03b4189829e9cf7068c0338e7a8307) (ReplayFast.packedGroup 6 0xb1c34b84b8a10f0e0c75450839d562e8231cc2810c711c461308710a0d7008400b8134a08301c40368d1c830b008400b8185025940fe012801708b60d82604c2ff02cd18f660482490fc50dae13d81e5049a189c051836b0c7a19d410f431b86363bf27f5c30702693b962d785ce9d57009400b859f06c5338e15c82f499b716dc8204cd981ae031c1e8841083df416c0f74cd39fd63992658c025002e0d8c29b83609957104429b8514992f15bc16241ef80e207bc66c90710902335a0f7c38301ae031c0f78389192e337c7728ce2992f420c3e0838303de0e1c64b806d0902121c64a906b1951325e0368cdd192e334c2488cab207e03a475483c3079a336c1f18339076e1b3c75586331d2a32c2754c0d7018e10425eac16d1d5107be0358bd5070607bc158843d17a507be035848117a507b60f781ed0af942162de857d0e59420e2399070a103126c29284b4a0ff1284262507d8042005c22f8134a0f7145428984a1099141e606a80c70a2a14e41545077860a0b82366c6cd0ce541d61438678a0e713047935071870640ca279c693058d13be279858709dd41be01280170b3e0d8c5ac506d9a1a052c6994eab804a005c755417d8042005c0be8134a06b130481a4ea9806e3aa40504cf380e201b46798149194d41a62d185fca0cb0ce41db50638e5e417e34982c29d73004c0028eb89bd316bc6f44431883610c27ffc06d00d6417a7c2c5391bb53c6e2d982df1ffd350e29c85f497fb0ccc78d447b8d2e0b0a158c76120d2034c06381df1a86418c5fe806b05623e145fd42b180de01b43e087a71f0a11ec67a86f702921a4c16282b105b9418e06b80d320c5350e83282df17fa01b468f906701a6031c0ef8d4320d7052c3b0506985be4192833c06b185541965fe8d8101ae034c832860f08e1419606b80d30ba6418e2d78470a0bf33b482f8bcd00da01ac830c14717c5417e0368ced00d62fd2676cced029605346474ced99460524676505d843e19440a0505b8042005c099505985be077a81fc149029632aa7c2c7c103861ec25fed055207e034c06b84710ec201ac063806d0042005c5fe8bed05be077c67b814d0266325a5fed03f01a6035c23887611f0a0b7c5fe50579066049c3fa4bfd81a6035c23880c700d6008400b81df17fa051c0998bd49f0b034c0638021002e05240a582df03be04cc65546f59f0a1bd282ac06f00da0b52829c5430bf9414618a87578d721d5a10cc017004614dc29d82189f130c1c7c4504fa0720d8a826c77f20721df281fd03f0ec21ef43e087b705be1ec40e1847b0dee1b7c81887a6a097035406382aca0930bf419647f18f261fc2823c4590be94116093903120873f74732504180de01b415c82dca07f16bc6f483a9086d40f6038806d00d6343c60a814b1a691dce3bf877306da1dea81dc539099540e6038806f206f12842785035802e008c10b503381ae031c20a5031824e383a7e9c5ed1fa50c360ce830ca05f09ec10d461b8c36087a816c243047a40ae15c902985fe0bd2813c1b3028940960f283a78512087a077c3710182087a025c04b01dd014602883a6a0470ffc1bd502189c23eca80fc0db019a077a6d6c5b70c0d253e1808dac91a3016c1b240ef81de0202456c2fd1f1521ee45688d110f6049c4a748d1824604a446848ad915a24a40928a6e8fe31d743bb81290ed11e4e3f88789024e1e4a3f8c12502461fc280ec06f045600a406f501b85fa17d280cc5b50c09405e2d285bc9bb318646ec4edb9db60ec280ac04d0105404e24d84b2a02315b42b78fe0a01f16dc7ec4e1f9c3e17f2806c3511ed510862bb8421096d3fee2508ffa9bf71c0436c83ca878f37ec1e3500b8a7e127428c5009860e14ec0568272a00f0d541ad8032816f015c05b50058532157a801cd7918360e1c6bf4fe78b363f9a800c5b11fff185c2e84e239c4601e27fec1251c1d3fee28384c29ff3025c0498459089d3fde6d185fe9feb1b942114ff38122009c00c8093026606527f8cca3193605b461f4fef8d2639927f6c2c51fd71a6c39c85c09fd3024404a827304da14e47e646978e121a5a7f1c3050122024c7f14f739ee6177a7f3c6951cc53f9624d84b49fc711740e981929fc310947efc2c51fbb1a6c3734fdb803200a41084fd98c2618227ebc7010c5215727eac3030122006404a80291bb63f4e79082748e471c8c3804fd18e021c242594fcf8e1a146a792c3e31e493f3600c8029042d3f2e7a3851a9f931c047e3c6290ac13f162ed86fc8fcf148c29787e685cf176c173449f893e00527e1c2b31b9118ae3158424819f033c06282a89f8318a43804f599eb218927dfcf6d08453ef62ca85bd0e5e1c1437e8571096931ae0b78c6a9f770a4c0fc822a9f733a44712ce251cb13ede1478fb29f6b27b44ee834f139d09462cd86930dfa094416342e78a5208bc39f869d05cd07fe0ff82010b253ece0f8822a9f633dbc18380b09f5f03242094fad8202104a1c9c33b07253eae07e832105493ea604783e50d953e9e14381ab1ca13e9602980f304b602ca7d1c5a90bfd3e8607e81b101bd3e7e1ff837e9f3b0fc420844998a5612627cdc29d1b6d3e662af8f978c521cd278ccf1906dd3e5637d87409f2704140848c328c8701943214f9180ba130410b4e7980ba00ca0f3c1e7049639e2253c4a71f1f))) (q (ReplayFast.packedGroup 6 0x62c603825b05512f16037806b180a0a1c60e4b9f8e2204d41c180d7018e10540358487043230aa388c06b026a010c1c180d3018e051c5fd871103be121c615842f20ad1c46388903283df010c035876103de2e7c0a48c16973f07bc0368d1083df1d84021811d03de3ffa421c0d7018e3b4a357ccb11d56035c06a80c71dfa104420a82a907ae376233cc3cd082104f60d4842f027904d6421813483df0e0c364413580e235ec0f780710cf2210c6b88843008604d482081490d5d210e1c186c903dd20b6126809e8fe30a7418c471183a61fc2357c0eb00e201bc0368d1d1ab2363c13d8ecc84c3098413446798642412a0c3c1870be9119e1c58b9e83df010c09a81ef023a33cc3b043dd8a56177a1c6ce3904f6386a1b5c0d3018e008400b817f181202ba0f7c07100da07bc0cd819d1a2907be1c180d7018e105409a8043029a03a401c81ef0cd618cc03a42a589160f72134c0171dc5085619182a483df11cc09a8043029a03a40e3804302d21fc20c5c08d03d618720c2c1711de904d6838806b00e201b45f38043026a2fe40a38185211601ac0388c29182a062c3c085c909fa1404826418b80e201ac2818c28830b01ac0389071026a2fe461384f7008601ac038806d17ce051c60a85cd06d60e3209ac06b00e2124461340438706035c0638415030a010c09a806b0922416c5e44135842a11cc0c28135008607bc1c1807100d6067c1348b2d179a305460983e90666122c233867917820f740c5906a8cf301ac030808901ca19241438c1088cf01ac0388c1500da2f8c21783e901ae035436386af06ea119c26684d50bee154c60d4269830a01c4035826920b62f421eec48f0bea035c06383dd082109a60f78043026a0614245871104d20e0c036806b20b62f3c5e38385085e2f5c33c8c888e2307bc0218135030a09a438887e3891e17d2388c06b0042005c0998b248cf301ac01080170b3a173430a8bd7184a20cc0978351069a11744218ed5105918f61c1806d00d62c9c5f2838517de122c24785cd0cf109a6036806b0c7a09a45e38bef20d6173483b463d80d60e1482d8bce84d310bc06a806b00461f8c1348bcb17ae2f1483587111fd60c04607823b0c792f2e2f985ed0be2005c01185cd042237641704269802e008c13482108fc710bc2f88383191617c40358bd71806132c7f587e30fea081c4214215830a01bc035905b17950616038806f042a061482d8cb28cf332242fa4185842a010c0f79071092232340cf905b00e201b4649814b030a03a433c4c8d80e2416c6534c8b8b9a41ea644c0d7018e32aa051c24d01451b2624890328c4f1284261436b8d921e0439a85c2842b41c410a8387026a010c036849120b632440a58ca4842b07bc1c18043026a0e1c1c49087042a0866217877a842b035c063806d0042005c6868b671922346c2e68781082a170c239845b0922123c3978cf10d2603a40cf812d0ed205a473281c70eda19ac18086330bea3a5410c8cfc826b0e0c012801706c2008400b8133026905f6036806b033e06a45ed4135808604d40f7817d20e2423422d83c307d20e0c75580d500da32c41ed8491091e30c464385f5033e085418d8c8c842b01b40358bc701c600dc1c48c9900de322c0308017004609ec1b58627042a3222641d04b06470c8c77c4215848a130410a48238b9a0aae1c1843a830b01bc0388cb3050e33320bec04303de0e0c838905b091601c47558cb1091e17d42488025002e329c1b0806b00e22f440368c93029603a40d4847308c2034c1e183cd07b63354622808f07ca00dc0be8c9d030a3c340b48ef4830b01ac0388bd101d20354063806105c60bf417f82ab199a1aac65e417d829603a40c2413587063aac02181ef01ae031c038806d004a005c09a8cb106c20f0c1ed8823198a343c64081a902fa10525eac69b058d05f60358071182a038c0368d0f0922123c81e8d350bea05f40c28d2a9047416c1c1804303de035c063806d191e10bc20a84911ffe1dea09ac383004a005c1eb83608087010c1c180250042005c411845b08ba0d8409a8bd49047010c1c180d7018e103c1eb882317ab01c40358bd319ae0e1c668482380860e0c06b80c720fa103a0c7c1c108f906160848bd4808741bc0f784610706035c063806d00c2008c7cb909120e2010c1c383892106063c4118c951a16345c690818501d632c4839848519fe104467a803b07860f6c0cf836b18b5208e0f7908d0085063e23080d7018e01bc0368cb51a0a35546ae8185085e063a021c07100de3564038806d1a3a41bc03880431ae1063e4118410808707bc0d48f9720e211841c180d701aa031c0388061004609ec84a814b19ae2e946a08185090a32c46c8818f19b2104478a8c831b2a0f9411e80430492358a84ac27b1f2e03ac0f781a90cf138462de8e110589424e075827b0d96190c317800300e9424603881ef00da35ec8468d109f2f07bc038806b184e01b48468bea9047008c7558cb120e60f6c13b87e30bea13dc2e586190c22211c411884b1b3e3e5c73341858bce061424a508f8c3217d418e8494a0df01ac82d8bd320b60e0c06a80c7211e0e1c8378cd120663bf46588dd90551423e0388cd6a11b10bc3de4d999b220e2c6cc4d93870e0e246c9508b80e201ac613508983d6086a7f5c021002e3faa25cc533040e) (q (ReplayFast.packedGroup 6 0x8141634be180ca390243cc127025221e25efc4d302f92f762ec8f688e2f0c2438b4bdb8bae1bf43978e6697b315a437e4bd19ece148c7a34bcf851a0ab25e5c72f0b792f260948bc788522f167ee82c69633165c58c4bc3838205d2437c1c310dd2efe0fc82930485182e30586090b6a0da25dec39709ea143a5ddc5af0c112c662ec852516312e7e2128b8b8af60b125b3c5db1e812c6624d8f68951316640948f7294b3175c2d18f38908714ac58c48379cd6170a416c5a71e71208e2ed85d914b11fe62eb85d9151102f607480bc8f6b17a47e947a380ce3e9a051c1a91ba5010602080a28317019c0c547939b2636620d2c1a502a91dce0808f9c84630a0c11843bb87c60eea39dc0690e751d7608990268e4b148c805449989f21262071c0e30e491d6617e82f48d93184c6d646af8c1e3b92344c60f1bed1a161498da88cdf1354155466b82c211342c882f88c83022c0468f3e8c7b100414a80de8c370ff477945c982f204a441c425584aa1ea228ec59b0bb61c021e4c58b05e509563e8852104aa17642cd808f01121c0436c83c884ab166c2f18521011e023412a8537105e17647a3851d1ece402c29e85c91061094e205825284ab09542cd85e30a4221542ec8f47011e023428e8f67201614f442d85c98f9a16d4303425584aa1e9429d87b484ab14840468089040e09542a6c6851be61a242cd82c30aea177a2a5c2b905ad123e016801b042d001e0038001001a3c6221ec52b09650ede0a59074874f03ac155438d81ea02d21b5c2471da10da61fd82950a9d0aae75c861a854b184430442698a4614b42958adc84b714bc51f421984b631ac69342158b5a169c2d58b1e838f14040e342098b72128427541ef94c22b04094894283af27540e3c503141d06861a98351139906160f28287043905f62d18da50bf904d626e9022820f07e46f640bd8342052c715874880c323cc482820711e9011e2a580dd0a99010e3378672807f14c4259402589aa0e9a011c383206601b40118025026a010c0f7803f008e347c2438cf5029a1d82023c38300da00fc1c38d17207e210c62d811d08c2011c67a849502e205342f38f1d0eb9011e1c1803f00da0e1c68b8cb1207e2da4230908f071234843578d0b1086316c06980c7090a40d467f824d03ae0c1c3d1403f80da01ac5f54023a0e200940f7813500860e0c0118387007e011c01c848b0902123c248847300da035c06385f5054a32c46788d1918ae03a40a6819f1d6a0612023c06d1d562d9a01fc389070e1204248806f00da00fc05e80b9008e05340cf8d231a32341c81a8e4d1a01011e0368cf7035633ba01fc389070e00e4240849100da0e0c0378061007e33c46748cf919ee210c33583e918a233ac04480e304f61904365863b0cde18bc03a903519ce0794126882d0246082201fc389070e12041c1806f00da0184074814d007e3aa40238d191a06346c62b83e90cd60dac6848ce504f638e40458e1a808f01b4037806110860f3462f8c5318ba316433583e9011e0e3462a403f829a03a401c8473030a0f0c843402389021244036806b004a07bc09a804307062c9c5ed8bed02fa011c11d8107004600fc5dd410787d201b403580c7002e210c7d8836b17ca0f0c1e98bd906662fa4083816b076e38b40a9403f80da01ac0128b27026a07bc023823b092212045f6817d07d22f6c245847300860e0c01f80e502e2071c5f78215048a0c1c3c98f10842b01ac012806d00de2f7c09a84d307d22c9c0f780d5018e09a45ee8b9f042a2f820e3c06b00da01bc5ef80610cd62f8413d86410c7620b404f8bdd048a09a2023c3830be232c431e4025808e0e0c36480430556052409a8047070610f402182ab02921d6409a8389070e0094023810503de0e0c06a806f00c211cc24784810916172407482191aae0da45c581c68433010c1558149043204d22e4c06f00c234f46978d3f03520fa4217866b212634c2155c025008e010c0f781350b92051c155838300d617343648bc3070a2fda2e4c047026a0e0c2e4843d977e10f22e4c025008e07bc09a806b0b921e042e6877b090210bc6118385185d172602383830b7610ea012c04703de208c1c1804703de04d40218bbd0ee60524012801706c61fe481c85c908751fe6037806b17861fe426986c917e51fe641b81270ff12f0e03586c917fd2efe10c82b0977b010c0a38773808e07bc09a8383004a005c5de85c9209e1dca5dec3830876011a5cfc1e5205d1f8e339821c8e570c8c17046439f2a11f2177c4150477122c3f140ed833603b432140238116022404680d501a601ac01080230e562ef45df82ef04760c1c0b3472b8116023c063806b002e0dac7d883d317e1071607281c48cd7035c06a80c70b9a3bf483c84150a2a0aa4245859f1bb1071e0cd81050e56193c33581c7039605c41888efd18f12e2e239819b01d20354063801710861cac3278dd10cd618d40e381cb1d2a05a418880af055a2e2c1358d4c8e5704f47878d8c86d3066c07481051c7209ec31786330c9638bc395836d06d23cc2023c047008605243b047118c5e38bc111425b82e205ac633413b8df611f2023c1350e22011c1b4877a808f1c440358043173e2fec09a8759033601ac0378c05020a0e0c06a80c700c204ec3268bc51c7e03940768bc3181a210c6108333008e) (ReplayFast.packedGroup 6 0x1404531508d8bb241aa845c5b909d9421e2d385bea10b175c2ec8afa957f0d4c55f5083840e25fa26bc53f09ad41f63828c28886716ac21985fca0f31d5c2ff50778602056417a4abf86a22afa677c4f90a7e33ba77ccef905e540ce8198da08dd7165441644338dd610ca819c72f0e5a1cdc36f86e90df640ca834c5b720d141ce0b08d0ea0e30c040b082f499df14cc2cb86fd0e7e33bc39086f30abe091c28d4cd599aa146a837c4610a7a1832835c59718b53fde76980de8e3f3fdc38f50698572374c2a547078e0e126258ac5411629418e103898ca0bf05440c84ec380b23b0a644c1270c4a37243708c88a0af049c5ea50538dfa414635887f08deb16ac2a086f508ed146e24d851a9fcb150428d4a4d8a4629326c6c5d91b1911ee103847b1fc93f3e07b819697771c0424d8fce8d671acc16244098c1e1a242008bba8807100c204427180e209c2827c427192e404a56ec0f7010928ee51d8adca09b165c6774f0783223c1c0c94bc7824e2f1a825c4c300ba0842820c50b086d40fe28586aea07b18a435a460b88c2182a81cc53d0d1140d614e89bea067383c219902f828e11da52cc59514b1409e2a08eb8a0470a7439150179f82367a7e4c29d1f91402e2318c229fff0d346954ff5a00e130a7a3cf4708a13fb614e855e9fd70d6c2634d1d824e3472378c6f10e3d3f7e27b8f70962b14fc58a498393060a744e14fdd819a11c27e9c5d70bb22c827e1c3f907813e8e0b08fa29f7f0d346f34fb18bb21bf27d3c46108e93e8e15c8f429f3b12842634a6988c21822302c4610c0907160cf81c4947311847ec4a27944e14d42938a3e944f2b3c2948a38943f287c5348a269f3306440ca80f101653e5e2a0855c9f2b007401883609f1f15b46954f738b3e12847c74f199e321a6c16185750ade3ce212dc52304b53dae06280d108293da615f82f29eb7051416a4dfb832e02646fd4f4f893a14fc28d4f4787f211c27a1c30105e93d062818992906f165441b4a698a6a29a279fc2f505ee025415f4f318126025417b42c186020afc019815d05e90afe15f82c100653c3617b82f5012a162c7864dc98b363722681cd031fb13c6639c8f429e2303d420a4f0f851a08f2786c6131bea0bdc77cc2950c0d37c61798df10b253bd619e83c09dcb118c2d585410bf9293e2918a4e8bab14142ea4a3d8a4628f2771c4631c0e41a2769c1d106593b3682885fe9b530ae46d44eb99f32399a5f1c11d17c53ad627884ed07fe3752648c53719213aae2cf8537129d3aa615c8e2d860238b2735c5410a3215ac2ff4c67840e319c7de4e418dfa38e63588318949f14bc5274e2d85ea0bcc0ac815d020e36a2693cd27115938ae2318e129c3709341634d17837a37fa51ec52d0a5e28f2305c60f1a2d0f2617e860b0c260f22526c52f0a5629325f6cbed0ad215d47f64da79cce369c397857920bd13ce27985c29bf306f40ba4df78b36197c3328df30bbe15d41624ded840e260a6f5c2071315374e08382f297db16545f64dcb8b2a3ce22dfc5950b7d2fb667b86250ade2fb2633c56f18cd1ade33186b69b53051416e4da5840e27b26cccdeb1ccd365615c82fa9a330a6468c4d939fea1c2a6c8c20712f1363e2cc86fc9b1b372c8094d71824e1092673c12719cd356634d8d589ac714c41a98d2a9abb0d4c7b54d598ade0b0a6abc1271919355609288b49a9b15fc2c084ea9a8331142178c4a9a7b08b44564d3188c617f263cc41b18f11a5e34b82c69a5f1bec23184749a5716647df4d238b32348c3a04d27820e152a691c6e5206134767ef90309a3306e418c48ab838206ec4554d178b5e181268ac5a30bae33da335c459060219aa5eacbd50bbd28ee2928a3a943f14a42938a1e9a1f0bf46714add95ba14cc2988a3c95bb293429a8adc947714a42938a3a9a1304a46464d0783823a6a646d0111919341614c82729a07162c3ac4d0187de0f0267fc6990d361b942ef8573084d33f62db860897172e2c2134cf78b363ce237cc4630df133ce7b68428894f0ae42534cf188c637fa1e4c3c90c1133be2ec849b0a4a33ae6e584b499d337e47074ce789e61702672c5d70c853366181813699ab1c54383901299a3183c5dd4ccda0f6132a665c5950b361fea660c28d048532f60a88f3e98b714ac62d4cb5805e007c0994cab9956170a204c40901bd32ce2ce86150be932c608e8151032932ae22f872f0e6e1b7c37d8f4e994f176424e85a5210932962db860c993b176c2cd8fc2992f1b943854201840207cc2624c9389f6405a648c3591ff532362e08c8b8e5e1a4c36f8b9e991315ec2124c799fba1092635c0ff0829319e83185c298bf13fc2af4c5d8e62170a62dc4ff106d316639785c298af1bf4312872f1be6325c2de4c55978a1092313c5050c4d314e7b6842698a3148c5ee4c2f8e2630a6390855c984716a48294abb8a862aea57bc54315ed30760948127110513ce279872e9807106c6014c15803e085a608c57f0be9303e15182768c17184c30541378b3a04da604c0d903bd105e20b85c295f314fc57c44d786da135a603c1291c1d300e0948c02980b0d642644c038b4e3d6a5fccf670a821c343a985fe97ef0d7410784c897e7330466585fb19912fc62bc82c497a3175c5e84bed9be60b125f4c5950b3229d25f3c5431f452f962bc82ec97c7)))) (q (q (ReplayFast.packedGroup 6 0xf7a405c4a10a0a1312026c04d0265201e07b81de87ef0fdc1a1838084371b141b8800d801a004c10d47ff8ffe070c0e088768fff231c0de893c8ff70fb423a47f5844e08423f5c5b30ba11f0627f87bd8a561e7e2cb8fbd0ad615a4675479789361c2438690cd09691e262a0832d05323ae23c1cc2f0a311e061e98f768eff185421a85ce8efb37fc2308cd08eef165c5dd43a784f60e9a3b6c5230a5a278a3b4c30105ea161417b8095129e14ec6fa4189835a024c07f8e42830f06240c34623866a012431145a180c63a9a215c3e306720dba158c1a91dcd07b621586b0802f005c3de412d98f23992082c0eb00f1005e08280d3018e1ddc23082b1025a077c21c801719b607b200bc06d00d6008400b85a0825b1ddc23081050c260ac409687c100de01b466d82dd0b0a07b43b487fb0fd6368439787370df6384c3c4830508b21df23b4ccdb03da1da440b8da10e5e1b7c81888068ed3336c0f69045107610b409387b683db1da43c081ed0ed91df62fa85210bb6332c37e4777820a1d843bb81050ef7334421c4777a01e034c063806d00d6008400b81df0b4304cc5f5442d8b4e334a0f6c2b30bb6166c2d38da10e5e1a4c36f8e630eee081420d882d1bce1ca429084b10692125c264877c820b04140f685bb087107b63de87c103da1fec3ff8463056107b642e87c10562118c3eb410581ae034c23887c120b60414036806b1a22321c6c04105a0b6035c06984710f8201c4037806d0efe175c3c185950b463d5c3968da30b42118c30090671b2e356c68f8cdd050e10b45ef8105034e052472c81ed1dd116863c1877f1eae1cbc36f85a320b6035c0698471018e01b403587f510661dec5f5812703b2334c2128169083216823c1c77f20b6035c069847100da01ac3c188470ef62fac06980c720b11e0e3e0806d08c60ac48338d1f19ba05243c0477fa0b61ffc42580d3018e01b4035878317d6077c16f880f10cd0f1e29683c68eaf1d5c7e145fd8b1641c22d0c7971eba202a256c3eb03ca1d12215c69f05d104b606b80d30b6e11c409687c10bfa10ac2dc85bb00e201bc036806b0042005c09984391ab6347c6158d9719ba05245ef877e88571684425883f083640cc3c1412d8b6e04b21e4c3c908950ba615982e8825b1ef4096842b0f82118c2fe87a70b2a16842c38da10e5e1a4c36f879f1036176c1598e630e52081441f8de7105a0d242568521099221623cfc5fd0f82368439786df08c611843d385891eba1e7c8678e0f107d433e094883e825b1e9c3e085fd0b6e04b42318c87101f368439786df206220fa096c5fd0f4e16dc42584610f8216842c485c10e5e1a4c643812d1eba203c7328127106504b63e080d3018e01b40108017025a1e5a5efc4d517bd17f63e085fd0ff61fd415885af08c61ffa2fec5b70bf921763e090cf01ae034c238883b0042005c3c081330872049c66e45fd8f8216cc43390cf01ae034c238883b108e01c403790d11ab6365c2fe87510dbe40c43c045fd8b4217f426a85b910b943462d98438990f1e0c231877a825b04b40ec81bd0246321a867c86708c6211a5ffc149028e2ffa2bec5db056615f2315c62b0b79433628d8205045a09ba865c07100de01b485cc5b92136163c16e509d89d2429a84cc6132171404e056909c8a37149428d4bf78a762fda71fc5252025010607380408ee70e5c3b94cf588b233d271cc539213131ee2eb8c7a9c4f0a2c7134e1b80ca38fa355c19d0d551d1626a8745004918d633b863500ea001410f41f7809e07da128ce1b0bba093c1288e389c371bf431286b11be6386c18c4cf38b3233ca864c2a30542037a863c5210c4904be02d8de5025d3c3619682a31e1943166f290a4a18716d42a48606a18304a473250bf81fe397a84ac4fb212942f61de844aa1770ca47d0c2911f4142e617e832a8d671acc7e150b7838211da571c5230a5a2b8a688ccc7182e05246884ecd84ee09d41508242981f02946074c2786123b32610c091012e0f7a228c093012e11423c9c7931842309c61650b5899613142518360a167163c2c382d889cf139c2c94f1d860a074c78e509b8b7213c284cc4a5041a1312100c201048530260658c08a0c3065c0c98b09821a39ba10ac2151611357e2318e3499db33b45fa90611799353e159904a9a8f265c4c9834d132931ee2ed85d9154531d62f3819698df31bc6af8c7b0496353a637cc6f048e093463a4c6f98de09246a3504b86120ba2795ceff089d33d60af9098847f0a3411f4c9580ba130a0fac58f03ea412a5fdc02d1e552f6e2ca8bda97d72fac6548bd3029632525f5cbfb17d6053467a4bfb828e05245fd42338a2e08ca5f4c59b17d13f0e1848316984f0e146134dcf88b2107c0af8dcf1f8611426e7c459213611341e0815f1b9d42c60ad844ca15f16e48558592934f269c4c84077807201da856c1170b2542ae15d90aa9d47015c7514ca78b2a329a855c2bd006542a601187b2a14f0a5c1154b678b362d9a034c14d1815001e0348006a14b016c09950a38b66427a850c45d1965269e73189a6821f043c08885928df3049c37c509f857a0b5a84ec45f1e29426e22c844a901f203c231880a97cf0c245f35099883e113284bc309131d425629685bea1270b847ad4b098b4a2c22848c2910c0d369e1038da6a11f08b41d9851e94c7) (q (ReplayFast.packedGroup 6 0x2eec61d8c37187a09b4123897680f7193432a867b0d8e01ec0f181f103f230dc61d8231048a091c7d58c3c80f708ac84e84cd09be311462683e907120dca03acc35188206c462581ad186601d40288c4f1c620fb4145865321b20cbc0758e2680eb30d462081ad186607ec0fc8c3b05f60b9444440079772052c03a8c4f000e042203acbb902963ee403a803b00f630da03ac14b01d20664249807500123892249c3a500c6066407490d71c65014606c822b09be313484e8c45099a06640648c4900a22ee41c4849318960fa47f88c31085e37441b94493836e06c461880071869014662681e100a2013c7ce8df5112d04260848c4c874b31241d28e9318690e960a58c31187e41e406d8f3f092631340a58c31187e17348108c4501d206640318c41051606cc619808b1ca2393c3a5843b07060e948198370a0430e6c21d474b899a13543a58c449d273a4c249cc3f0926312279fcfb91891124e7dc8f3f1872124c7fb4fb987d60f9c6228c471f230e546e34f3f89a20a240cc8f3f186206bc61a80e91aaa0e0c1c4838b188a0de46214f3f851206640a58c35035a06c46198c4b1882022c11186710cee03ac7468e279c4e30f2249c14b186a30fc2498c4886e710bc1b9449389263a4e62680db01921ab61d48ea48927032406c8559092630f2084c0db01b2137c2a7407b800e31345dc80e901b207c48108fb3188a133426f8c4f07d62ff47c88c42800f04246278bb901d206640038c3700763a4c03a8c330c5e06d43258c4b1e7e10bc6228c4909d20e547cf40078212313c5dc80e918823ee46228389000e01ec625862f036a192c3a48c32821343445dc80e9021230cc0da8c41189603a40cc8e47065e389a187c0e906261ab41874fb981b213a47d9400781d2066406480d9071210bc1f4800704fa0a0c61e8c3b04b20aa2084d0d71772042462283eb21b1042608490d7177243641f38c470686066406d8bb91f72310c1c78dd4a1b3042404581991c6d435e1458c40a1ab1d9462090d384fa0a2c61e8c4f02020fd47584ec581fa3b12868c5591879433e4198c48a0bb0e0c1c5837b0676310a007c1a700ca002c7288e550cea003c10f400b8012002c82e50ad822a42b2866cc4707ee311285fc395189137463618dd1027d42ee2408c48a1630b8c84cc16902cd3ace04682831ca10a0613d8281187a3acc61d5089987e41e61668c389cf30d0473c507180de2cec74a8075186e00d40f8803d00660d04621506d9fee30fa833c75d1865416e1d680849ce339c482cc321187d40ce1998c429fef0b346184ff1859a30fa7decdc718893e8604690889f3706746204f778ab2313241fc3cd107d355626880011aa9388e0d581a31896112461940018002002c71143fd80e21d94791854907f9395e6e38c4687fb06c41fe848708e105be0b78ff0921b27d418489ac914b03a472b48a192622362436c86d11422454093890c9143048c0928a2090db2294436812911413dae22c90b09ed341b46094f3f829604fa1ffc3ff213a13a401883808f7f02343df4f2788722e52782c05d06c90f5602b859f067a0f526aac2890c7d30762ce82e116a925464438891025221aa495cfbb1f6e09d21b7c59d05c22cb2008c01106dd21f643e8951024e24aa498cc1d1aaa24c24e1cf051207240c0e181bd11f1240e4e181bb12053c1644a888b038221aa77ac48101fe0c740d881de9b2326446c889c49ddb03e40424e8180b63a02774c38f09853b9e2ec86ea90c7175c2ec88629027176c2ec88129d730274094817a9d4f04a46e4421983761d04331817482db08640b64e1b82462fb26d9c461201d1efe1418e1a8f7714ec6d9458b8b16163c27547ab8a5e3e6a359c2b30d651d9604980951b2a1ebc3d587650f7e41143dd4e438a6e3dac1ac8c209beb30dc2578c429be302540498d949bdb02540498da49b4f025404982ff05ed369617e82f69b2f14dc2614cdd860e33726c6c2ff1b1a08e47b44d8d8066059479f40b184ea03cc05842f185e2164a6adc5d90a46372a15bc30920f23f0a08fc2b7023e0b12131c59f04c5317e2958c5e9a4b3ac42764d1f80ba3bb41b14a039bda280a131c2630425342e2bc82c29a0725fc2cf8da499d7167c2ce851499bb43247fb4c678a66319a1eac3d506c9336e1ed8f28999714946c6492f92aa049c4974c9f8b720b72176c2b3045e0bb2643d00f18c21b22634c1b1035a340a204c40919a21a2417e861318d131e617884471be131a685d909898c714e426240f781ee0762630c4011f41135e27e84d6856b0ad4162468d862609f43464c2f83e23c9a5efc5a30a66369a49fc0551edd05be5ef816f127d30ae29b84ca981b025414a90be97bf05c449f474789a60a1c3a3466f87d619ba5ddc3211d7928d6023854f080218223a9c295048518b62ec85230ea61c3428c8e6b0ace18b23a9c7530e0215942ff49e387e20dfa4b1c4ff1b190206775801f010105b66248c9f02da32a249fcc6902d6318a0b7c16f1a49231e4638a0f09f2285249eca0f1bd6268a463c4ff09f6282a43bcc0d0296342a433c305032521761c7837890b30ce41f18370909714bc2958a34908f032406d8410907f0fbc77a483b811a022c630483381f63c12416c04f042e084440dc5390985205e4b1887d038624fa407c0fb075a1054025840d07de) (ReplayFast.packedGroup 6 0x30cc08a808f044711246234115818630e40128c3100ca0afc728867504460454627422382aa311415f84d50445030e0058c4b01860a4c61d8297189e023415f828f187a01ec0128c3100ca31040d386490da608d608d8c3302aa311422483bb188d030e0058c4b0146046c619802518620afc0818021004e001c79183f3186a037c0cd80fb1772052c2248c47011e38da051c021004e001c0708ebe8017002c61c802d018601ec61e828f0146133411540c3988205546228103004a30c4158864f001630e40d4842f00ca0afc72a8eb318760a4c145400b850a30f40aa8c45046a313c26a80c3004a30c40d4842f057e040c051800b1ca9030e0aa8c45004a30c4081828d1876030c1584235850a30f40128c3103520554622842f057e040c14882351caa0a2e08d8c33005a02341458c3a86371354006428580f6009461881a902aa3114217811b18660afc016800d09aa313c142808d18760a54145c16504850a160128c31057e06a40aa8e9d18890036362800d06e9028e0aa8c45004a30c40818021004e001c07080df07e60fbc62580a3188d046e0a88025057a107c08d415587e2055210ec2851899001603c8005043906fe000867082ab00bc85f8dd48187194431c4067800e1cca012c067004a313c14b8c390186045614a8e1d1875030e0338025189e044c6198c41052a30ec17280c302060554339402580ce045461e828d051e30ec61c81bf0ce60094266863884db0c847298c48804b06fc3398067022a30f41478c39051a30ec0f5826d004a3112136c06701ba00bc1c041bf822630cc0338115187a31041468c3b05ca030c08181558cb2055208ac1152111054e31f85a10516133401e8c4d0726310a08ac02f022a0fac622826d1eed045603d801b022a2ee42ac8dbf1899045606181131866022c15f806701ba00bc08a8c4509aa19c208ac3811baa13341c1863e8187044c61981a31881019e62080670cb6044c6198115005a06fc0d1810305ca0552033c11502a6044c61981a301160afc7f88c3900ce08d406183e10cee00b42a784cd074908d60108027000e038472f4153822630cc0d1811502060084013802d000e313c11a80e101be0fc41f983ef188a312c62385fb02a61b441dd81bf861e30ea0a9c3f3189602ec32d86ef02a611940b48473037e375c61a4235989e08d40898c3301160afc0d18ff11872019c18d86471c4200bc1db84d509a231141368c4c876f3fc461c8115022600b41d2c30f0c7230ea18dc3eb07ce433211ac4cd189e044c61981a31fe230e408a82bf005a0c3c61d81eb05ca0c6c11a8517188e3e840178021004e001c1f083eb078231142018eea8637040c33f865b02a90c3e121902904790afe15f90d7189d0afe13c802d057e090c61d828318810afe013827900420c3c017801b005a2cec15f831b04560e6e27184e6863709e4016811906350d0e814810705f50c6e8168d94861f008461c82818512313c00383f505010bbe0d58c40850b0e6c624426d872e3baa12cc5f7186a066c0628c3d000e052c62090d3061d000e0a5819b0206000c7c990991cb508ce62081a71862068c8334231800e05120fdc28d03f501d62668074843739c461a41e38522397a0e5c2850465066614782ad05520c0c49585390a1e0b7c61f41358522153a03ac4d51f7630e2028ce210c71004e1f480131889001e03a80071881004e1f683e5189e04d46234007802631340038c390332036c06480d9050e014461881b3036e06bc6198c4b186a022c074821b03c630f411882590cce072a12cc0071872019c0cc8fa90d96311c1f683e9189e31141cb8135868604d2118c3111df9078e10d8051186206bc61a80e9002631340cc80db01920c4c0f181cb839611cc20a8221875231220f1c21b00a230c40d78c3501d206cc619808b036e312c0038c39050e019c0cc86670cda1b2c31a83e9099a078c622421b80a230c40d78c3501d206cc619808b036e312c0038c39050e004c626806703322ce459e8b3b074a31246278c3f0b9a408462283e90d961a2c10d8c3d1da214bc7eb421b8752211c06d80c9082a036418d8ef70a7608ea028c013189a036c06480511892052c1d4813f9d4a30d2028c00718720a1c0cc80db0192036459d821b1cf6014409f8c33186a06d407487271896393461e842f187e30dc781831b18923114132839505dd086e3298e21000e30e40cc80d920ea061470e80eb186e30ec61e81fb84b23c0a009c007187209b40fd80e9186a06bc61881b1189631040098c4501b6032474b8c488027134c1c4842f0e8e004c11041fb84da001c61c819903f63114269838904360a1c62041fb800e30e413681990462311c04790bf03f60e946278c41050e19c42668f9e83f708c462381fb189609b406d8c49076e3a447798c42876f023c0038c390c661e8c620428b85123552136c0bb03f6312c1f48c4507ca311c118cf91189107ee0038c39033206dc0d88c3118820edc61a41e387ca0fdc6234109872a278a03dc0eb00eb433c5dc4051835e06b46188e311865001e7f890cf00a2313c6188bb9074a001c03a4051986203640848051213a31148678bb9029630d461f81ad036230cc7c98c4b188201ec1584109819200740f081091862001e0038c48821307c40fc8c3b03f6032461a81ad18660bec6208c3f05ca))) (q (ReplayFast.packedGroup 6 0x19e14784e12039010e0288c4d004e0fc41cb800d189e001c03886c1187602e43b983c30056019c1e883d9188e310c1f38517066a0ee402186ce804f00ac0288c4d16763114013800d189e01d411084110172028c05d83c307d6433c5dc828d1876019c1e883d9188e310c28b8387077238ec1b840a386720ccc6238141188501d603a8051189a009c62290cf1772028c623814118860e1c6228051189a009c0518c470282310c199800d02aa313a0a0c3a10cf1028e6228051001a313c1f580270056433c5dc8339014603a461a814106e21afc33d82ad054e0a341228c3b03d6072a0aac3eb0e8a12b40f58c3703f630ea0a0c383082a124462440a3811e01440068c4f051231141f590cf1772018c15682a7051a09141198c3b0c8e145c0f58e9e80eb29cc61c40438cea18e2013cc4501ba010c156802b00ea30e48678bb920b230d407483e101ba035c0688063000a001c76083ef0502312c623819f011e3944727873b004d01d6028802b07c20374626821b219e2ee4074801317fa310c1d083d708aa1032033cb3b00cd010e0218c4480cf0c8c61f404380a200ac1f080dd01ae034462690cf1772001c0068efd1d820fbc62782a91896311c1818043007a00ec6218c370742130413281370a29010e1228efd00ea30e40218c3703f630ec28b871c80874094021806680eb0ce403a83750d863a3417790d70145019e19c8245204a0794256867304160e0c33d84ab0a2a072c66c825d187500ae0338c39099a0144626802b1d7a313c26a8c4502823dd43b983a307e20a9c05c8f148057019c61c84cd00a231340158ef70552313c06e84d5188a0e4c0a085111eea1dcc05c853707bd0506028821c80570a840288067005630e208ac53f143500ae2668c4d000e003462784d5188a0fc4399839700560dea033c4cd00a206646264051a19e2ee43b28051099a019c61c81151f6e055461b803b07e231142678389189e01e41fd84010c5e311c62586bd085601d661f842f1fed019e0288765000e13442698c4f188a0a44138405180a21f2c02884f7219501460a08c4f09ee433c5dc8007030a014461c84ef0512066c3608c3b00ea023431c8c410cea019c0328c311892069c7dc81be80cf433c5dc838b1886312430d8fb90f46312a028c765000e3ac41f08067188a0fbc1f990d5188e312c8678bb9011e0e2417780510c41019e147876500cd06163b2800703c630e408a828f1f6e30dc0aa821f030907f60fe822a843f433c5dc838900760f847928079188e18bc1fc86bd18960dcc83641e38282313c8678bb9000e0a240cd86c1187601d431c8e2f0c5e078c62283eb02cd078e8678bb920ba433c5dc8079007a310c624833b07220dea0cdc2890eca433c5dc800701ba0f840aa8167030b1ccc622416787120aaa0aad0cf00e905063b2800700410306060816682370e742708f8d06fd045600380ed82023ac2061cc3f018630f41478283011a004c7cd80e900de001c1668c3101da2f843df8f9301263b243998d4081db040400383e10eca3ac2061c22d0532000a060c2e30619000e0098f9b187a01ec002800718820c4c06180c1187e0b3416782c9186241c40018e248187310461d80931866365417287ae8183004c7cd807b000a0b8c15c830d0d520cbc3198e4720e20b4c6184013829641b2006c00d01f62ee40608c3d189a0fd461f80c301da30e413d8c3500f600140038115099a13746228c490752173428a801305560e1c62184c1186e079410f8e2f0c5e3a540a58026802700140098c4b00163a246184115989a30fc16d8c4881db032c26f8553059a0964618400d87ea313400380ed018230f413d8c4d187e030c61a807b07ea00140038c490752173420a85130902133426e8c4b188a004c0cf800d085e009a076cc39052e137c80e40c3989203fc1fa86ac818331341fa8b3b02020a441108411017202ee61f81011dfa0c8c29d82a88173104422d841481473bf462083111d1d01d60288bb880cb0014118405181d230d403d8c3d000e09b461f40258d7600941dd8c3a804f0514618402586720f9c35e807506e1004e1f48c45072e004a010c10103c5002e61a8bb9029600840058c3d00e231141f18c47017603040378c39187e035406383e11676393461b82a904c20994641847f079e104a010c765000e00841488ec0801701bc0054021986a2ee461e800f07c2001c06f87271872096485d83e1000e11c2007c29700171c9c61c400582aa311408d8c33000a0fa41f182231895001608d8c33004a30c415f81030042009c003800b189600140078051189e0a2c20080df01fe3b2407d8c35187a2ee40a580ec80a3055462280c3187213540058c4b001e028c002802518620afc0108027001a066c7918c34801f00140618c3902aa31140128c31057e0144032800f189d014600280c31872055462280251862040c05c807b187a0a441468141189e30ec32984d500a10196002802518620afc0818295188230ec0d38eba801f13540078c40800b030c61c800b18960554622800500f6028c61e8291051a313c61d84d50c721b3411a4005804a30c400281a7188100166208155188a00946188c49018630e403282bf022a0a2c72886330cea0ac4269836d189a06140028285186d0ac615f80c30ce230e2142cddd177104560058c4b0236) (q (ReplayFast.packedGroup 6 0x4940918a748967235c4408129116512b62ed88368933344c67d84af1a19124e27f8a6288ff048c05d857b1b9111ee6568bff19f111c62cc859b132d11960dd86b28883148c56742bd8b1e0af47fa442b950224a40e08a5a882f019c4834411882224d40938870882304a409188b8881f39a44d043fd8a56148c47543fb840a1c5a0b5c16b1f850fe62978fec87ef14c46ae40e1857a03821b9c3e906e50fbe2d58d3087cf0c1476943e58a463f921f0c1b11df50dee016837a87b30c1460743d387c641920b3c58102cd0f460d78e52879f0fbc3c042158b7608521ddc08910750ee607a8cda876f2ef428a41f780d607da1d3c3031d990e962cd8f188727148c73543818a5e3f221bfc59919fd0dee00d8dce86eb14a423d43478bb233ba19cc0eb1e4908562d18214865f149466a41678b0e163c0b34329882e384a18dc5a521290a6e14d85450abd0c362318dfc85df14ec4a742e58b2216247ec84470eb10b8e30982fd1e190b6e2a18fd685a707cc3a942cf8a12400215fc52d0ab90ac625090371d5a13aa155c2270405028e16f80a28517047482f40bb8b3202ea142c1250c550a0e29d8f4c8503167c6a142798a0a3c6a138c523204d09b6094842884cb04a40ba42618a82150c58e425d963e14fc590425988ae14dc1df835707bd09261fa8414848f165c2cc8ac0846b14ac2a0907d1c7d08ce38f855c84631a5c24c42238b323d620f1c1e31fb108862cd87010bbe1c2434d8d0b0969087e2cd9056843b166c644421b8a82387a105c3090c0107ee20d85a70c5507ae1ac8c2a83c7184c195832918c2181a0d0c1a103c6278202dc05b196a0d8a0f1cfb503420d344ea41a183423ed20e5c87d0396049409488ae8397234c0918a7081e303c405a41bf8c32406a0d3c5410a35068e2da860880b3036c7d740538326014c0c8405580b201540ca419b845e01920ccc6250ae212ca0c2c353209d059e1a3837c82ab013c04141539ea2131a0a0c5250eed04fe2cd8db681c3343c45681131f760b7201fc353007d030e25085071fd503062968ffe817f15a441b40bb824a3d62003c00718fa31c41238c76817316242c882d8814718641828f6480f716cc03ac75d05b10036037800c80cf04a4821842880cb148c7a740518a721322021c3490766404a013c53d2009009620d83530845004e2c7858705ad003e0988cec801705c43464009860a0cb2003c0071ac2092c6a84007849a09246a440058bca31d2001c3d31ede007c6804001800604040004003987a000c13e8c40800700140018c3900ca30c400090cf177203fc0808c350e4e30f2001c007188a00048678bb901fe040461a800303f23adc6268009213a313a004c00102024342003c0651862000486783eb07d203fc627800b189500166208001000a040461e4005801e022c619800900ca30c40d38001219e2ee4002800701fe30d40a583131cb239d43298169065e0302007c0651862069c00080e1219e2ee403186cb1ca2199c32780651862069c00080e1219e2ee40318005000e03fc0808c35187a1d2418986ab186642c4452400d83e239e2000c00f004a31140388027002630e413d90cf177201ec031800707e20004006876501be0a5461d808d046639447d08633099a3c7c1d18c428003010c0338001188e023c0288025188a010c26689e280a3003c0138013187209ec03d86708087313c0128c45004e0e5c7bb4001804a31141fb8013004a31140138c4f18820fc40078c3904f6433c5dc807b099a010c1c180011c46054a021c0251f79003e624806518620f840128c4500e2009c8678bb9000e3ee4627804318960f9462383951c8a003c09f40439f72313c0328c31004a3114867839500160ff47cf4025800a001c02180bf0049010e0098c390086433c5dc802704f6014403d82ab0706019e00280071f3630d40a28c31035236ec6254051800a001c012c1450049010e26a84d3001a313a012c027002630e413d90cf177201ec6188c3f004a13340218c4f001a059c3a183e9188e312c00584491892110477a81951d9d010e8678bb9004e004c61c8c3104f601ec33783eb06360e0c2178c49189612046dc4025804e004c61c827b00f6009462784d507d61f3433840259862009c0098c3904f6433c5dc800d07ea134c1c487cd074e1d0c39e8c471896002c2438369187618e4717862f1e3e3124621839f079a103a009c013004e010c1c18293187602346208297189e09e403d90cf1772156462683970742311462183eb007a01e42d0862f0356068c0128c4b044630ca021c013052e313c0138f77219e2ee40098293187631040618c35187e3714624402b892210fa009c06f000e3914623802b00263112015c06f000e0fc4015401380de001c0098c4b07e600ae3b280de8027009c8678bb900560e0c1c4800d1892313c177827f06720f8c047807b219e2ee40318e511c9e004c39d906c802709fc03d808f219e2ee403186490da63cbc31784cd1f6630dc74a8043002630d2021c4910a7e10341e183b880570f8c047806f004e01ec8678bb900560034627827f05de18842d084cd00763ecc61b402b804e433c5dc80070eca037c1fa8c4f099e09fc1778742804f30f40038051189a009c1f880671872010c03886c1187607ac1cb800d189e00ac15382450c7219cc33d81cb1cad) (ReplayFast.packedGroup 6 0x13462dc8645065e327a1a1c2050a420e9452c855480cf29640334209808a128427b882d068614e42768c9109a2104c789820889db13dc2508c63041e14e42618e390b72167c3b2840d06ae1d0c272434389ee011441684a10b72167c3fc8c91101e14842f785f10826032c0648f1301fe03ec07a84ed04120e541c784c7065e39740cb8beb068520ee20980ff1f5a0cb2416c3f107ea0822407c7f9094216e427b907f098613441ad87f5206d1fe627b840d0a6e41fc2508d9700ba084424287f19e260922033c9a513ea242c03389b88f9f07c475a416d8eba05b22aac7f90aa91f2e40b81bb0382238a3e4c8fb1a12273a0eec0cd01b607723e2c12904451d8622a85f483fb176c3e740b3817207f2029c1cd060a11640ad80530166219a394c0c91fb9080e2548227090a36ac101434394b2237c46c88b51806220a03ac2b90a9601d41a145558dd629fa022c4ff0089100680784010d91152606a90731361127e7d189b0885b338c3ae82dc866f10043b041e98a92151c06f412188c616542aa40458f9616ec7c389f913620acc2ed87c90f8a13ec6d0842d0e5e1a4c73189ed008a368439786df0b4e165420d81211bce356c394833703d2127a3e5cfa30f951f5e5cb8cf68aab3d7c2aa86fc8e9b175c3a647d38bae176458d47cf8bb22a7a0b6c10b02d913b62dc84ed21360ddc2a845558aaa3b8a3e5c9ed0b763e1c68489048313117c0c447978a4a1e5a3e3c3070f7f02b422f81928f6f18640e980088f6707fc12047b1857206dc0da834305b91ebe2cb8fd08f4f0bf42db900f0d9231e44564703946a181a28dc7030de6146a3d1c0cb1e111e060e881cd002e05846d2437585660dd231cc6130c711b1e7c48d190d151b1618386c488133b2c13741ef892607bc3638ded05be1022249c493139d18f6295847e88d7106c05d43c988d60f2205ac0f30169005e00b863c89cb005c2724677802e19da31cc0170c710af600b82bc8813005c20441e3802e078a0a9c01702a51dde00b8e448ee7005c73c4021802e00823b0c01719b91d6600b8d8c8e97005c8574749802e321a3a3c01718191d1600b90c88e87005c8554403802e100a39dc017200d1c5e00b8f2c8ddf005c7914405802e3b2206fc01701bd099600b84048067005c019424782a218ca0f7c9cf13761c5c37784930c1e091c0f7852b11f6274c0e086971bfe118467e41ef8e2e1bbc36382470d2e2b244a18a6103de070439d865f0c4a0994425873d82a240aa39dc6e11c1e2b12399cbc520611c760dd83188e2f3e8c36346ef892611ac66846d38382190e29686428927091c36986ef0a5627642d3869719ee124c2df46ef8d2e316c56346d3959629846ab88cc825b04a409645358a6a1baa363c9cf0d8e26a2368c52d1c691b3e29d8dda8313005c0568f89202606240ca4315862a08b414c90088adb34ac2b68dca8d9b14ec66c46cb8ea6181a363c99313a2411444646c58a7602b413a43f787ee3162361c5a50b7d1b062958b668d7f2b0c55f8aca8d5b156418a46ab807e325c01246a98fe240f41fc46978bb2275a1e4cfd90b1211541e4466b9c1211f2160c0170581046e00b866b1eba08e408d44d781fa2f3a242c22721150cbe8568144802f0cbc00b82df20a90cc624e84d6865f1f4c3d387611aae1eda119c619060a0cc206bc523106d03560938cd281a7052c0a38b2480e316946ad406f886a382a036c22f065d01ae29f83f88047106c213401780461ecc00b869700d610d43e9406b80da008c03587cb0d2e1f4c28487b280db01c4036806f217201ac3e540c78b3e14e4242406b8d521f1c35586ad0d5e01ac06a84cd01ae154c06980c70b6642a43eb877f0a8613e40ef8d4480d7035406382ad0d561ab435787b100da01ac3b087d710ee16a42a184f90a560c4c11946ad8d2e1f4a355c6a90f8e13dc3e7852b0b2e14fc7d88c288d531a5c01186a90f66142c3e946a98d2e1f4c854807100d60ec41ac80c701ae104c2d9877e8d2f41542dd82e08d1b14b41d2468b860e02b429d82768cff0c1c29c90a08cf710ec68846798a4614fc2ae41139e2e044c0d98da88cef0bf479881e28ceb3eec2a5467386da366a338c3591b2d0dfe1bf82c50aea15ec629466d82323e620f8c4a503e213121b9ca031335075e2f38190838f071c27f81d6838f071c4ec436386c60d8429b907e80ff01fc0aa41a9835210bc6e883728c5b1504316466785fe0bca08ac543022919362918bda89cb164c08dc41f083a00ca03fc04f03c2032c7d9807f03e2046c26f84e31059046e326811b09c9193602781e101963ecc0f8864d042d139602781e101963ecc03f81f109ca20b232cc94b0dd6251232ac98b053a272a329cefd01ba0982328c5d70bb62a92327c59b02522f52326c507041118f604a863c8c93032406d841480cb324c79d80648c8f3a2416e463fa0c6269231cc60718c21822130c10108290976130825c8c6b184c00446339ec62f0a315c52d0e7d18862db82a588d60a920f6c15103d9186e2cb8cca8c03165462b45b580fe203a2a2c50720fd139e18484e6862f1bdc0e183168a2f1284028431794d211da0f6c1ed062d13be11482dc89cf0c5c4968e6689bb148c4d044d5926222844ab812314ed134e7f786b089a30e5c77444119d0e104445444b581f6416a259c4b3125e))))) (q (q (q (ReplayFast.packedGroup 6 0x15541214aaf955e367c52142f39f760bca568ca3d1591066e44d88851132066c44444c78a26131a3b0c6190ec1229e29188a687830cbc3ae8e8901b60f0422748e38a46238a565c5b701b21c0a564c04510ed244e03e8e9904e5244648989171f7e24424bec2bf12f9146e28d908094c70d5c47549ab935a26c453189aa958f14b456c41ff83fe1b2a562c61321852b0e2ca8722845f08bc0a048738ebe09fc4394ac1948e027456b4abf91e6367c47c48e58a56239252dc52f2045210e29188428e0f1c1c31246bf94b61afa55ac5b705b23a243044a499b56181a51bc46f1ed51e4e1d8879303dd25c6022883691cb14bc5244175837605d2335c1c30cd5232e51b88cb0386259a465c8cb146e2502129c09d04a52206472888088f711ec4b88bd694e7307c69d814d199d07760ee8c6a93c32fd44f08d3294d329a42a08af688431c046798d2b0e121082534caf915f529862eb8e48816302c41374a5b94b6298457a4a6389fe0fda530c34d06a22b7a52dc34f06a22b4251bc1bd03762ad2517c52d0a562b7a472c8e50382232a501c6150ba5140e281883693c30e1c69a48c98f9623224eacf4708990986757826090cf337c4338c2c88f711ec0a6814b193126e669f8c250296346a4b8cbff17dd0196117806492c735a46b38387181511162228592914f14bc45341d9819603640ec495797b627d201bc039006e00024a7c1011e15250e07d8084926324c46ba493f8a0a4002498cc17070e35ea497cdd718d50a0622c8280925b057c019416b9a9e05ac73241998b7a1cbc398870503311fee2958b0e8ac70d3434b427f8a5a0afc23e84750ac61fec13f819f1c51249e2dd851291e3148c37e48eb8a6e41ec61548e38a56283246fc523115d135e34584d70d8923661d4851491a70dec0b08f06919b09d46608276916b021402590151f9d22ce2948836915f176441b48ab8836329a437c8ab10dd1e0e2cb87828afb166c2be411b9ff2046a454c5d913410f8607f83e086f700bc1bd41178946045a128c59b04a122962ec8fca80f70b7c03d41998b2e0662031c0631c65061629881848f0714944b1466f8a461e0a0a0c5d902810a26144866e8c47023c31148a18bb63f9a3accda70eb10cc62d6833091071b14847901290df21bc493487d9bce28ba43bc80f106d219e0a48d20850b15cc2ec908512e20a14478484b98f620da41dc29d1ced20b621c8d82901f01142ed85690ae6176449c8a97050a22fa101c5db0bb2080c5a28939013a2a4a3fcc1d308ba3c7408688668cdb17bc2c9810f0cd9014e06480528f9f40d44bf47738bae1fe233dc5db0bb226d22b6caf31a1225aa276c8fd0a4e241a108c0cb03b107c60f8821088830f5c2b643ff8a4614bc51b43d78ae6108a15ec22f1a5615dc7e542a58f5625d2101c5db0bb228c20fac3070501073e2d385a514f5045e1ab8d9681733eec2764045808a073a033c5b70c8e403a022c0670b6e0a9402284a10406019c2db859f0b761d9427b843907fe02e41eb84c3022e0b840fa8e39057a3dcc1048772857b01143b284f7057a10320fac21103ea21f208bc4f70eca0f5c2db86130802403c08b83031075045e5fd821103ea045a1ebc5b70bc614e43048bfb1c2e08443a18117844e191a05cc4a10b6e167c3b284f71922365c27d8357044e1d2c1088033022e02e417083d70d9d0ffe02284a100ce16dc2dd876509ee006c02e804f0986365c2f185f10c12181c8618547081a0ec47d684130dde0cb41ff80c921250d0629684408407073c022859f09421d941a080c300ce13dc7ce83550e961d0c83f85f10bc6318c2db86090b6e1d9427b84e5088e338c10144fb894240dc19d8eb48683011427b907f0a6e3e747ca8f410bc612846318067218608f427b80450942318c83f85f11f160d0429b8f9d0b7610ec8628cb91142049c28189ce89a316dc3818607052e0b72242c45d0c3237ba1a1c5230a5a2b821a0c50312f6275c11789a880cf019c0e7c80f0bb2148c27d86eb13f5019e0e7834300cd073e2dc8067008a073c7fd805d0b3e1d941aa8743094213dc1a08e3909c90d067fd805d0942167c10881f109a21212104c11705b1073e0338045041216ec7a088a1039e0b841a085210bde17c429b8539114a074c49f9060868308242dd81cf05c218640338045094213dc261805d06823e54108830308aa0a021a0c067008a13dc25084c300ba16e42cf876505a30d5c3a1867b09c9073e7a08045094213dc0e7882d0985073e450806702aa011425085b90412167c2dd84f7039e0cfc19e833b196a0d0481b82d119da344422a8483089519ee25085b90f9d073e3b2805d0e8616e427b874b1152073c00681170cf5073e2dc8eb480cf011425085b90412167c2dd876509ee41fc7ce8c630a420d2442582e110ee030c1aa874b0e8622a444182b1039e0cbc64f8107115a019a158cf9d073e0ac2454c1112149220e2508c631f3a3a8c78e484b808a13dc7ce907f094216e42cf87651096030c1aa874311061392416c521105922962818e1b11f52286281888c856341fc2f785e31f3a12541c782b0910716e443ec22705ad21de02284f720fe212e2908f41105b140c68a89da8413082427d8a17140a27ec2eb8120901f13ec50947f98bb2286a2aac0cb1e5113b6115828f04dd037606580dd0825) (q (ReplayFast.packedGroup 6 0x28ec4d8813b8bb63f5a078d00f0d9216dc2dd82fd115a343c63c813110f610e45ad40c38c4202a602280c30152279c4fa8a1b06a61e0a061c0a9000e284205cc45911a502a600380a8816b355c57940b19a122b32054c5a30bae09a42df40a58b8604ec39b40578c523e5a028c305208d001e05a84a1015201441a480070a721514022859f0172015c18382010682030a02bcf950b72233402b823d06c202c4137833b014a0ab475e822909e903861838280817302d425080a900a214e42a285b9000e167c15c82ff064a015c13a8277046e3bf2054c5bb000e0b8402280b501c2151405485f120d22b841a480b881c301142dd800705c228f421d8b97106d02a605a80a915c201141a485c30e5e1b7c4ab40a9808a001c05440b9947a030a054ca3d015202e2061c0c3049502e62e1872f0e6a1b7c3148af70aa902d605a80f1060e14e400385bb01c216dc11280510172163c17082d6844b16ec0038225008a08fc1d082408497054c41b424185c220b2078c0f10169089631080e0842b0ae421640e1816a001c2dd82150a720c1c070805101720b8400940b9844a02e2070c241069231ec02285c30e5e1b7c0708836842b01141208c7b042909067d180b4847f001c0eac0450b7610ec0ea4215947a20da0eac51305c2360a0c3c5b705fe19d47c540c38b2a02fc39785bd0ad23e3a05fc6df07ad02d60038045017e030c1a080b50ad217642de8953155a188439b8aed0df6063a0a9c5db0bb22a5a061c0bf018601140ea8153030e169c58f883715f6176c2ec893883ab16dc17f8f8b046e1c0c308815303aa3b9c2e187370df61cd431489a115f625944a48475057e118429e8ca483ab22bc0ea4187895a061a100c5c30e5e1b7c6f384410a5a0802101c5230a5a2b5205fc04502a602fa100ca651a1225120eac9a115f625720dfc41b0af9061e49b8afb14a9054e1a084dd06862bec2d2852d1ab62522089c1310bb222c45ae40c3800e011451e80b50ad217642de89a10e6a18a44fe8abf180627c205ac5bf0b4e169453d895b15ca2ba2054c8370ad216f439785bf155e158c8424007800e02d405484a115c2141c061854518c617bc1aa85b909420c142cf8ff30e8619b439d83c1044e0b72054c11301520a840a9815d8c2607520a9c1bf022602d418280071e6222b4687815904723eec0ae835b00a2161c6d440a9822614e405a83050b3e09dc0548613030e0cb2054c007016a044c29c830504de3fa413b80a902a606fe0228c7b0eda20da0a9c23905820d6c2518050822702d4078c0451f46170c3978a3d0b2a2f6458e40e186820d0c6f3831b0a462b5205ac007016a1284283854518c614840788ac8816b02d407086130d92100409a854f03b20a5419688ad06062b42070c0b5062201142e187350e6e18a437d80bf068213740708d091aae21e43ad8872817f02fc08940b5816a02de18185390b3e1d8205ac621000e02d405b8045037e2b8428385b907220ac47639036816b02dc05a8007008a28f40a9823f0406141c75781350d92212a0a9c2fd1e6222b41468ea104c902de2cf80b70a72054a05bc0b70c3228f4100900f09060cb417e8ac8840328f402281bf01e2212a0dfc215147a044a05bc621008a02dc56c8c7b106e0d0426e84ed0252038205bc007008a04c40df8ae10a0e02dc6b98d5319be3214126886c837f085451e8045022720dc5ed828481c30d0457c84dc800f0384003840d0a72167c2424007929e001a070c1130a720c0c07084a100a2001c1518f2904ea0a842dc859f1f2a090c222832300e9054e18187608227001c0708113147a1b2429e80f1053201144078ac2822706fc070c0070b76054c29c83030542038428982751256318c100858f0b0e343c08982dc840704c46b28d53190a337c125886c83ab16dc3814153947a001c0a980b5008a16ec2898203106d054e00385bb115a3c3c7ca84a5098d001e2cf80070942054c18281d50a7209bc13b8051015208f62dc8f9506c20cfc19d84a7177e1d4c27a41d5800e28f40a985bb0b2a075430986c9201e100456287b700120f9c230843f1f4606e40e680170e2e037c63788131bfe1f920eaca3d02a601147d1884a82a7001c250859f02a614e4181826f04ee014402b8f9506c20e9c19f84a6837f03c451e80451095054e00380f115a104be15d82aa81e316e415c88ad1a1e041c0898c9e81c3144c66680572169017e84f8e8905a9001e20687b70b76001c097813100be14e4022859f0a26131c2c685870f6610ec66f838d18de21b202fc5f10a721864798832d01e2075428984c7010a161c02f80e102a504be00389270995001e3db8f950b3e001c29c830304de06fc1d34007825e3e5402285bb016e123425e823d0482001a11ec5f11f2a1864456832d047a0754784448d808a16ec7ca859f15ae090405b812f0a26001e003843b10da337a0dfc61905fa06fc246832c888b0ae42228d0e83c716dc0f1435b86b60d541604b1b8a462c6a58fc8230b7d2c7651e867b0b7d2c6e2968a9295f704a457cd011191616f257bc573106d2b96094860091bf237c4d04ae18a0e3e7256fc613065a375c634871695b314e42cf8ad788aa06fa557c5950dfa2f6c2ec8ae4836b06d406f4957947a11044ab45558846289c5ed8aae87af0f5c37e42259f76089420443a7874e) (ReplayFast.packedGroup 6 0xc14309845f042602b429d90131b6a0cec60883bd146e0c943a282bf04e5135e3098606898f184c14b8a34898317c42f1832a894b150c2a08a128523032c1488d24888b011450743e18982347a18fc8cf038221d218dc5971ef90b4e5af85f48087126c02142d18b6e191c66840c78a0a031a12cc59f0889077e30b850b1b5d06560238d8a831306541168cbc8277129471c850b1f29044634582d32011043627e867281a3053472640c78a6e16cc2ce8627192212841ae82d0818b23fc4cb81231121024e71e866c805f04ec464401f803e3e2418387bf021a024c05680c7003e3e2418387bf021a024c056802f0d160a340628efc818f1b14017c2590cb1007e00f8307018d007e00f80c508be390c1f08cf501a1007e062802f003e0d5c07f81df01b204cc0c440d18cb2135a062c0ad08be0c1c06280d1041e083418f8195022200bc0994111860e117c05680c501a2083c106831b039a0c7c0ca81d30b3e1b3c019811113a90c7e12c892c863703441838f8916121efa068c45f0d16034418387bf015a0c6c2528161098d034629c859f063d031604b80c501a23f8c809835908290c562b985751fc104fe2cd8e9b027e177c0dc82990d363e245f1868a83db07b408e8e650d221a4c34e86b1062a3bba0f6c45f015a0c1c7c48195037207b238fc1b905150fee18480ad07f61ac4349869f1cca32c417443fb9f8639dc0dc82990f7e1a2c0a883fa86ff16641bf47178372190a383c59b0bb222942bc8dc884d709ac10943ef88c6381c1f746f9884228a2378c213127a2df2375c5bb14c6001a374cf451e911b5e182859f0c2611122eac5b10ba91b362ef8d590b7d151e2d885468d97070c37c4689824e0c5c33ac6930dbe19d20f1c2df03c5082e3ab820a8ceb0b142bd8d708cdf0ae417982148cdb148c45243638b72128408b8d9706ba3ad43fa83628a8b15144e2416b8d721a6c353816a8cb3083c10680328c97175c26a8b56809b065c0c9810d009904ee40b813b037a2aca30dc1c30ef9184629587068c0b14942cb861b209a1c041a482050e1a220a060c41b018110ce231841b07de10cc3a887550dbe1bec8178e0e8c0314dc60245ef8b362f5209ec0471a71004632586bd085e0fa4008813c8ba3260414e89c0885b165c21645bda03e31aa2bec5b3140515c66408bc1070e31fa2b6ccc5179a0e1c66141ad980212bc60940058bce17940028195035a201a2a9c3f50aa5158e2db805f201d155626a85430395151e28285d08a8b0a744c2451d8882189228dc885053a222a097c239025d13b68538688898f14e446644bd8a163c6a252c539094a083426444b788ae1b32258c59d0961082610485928963183c3dd44ad9c563e0c80544a9976216fa253c5b30c2a1742218c73f14b61ba429e8605086104d630981e30269123624e88a483c70c140f1433189fa0cc2241c4630905059e0b38e190985120e23a8f831845111622f8ed4888314bc2918988885b16642cd8a6e88432904094891c846b175c2104043846a010c337442b9c1e380471544219a5615dc3d744118606078a1efc5a90b5627ea1ebc5d71e6e33c21aac59706a90f0616b8fb305b203640a243a79342081c4c440b38b66167405982d48723223c1a988908687175c678421186862212016c02d05762ad209ac6c908022b2c381813504220c9a1c6c8d715de06f44aa407b857201ec68743798bb6176445f437386121c7c1fc43618bae357a16dc5d705b50cc61988678869f16b42a1834e86b7371c1bc83de86ab10842b885731b2612da198c6f106610d3e2318a608687081c443433f8a82268219dc5850f750cde1a8834f154d0c6e056830708be3e2418d8192865311b485e43258c260c1483b8ef91fb20cdc303432388da151c80c431b821a4292186c10b1e0d00c60188c14858308143e0428b9cca0a2c174427f8e6e1bec39a86290e5e1b5c79e827e84d709ac83042bf83e61b2a15ec213004d0ac62cb852b0c49066648d8afb147d02c62cb8ed8814b02940038199128e02c453340a58a5a066401380070562011405282bd0b4e16fc2ec856c814b0114540842b01490af6003819912b229e46848ae685630af4022852d210e0ac215ec199000e18843e942b1808a14b45ed8199000e188458342ab86a6109a0ccc199008a16ec15582b112921764292865885630ac4125812913b90ac62928acf18062b52155c9a10bb214943758a64850b04a416384b117150666022853103320d4c4f885d912e10a0602288af134106662ca81990ad615a47e842758bae1892125c6010ad215d47084241824e1cca0c4c307031104be254812e847f166415e423d8a461e2209dc3110f9503c63d38d0e818716ac18640a982d21042013c0a90186011436485c30e6a18a40038269004d030e05480450186184c1f384010f6e104a061c0a9000e165407886c90a7a09a4061822502763f5a112c401201e1b242db83030c26369c45682b91a1e1ec411b84470e8a2b7c51a82770bd208061cd82148277176c4d540f18152001c07886c90a7a28ec100813b18ce25f44bb86290a3904ee51d85950276263a100c007015203c4061900f08c21b242db82fd115a343c1168c7904020894103837300c20ca44424225826214f428d887f169908064ca83f7132d03c605480070b2a030c364853d01e2))) (q (ReplayFast.packedGroup 6 0x59e1b08892827f030444b8093111e14c4443889107220dfa049c8870182225c049889d027e04745f68525113504fe0b3888b012622740608897008a170c39c86b9110e319c442813f05821b1a09fc093113a03040f088968127059c44588870182225c2cb859d0126225422d8615027e227c2eb81710506222418481ed10d605ac1ee4171827e227c2eb88870182225c2cb8885042214cc4508625111237cc7d18951058d04fe04986211129024e0cd81671116221c0608897113e175c09f886b012605c4442409382ce04fc435889f0bae222c06088970b2e14ac683830911120ae4333889b045a126c049413f8182225c295889f02ce222c060813f1f46222209fc5d7110e0c24450813f0421066e44380c1112e07c47d184b111122214108819a83e3059c23989c30cee07c42ec889a83e3030444b85970ef9066e29988a082cf059c44e80c1112e07c444282110a66221c03d819a83e3059c25b889c82cf030444b816703c3226c2928045110e25441254167910e030444b889b0a4a059c1088fa30337228444441678182225c44d849b0bb2181427b80451e36227208bc4f70a021dfc02b410d88ba07d2060c893018222742d38d5b1135030608b80c10c42227a060c0c1111e14dc08b840700ae224c2d585d70c2a167c448841b021a13dc282889913c60db42a188870336221429787c510d63aac02881668337045c33f813112a2335c2e68cc482cf222c1b98888821b045c2038537021a08140b385370c4e0d2408b8407110e0d8c5e4867f10d5059e44980570a6e17dc44c816706da13f42a184c4821b015c2fb88930996202c70c84a5008e043444c40c1822e175c30a88931122030402b850b086a3dfa08bc5030336410408b419b913607c4198801f110a149c29b88951122166428185d91f462224380870d0336189c1a4823f03c238d2198c8910b32140c44a8343113e19dc44d85d90662270c3be43438cee22442cc88950662270c1a1889286633c6c28141f1912a224c0f8889f0a8a226a0f8c891111e22542cc81f11136176436841f1822e11843bd41e18a7a182c71e4117912216642818893022e149c0f0801f110a07c444c8331113e183c2d7903f0d5e3e8c36b805709ee222444585db08610cc62938895112216641a741f18a6e128464885b10a0a202c31384fb080a07c20f0c1170a4e225444888930b32140c0f085050d5e0d8444f4117912a140c4358117111e07842d885050b9e1abc30b889f1116076c2eb86cc83c3225444985031132120c44f903f0819045e43588951122224c281868911320cc402b903f0a160d6444f81eb022e129402384631db63674027872903c10cc6198889a8d1314dc4058627040a0d245e488868cef148c44d45278a5a14bc447801f1109140e44e8503111e001c102852d113a0e9444345038a06227c44e88951eae1cdc69788928a07221c44e88911a1221ac00f86d705c210e4153851b1ad5082e0e1820a8653115c194423f8bb208fa05fc599017d0bce610840285930b24179424f8a5e3d2a0bac1231bf104b6297850280af264c44680571352274482289ce80af3e8c44689cf13a223ec0928057137606ec09689db0d2e3ff423586e70d7219947e1831902ea05ec4d48151049e149a02bc0571326273c4e8888d208a01ec4d4412d8d12264c02b85af11f61bd433b812c8deb1a2416f80568d1318844dd888d13a6015c30785af139e1a244c946cd83822dc43694527a05625ea02bc99300ae08143664057892627344eb852713b2011400381ef13b63d5c02b87348d9b276424989cd0d2e1bd429686c58b2a1b32249c49313b2264c362801f0f911bd602289d8825b26a44e8812d139d1b164ec897b0a5e1a5c4b8469595f627aa208c2df082106566f481948a9b14ac56342578b3614bc3a041718a9a14cc103829d04ae166c34a82c702e2414a2a6c2070a661532345c59f1f0919ee6e9821485e3111c17845bd892216f2339cd1d0aea348a32cc41b18a910f65f8843c8c8f09044f5463f9582257a2f8cb370b132e9c1c38ba28a8b15041f7425184a205ea263c613209113160238d9a80db150403644a388b60a0a14ac4d11b5a28d43ae82951b29107e094837e880b325426243fd894613221ecc63f1421084610888968087150402143bd88c61bd21bac59b1a2d0cee2cc8360864b012c02640b589ba148c29580b507f90afe02285c28313117c18380ad03121b12146c5230e4509ce14e899083d30a3415f82730f7a07a2146cd91051a0a7415f81e91302169c6ad83a6857f1514146c273054e0b846b688d91ad509ce02281e98caa084c49e82a705c2352a080c5230a5e292a033c45f0c260c1436b8067026e01446d88c21065228dc08081d103a6037c562850f118e078e21c8bae8203184c033845f184209cc1468305065a117c182861318220404076c61321220aa2033c53b03c6164420f81e91d423abc06780ed00cd07a63098305065a078c2c4841f0b220c1422f81d1039a3fcc03386130c0e07a426341e383c6029c0658613201e10141f341e388be0ca451b845101be184c8618fa303c61b5c15f88c70a4219ec41b4065941a26c44c280651415078e22f845103c50afe29d86d7118e262c50c8a0f13463e8c1ba89b6851b184c362868b0a76404c1ec8db5051a28dc3bb42738dae) (q (ReplayFast.packedGroup 6 0x6ec3d48173824605ca063c5d702fe148c17180c70f2105fe3cd882f02ee3ccc79e40c7811e02340bb86610cca1c340bf40ab810e005c41382e3103d021e2eb8017011e023404388270a463d9c38683670fdd021e0ba845700060bfc29d8cb3010e163420e80ab109e211423185ab018d02ae047808d1ece1bcc29185d716321cfc2cc875917ee20d2043c2ff015616a43e6856b0aca05d422b853b1966175c047808d18a2021a055c0ab08c205d422b82ff0a7632cc00180c7811e02340ee821b1ecd02ae0ba845700060bfc29d8cb3089611340b18181018e02ac0eec79b109e07040bb86650dfe11e2063c45705fe05d429d8cb30bae02342b2856b0b521f3404385410cd9021e0ba8003010e1e6c4278177018e19941ee88548303115c00182ff02ea14ec659808f030217e4316879b109e070435b81768303115c2268163089605d417f853b196602ac4278463108902ae1df845705fe14ec043808f011a148c7b38bf90a821c4c39087590156060420182371a0a15820c0c17500060bfc29d8cb3015617dc00b808903ba1fc42b0831318d905d642f80171052000c3ce808f011a176429181750e821cfc33186f302ee3d9c428862110d105d62cd87fc80071f5400b8175000505e62d9866e80b3049c4f540039f460164001808b011a1eb43ec82eb06121a7c35887c31c061d8a02cc0590fbe200c045808d02f105fe28f85670bbd05e63f7852f16cd000e0bf805902f2060400183ba8303183c2d78a4882ff05e42248cd082f3016430785af0116023c0468179149234a20bcc0590816183c2ce817f030205e2205c60f0b5e023c044808d149231ca02ccfa300b212c400f842d0816016400f84110116023442a88110d822682208c08f011a2f42205c08f011a216c58c886080b30c1c2ce84c500b2022c044840b084a319420884fa80b30c1c2ce8059098b183c26245038c82200217bc8030c821fba02cc2f7015a116402c44fb90620c244024059879e0164795440b8116023440f88030a5a2d9c3f742f785ee183c0b080ad0822102a212c40b02c21046045808f011202347a986d50d3a1044408882705d62182208c08f01123d4c36a86f30d3a14b4045808d05c6147c5f2881c8817022c047808d103e20c44178f670e361a9c0b082eb10090bde0c083070b3a05e612a85f482eb05d4183841082eb005c20883010f7205d43f787db0fda176c2cc8089011a093c297840a82eb023c044808d02f2049c0ba87dd1006188440e824f0d061bcc7b3881082f3022404687710ece1dbc32086a30d0e093a00bc0170faa05e43f98779084a1e54091817505ed05e63d4817909f610943af44fb82f2049c0ba8503084b0c14208c255214105e60bc865f1be61b842088129173d10464438ffd0fed05e604580891e9205e4092888685ef01ec40441758d42190200bc01702ea01ec30b859d05ee20742eb841110121fb4045808915120954028878c882314bc29687dd096e201217bc6170b3a0bdc12a80510f52022c044808d0c821a8c35286d90cc63d2479e8b670a5e109217bc08f011a1ea432086a30e1a20e47b3884082eb005c047808d10d21ff442f8175103219047bd86a282eb05d4839879c85c7023c044808d1ea63d847b341758ffa005c43485d7107a022c0448a890a46217a00bc08b01121f0c0ba87fd002e206432086a50cc60b8c3ce8f4910790b8e3fe801710321904351870d05c6215c79a885e85c70c14309859f0989005e30982fd05ca2124208879d02c217f47ae8a3705ee181c00b878105c510463fe808b011220f40948ce91e9105d63d48411048a13ec3c28175026201ec04680a905be158c3428cb68a4b137c853417589f61e1404580890c821a943318f4902ea1de2281c07b0f19104612a8410884b1e4425b878688231674309808700a210942088786884b022c044850302f2109432f4503824604a43bc44258dc237cc04382c50af6109420887e089ff383c40644fb8b3a184c18284c584aa411a0fac1f51b82219a23ec5bb03d110c62ae906f08e90a06022853318ce0a0213fc27f13351016742827687ef34cc69b84af1a5906f64cd888710de06f449043918966328a1b9c8cb11010d0e41b857506850d866e482b3136d0d5612d8d57114d0d0e16188de839b210c571801f149d00260e6800886632d542fa431f80623c120d8c407128503de0d880f6855704c403e8e15009900fe01f857705550b062478e6e84ff39944d7423f89fe28520fac19700fa11ea0f8c31f11890786093837e83370ef44d0416b8a123c6a090c4630bae04846cc4167962a2c4a062c8bf02ce230c06288c082cf188446089af02ce22f445d85a7110e22e421c8d0910e205ac0cd801f114614bc17087d6833722dc0b8c007040a1a320b5cda1008a3424438876b06221b5c13f88b682cf230444388bb0b4e22e420d85c10e5e1b7c603802510e222dc0228c6711460c1c0568cab0c4226ba062c0c50b2a04fe2ec88f0818b168c0228bca81830314092812711e9024e0b580c1112e024c44785310b2e04fc44f85b302e2045c0b3889482e304fc44f80c1112e024c447853111220e4411a413f827e047406088970126223c298859711220e444a880bf06aa1bdc108862108b20c1c44a847d113606e42ec8dfa82d7030444b8093111e227427f83f71121) (ReplayFast.packedGroup 6 0x1e7a053c305018a1d241828051057a019c22c85b701da03cc053819702be4292062c4591fe502be17282fd0c4216ec30985b70c0e011445682b90cde085433d82390a4a078c1cd405380a624e4294890e80a70acc0298529120d014e0cc8917122a22ac48c40518b3e18842dd8613015e035c18284590dae03840288053097e01147d1837b1cde10e40a280c503ea221a06bc6210b7610e43108613026a17cc06b82bf02e6403c397873708c21a4c37d847504fd035e089804501ae22c209ac68b02da044c09a416d808a04c45ae868b02da02bc102883709e6287a0b6c0af040a167c22b86cf008a044c09a816d09e628840fd8a2282db01140b688b3134105b602284f2826b011443688b3116102be310859f0b76011400384570d9e1b5c29b8131015e0d6421f813520fe337c0e588b110da169429484a8826b02bc25d80070b7600340c840af8b3e001c22b86130a6e406c2dd81810dae1b3c3108c21099216342c384a1065207fc0bf86090c0e06fc74481350e56006c2a7831d019602bc0b68c6f11e506fe0038537099212842c7861309a105fe310843882e316b40df412f933e398c4d9412d840e0baa05fcdc90af6088a00bc56f0586073a006c319002e00341788006802f005c006c12d02fe0d8c2dc80bf041216ec170800c802f04b40bf8319017e0afc39786df008a001c10283a5144e2bec7d18910801b16ec0068016825b16e425082f7017e369c2cf82b909ca083409740bf863205fc0b882e3003e02fc2ed82bf0e5e1a4c731812d0a6e128410284c906921b7c39885950c4a148c12d8de7148904b62dd812d092502fe1718171003e14dc25082bf0e5e1b7c1a0820509920d241ae89ad0a5e02fa1aec87d14590d0615f872f0d260c640bf82e302e2007c161856f0aea01142df83ff025a356c518417186320afc397869302e2001c1028e631522169c6ad8a9282e305c418c42e386320afc3978693008a0d0400382051cc60d7416185750ade0b8a1aeca8f15f624ca1a0c341135a0c6415f872f06821a4c2ca835d1f8a148c732812311a90d761a0894d0b4e356c4a943418a6e12841a0820509920d741a4817f0dd60c6415f872f0dbe011457d84a10b3e108c6f384190f321d2a1a0c319057e1cbc3498e6305860b1c2b783239ab6103a104c2b905fa19ea062c2bf0e5e1a4c1028e630b760b0c062856f19ce081416185751cc628b454a8535151d05fe28384a10412206c1a4831902fe0afc3978693040a0b0c2bd857519221b7c2ca86fd08460d02104c319094205fc6488205008a28f41044319808a237a17bc20f17ee001a178c2050a5e0e92104c6c50ad215d4725406384121f8a001c00300c5089e00185a08413000c30e401580060052083c0030c3d01fe6768092802f16e42a5400d8b72349c15c8ceb09c2041c1538057002e003417840178a2a005c08384f700fe1f9c431883680ff1454083800711d60d7426d86eb057216e46758227041200ca006c4df09c233ac2dc8d27057213dc5fd8fdb1cba01fc006856d20060c6449882f70a350c665978557106d0bde0a685bd13c10bc67ed82f0802f0ae400b8f72820f16e46938655054e262c29784f7170a2e247b84017820e005a178cbfb00fe00344b142eb8a660882016c2df00590b8e2968dca80bf3c6c16f8509005b183c2d78609005a13b402f42d18602428212ac1270ce9093e29781c120a5086e7838130835f06bc3a341dd9d8639ba0ecc14d012506d621c8cc68347011425941918a1e1804289418188ae3b520bfc601000d05de3098ac50646037a0bac1c313d505661f981b4818f0c1406c8159209206440c987691f4a3692055c96f0a8225ca046c2e10119023e08e8188811b04c40ed83730721022e2cc85de81133f1c7bc408783b21bba001c7d1000601140438c5d0e29021e2ec80030b2a023c04685230a3e15ac79c401785723e2c17d85e7088e068a001c0870116005c04380030cbe1b843f78821180e2092043c089010e1e92044c0030112023414e824f0d0e1ad418c81bb0ec5000e00187848117000c00b808b01121e3c05587ee810f021c0638801018e05d400180170c421e2c3f7817f1335031e04381dd002e20ac10d80c710a605dc32f88410dc204a4707884c818f031c043881d05fe06040ba41dd818e05d42ce86210b5e183c0ee89af05fe338c7c582b919fa059417882370c0e0b44271870283bb086c063801703ba200c40481770252197c37084fe83bb09540ba860f0b3a0bfc0ee421b818e021c0ba859d00061e843c6860f05fe09540eecf4d02e7338c2218cfc818f000c2ed80c70f16166c32086a70bbe000c291879a818f031c045808903ba18844cd817313d50776043808b011221040ee86a50cc63d2440041dd810e140a063c087018e05d40bb865d0d3a1904400817f82ee199437f8cd108c242da063c003002e022c04480c70f1d05ce3748640818f1fbc32086a50cc602ae7a48820810f021c055808f011a3d9c38d86a70006022c0b982eb018e1e320b9c01705ed031e047808d1ece1c6c35386650116022417587ed012606ec0b940ab802e021c001808b011202343cd8811104e0bac35286630b922682043c17500060bfc04380ab018e05fc427818188aa0954659417f811e02347b3871b0e32199436d8f3d0006022c04487910eea)))) (q (q (ReplayFast.packedGroup 6 0x8405c804d80fa013205cc02101a602e4595809316da031c0f740b9804600842ce859f01a224f404980db004600842ce80b909ee035453a8a7d14d61aac24d89a081ab16744f989ff13ca049c20d8185143102e62cf85ed0b3a2c1457a8a85208a02e455040d181a6167406882e10126167c00b802701b603541ec85a30b3e26742a489ec81ab167c00b83d90b4613dc07b8d0317be0354839897681ef0a044ba40db87523e245b98b3501b6052c5b440d181a2024a069c5eb0bda098c83040d181a60342010c023004204c404980c1096a2c92010c021012604c42f585ed0bc217a407b8b490662052c07cc2cd168d03de0a4814d01ee2dba010c09300e604c42ce802108722dcc0a68b5a804304c401185eb0b3e16042bf85e10b3a0ea424a8beb036e00841db40db8bd617b43ae830c81a72cb45b785eb0bda17842f48153029a06cc198810b043503465b785eb0bda17842f48b2d02a605343a7833080cb16740f140238b3a019473e80d3004503360e98f2680cb008c0698065004601145ba80db173a17ac2cf85ed0bc217a416681450e9e2e0400d848f05a60a1c6f08b7d166e03a406840658046005c14c85eb0b3e17b42f085e91ce6033402282bf173a2dd439a862900ca04c4169887b09aa036c0db8bb50bf6317a032c04516ea17ac2f680651e0e06cc06dcb6b02fe024a032c04516ea39cc2cf8065091e055c0a187c716fa2dac0bf821081a701145cc40cd81b603642bf858501a5008e2bf8585019a036406d8e730046034e1908ec505b1031e5b685eb0bda05340c08b4d0366050c10d4023819a03e42cf859d13e6024c7c38127118e39cc2f585850bda17840af8c9f01a60aac0988187018e065c73286990dca283c4ff84af0045034e2cf859d13e6024c7c3812716922d1c069883316b5057e2f58583036606dc22640f98b3a024c2f585ed0bc217a45ba817f16d606cc0a18f07026212cc16940cd8b3a03342cf80f9127a05b406f82ad0802057c1bb83f51a9903e62ce8093019a17ac2cf85ed0bc217a407c816d055a058c1908b9916ee3e1c4f9848f02e5058e07c816302db167414782a105c205b20b1c59d012603342f5859f0bda037c0b18e6d091e3b747379061028a05c4259817682c7167c2ce8b7d118e0ddc0108d4c81f3058c066c59d0b3e032c06480cd01f203f40df82a3031e073c049893d16da2cac0f7c181029a1d3c5a641cf8bd6167c2f4802705e6073c108804503a317ac2f685e10bd22cdc5ba814d02960b4c7408b6a839f01145be41bf81fa03e406480930b3a0b845b7836f029a054c3a78c1c833313c446341978b3a26da0b1c59f0b0215fc2ce8ea11d5e0aa40b18291118d057e463815e832301145d7418f8b3e3f343a28212830f167c0c38b2716522cac61780d2830f167c0c08b6116da05246178b488303167c0a6814b168e0b045b1415382a62d920bfc5eb0bda17842f4814b028e2cdc6ef82d282ef2c940a58b4882e739bc093833082e316745b581a3168d05b62bf858505ad058e2cf859d0de1057e2ce804704ba2eda0a9cb2d02962dba09ac59d118d044e49e8b4c822317ec1ec40f7859a2d82079c3091d3503b6092842a81cf40e452d40c5853a309a05ac4e703720c2414540a5893a05c2038c30707f5014e073824d053d005e02282bf0e5e1a4c36f801700a601c405289a102520a1412540a5a11a005a038c0c500e217644834071a0d6005e0388053002e019e0228d0911bd014e052804513e227bc2ec85230d85005e06288f511fe031415f872f0d2601140528595002e019c07680530df9019e2db80a505720a5402885bb0bce0b848344017818a16dc15f872d0e5e029400b82ff030e0b2410a40178d2616540768c8d0dfa005c1028067092e02d4291896d02e2257205ac523081d005e7318017064501c605280c5016a25ac0388968816b0c6468489ec814b00340628595008a0afc39787370df6029418c80b5027e25aa05ac0510c421a54684818f137d029605281ef0c420afc39b86fb0e6a18a4397804501e5029606280b5014a081413482bf0e5e165437e85dd0bb20e944d040b5818a014415f872f0d2602d407680f708f902d615f872f0b2a02c437e80b5149903b62ed85750bb2208c20782c4816b165407b82bf0e5e02d407640f78572199c11b902b1be2058c20140f38a5616dc806843113d503b60fe86fc81af14bc2918a30818b03147d1804511be0afc39786df008a0d5441b857302a635c41bc40c59f46031405a82bf0e5e01142ca86fd11be054c12a8378818b0afc3978693008a007c0038205068602be26e8e631635021e26383c9010d029e15c8200810f403c016843905fa16dc36480750572343c10a867b0f02110c16484df09d2089407b868b063e1e4a016c02d201e021c78d84df0d91021e16f82d521463a22033c5bb000e06446314065891e009a028c065201e11bc23680510c4216ec0338303008a0afc36487350a7a021c22b853b0d9e3f5421c874502622d6c458879710f5021e033830300ca403c237846d00a2188430980a51f9a1d14043832c80cf01940578051008a293443b4065860a0314807846f08da02bc310861300ca1d1431a81d11b5a044420940658c26029c1f38051057a019c1a48305018a403c022846f015e05dc15f8a4d0e5e01943828e3f074e) (q (ReplayFast.packedGroup 6 0x17a4005804f04263c840f989128017004400183ab0016000c00c859f0bda16742f48b7b127a01f413b40118022002c00180190bd6167c2f6859d0bd20554025832504ee12cc098811280232b74001400b8006008c0018add002e14f40058461002201140be802909a900460088943000500460158029002100ae1d580028053000c2f585ed0099002e001800b00470eb41d58190804327ac43c899a802304c45ad400b8022002c0014011800617ac2f088330929002e07d8248801313e411f40038012002c5bd800300222e84257859f0b3a1112008c00b107e2ea4010800b166a00645c6800916f600ec1c78ba500060ce4266801080430084001400b8006167c2ce81c7072a002c014829707ea1544011857f0bc21822014c395000613dc2cf85810afe16740144023872a000c27b859f0b0215fc2ce8023005313ac4634023872a002c3b280090032167c2c285ed0bc216742f482970dde0cb40f4827704de03d40fc8159061d004603280028017000c27b859f0b0215fc2ce81988007002c0018b37075233aa001c00b0006133400c85810afe00440118383072a0e7c1d484f1174e35345d18b91052e0ccc0758f010c5e18dc35e868f06e221641f48bab176a025c377803916e9008e0058ceb173200642f685e10b3a3a0c2ce802a8023002c004859f0b3a23645be400b80122dec008800b00060e0c2668019175e2cd45c68ba5074200ec0758ba100f20ccc31786bd1c5e0dc41f58bb309be2dfc0f280ee8023167c2ce8515175d002e5d7859f0b3a0e5c28a40038016008c5ce8011175e101c24889e316ea2cdc0048b7d0076000a008c0090bc2002c0118b3716fa00ec5ce8019172217b40088491065a2dd4189803d00072e9c0018028807b26fc2cf83a3072a2e8c02b834d066e2aa2008c023175d002e2f0857f001618240048011081a03741c18553004600f2008c0090032167c2f6859d0bd2004413b80f507b6010402b84150a1a0fc42f840418bc215fc0058609008e00242cf859d0706143c01ec019166e2e445be8b9d176a2edc075803b04fa06ac1f68226802317842bf800b0c1200242cf859d008e143c2f0857f0c12167c5be8b9d176e04445da400b8bd6160c22883f300120064005801100462cdc5c88b7d01d600f407f8dbb090e104c1c183c300f218bc31886bb0c7601045a183cf17562ebc1ca83d3174d00f600c802317222cdc0048b7d01d62e7400580110b3e17b42f0859d16ea0cb4014803d0c6e1a3c768824503d100f603c83831de100e600c8b91173a0c4c13e85850bda0dac7688053170609145a182930d0a03d40ac82f48053067400c8b9104fa03ac5d3802900f2089c31b83eb07c61a3c5db8bab06d60da45c140238b3e16742874011812a2cc40248b2a8017167c2ce83a300160e84286400b8012006459b8b9116fa2e745d380eb0076000c6dd86ef090e0e0c06e807907860f6c3188b430c760102001cb37007600645c8827d0bd6167c2f685e10bd22dd40ce800307c62eac1ea833d079a2d0c468800b05a5000e59b8019172203ac0e880028013017400884f70046167c2c0857f0072002401e807309e230bc07c407380ca004201ec023002200e4004809109ee0ec42cf85810afe00f40398b2480131d9427b80190b3e16042bf85e10b3a231c0d18d4d09e20fd411482e107ce002406f4073985e13c4032c59f026900f609c80930292052c01e859d1692124421c403d8b3e15fc2c28c2f05b900e60088091004600642cf8395166a2e345d080eb007a3c7c318863b00722d6c6178e6f03ba04c45bf810b048a05a45b4809f1682060c3938b72807300f41c1859f0b3a231c26680b916d205240494011812200441cb8395175d00460488383004617ac2f685e10bd202b401c83b117462e9c01e833300ca0b4c0088b6b059a00645c880eb174e2e041448bb700e63b845c14073835e07645ba406580322e44075859f185e07740988b811cde09140b48105020618c40c5863b1706027c12f8b42802300645c880eb174e052403b862f00222ed42408064807302441c180230032167c2f685e10b3a0ea47e6848f0a1e133401c813905c239bc039832d0afe161427786ee80e72e945ad814903522eb201cc59f058216742cf80230a1e1334048838300722d645a3803d00322d441668073169d00e62ce859f0046143c266809107520e0c5b48039017300641668b7f00e62e32056c091166e0ea459a409180ae33ac048859f07e200c46ea402380462e4c02ec05d0032167c2f685e9042600c4790836507b61012011c2050b3e16741098b2d00462e64063851480e709ec388810480472c8c00c8b87048a167c2ce8f1f1f0e18c42ad863b008a283c4f983530c9e27940718909015a2cfa00cc02300e600642cf859d1dda071c59b407380e60064675885d017101ce00c8ceb00321674039843b175d01ce00c80570b3a0e2421d8ba4805301cc01485888173006402b859d08762e841c58bae812b00f401d8b78812317c4014c02908ce2cca014c38507122cc2011c01919d500862cf859d038d00660108019012a00a404887b5019d008601184f7053217ac2bf85ed0bc216742f48021017204c406683210c720cc425984d504e222c2066c0fd1d1502e601080230172167417080c787522e5205cc59d06420332010c5eb0bda) (ReplayFast.packedGroup 6 0x16e4004800d1fb2135c2238002801301ec7d1819105fe3cc4004403380f622b411b815d02ae011c7d18159026202dc21c8ce0801b018c45682391a1e0bfc79880ef042e003408c841d006503be10281610162083c0a4815902a617ba004c2b9016203bc02685410a46002409a80070a82018c69e8140826b175c2cd853920fe00ee27b8fd68013013417f8173093a073c0048007026a0bfc27b803b1c7240ec39d816505e904d629c804d0a4615042cd855f053209bc11681aa801305cc24e81cf001219e2077c0b102c2166c02681530a46189437080ee8173383c05c40f180d626fc31989ea81df03bc078819d1c1d018e07f8063000e01340a48153057204d20e7c7210e26046a09ac49b0b2e0bfc380870d0235018e0588161022201340a9808f038e166c37e873f0de618946f987210e1e0ae417f81291d4e193c20f811f056a15e42b7820500920d2408d8517207603dc09a817302ae13dc39284d905360cd403141cd8e3a024a0e3c523009907161168706837f118422741b3840e02c20d5c17303560132085cfa7021506be06e812901d506ae0ab848c82db058405a41638b5602e20b0c161205503062ec804c816f02dc0b180c102e6001c0cc80b102da08c20b1c00702c6231c310859702e60b6c07f41a982a2113a0d1cc1b1af2015c6bf41a1979a015c662419d81c204a406a404b8096024a0ccc0a70c32074c22e830503320b7c049808f024e02c20ccc4c1009d015e1c38056832f0db402b407188be01c20c9c5231f2d06461e48224831f14ac11a418b8262192a0c3c5970c21003625085b90019061606283090aca15bc173411b855e0f92089c11b0226043c123902a8307140402b40cf8b6620cc2e74007800e033a046c007011902ae00380aa8303001c1b0417f800e18fa0bec00706e505de00386f882e7001c50a4171800e10820b6c0071bd505a6003838c82c7001c517415f800e19420adc0070ca9056600384b282af001c12e4153800e3f4a0a6c007149d052600388428287001c3f44135800e2192099c00715d504be0038a9c8243001c546411b800e2aaa089c00715b504460038908821f001c4a5410b800e259a083c007123904160038a5c8207001c50440ff800e287207ec007148103ee0038a3281f3001c52840f7800e2af207ac007154903c60038b0a81df001c57e40eb800e2a62071c007102903860038a8a81bf001c4a040dd800e24ea06dc007136d0356003897281a7001c4f240c7800e291a05cc00713fd02d6003898a8163001c4d140af800e272a048c00712bd023e00389f280d7001c4aa4067800e2b8a02ec6250e7e37cc34e808e80ab049c64e404d800e2862022c0070399005e29b835707f9003615c804c800f001c00b87731436148c4b84007800e011432689f0800f3d5c3988595000e1db413a40079eae1cbc2eb80071a1213746c74007801a001c00f8f570e5e165402a4007800e296429781211301014605888f4800f001c15f872f0b2a014402ac13f120d014603382bf0e5e165409f89f0801b0afc397805d0b2a04fc5064007857e1cbc34f8693008a01742dd80b908ba001c4ce800d138a07a41838621142202d424f400d80ba001c05c804500a20c1430c81d3142208f4506400781720afc3988595000e014401387730a39001e05c845d001a0c1c29c801f000e083c02a82b900e6058408d82f9091239fc0c94055801a0c1c05c845d0a72024463d801f000e081415f872f0d261cc42ca80af0c49003600680b9018e001c02a8007040a0afc3978693025e188403589a680ab02e422e8161060201546f140c78172101c00681d481730afc3978595027e281a035c2bf0e5a368c39a8629008a01ac5f3854307f225da035c2bf0e6a18a4022898d00d6286a058ce6511ed017600b82bf0e5e1dcc058403d820e19f201ac34d00ad009e30c80e10f6e009c150845d03a60c1402e826703263f8c0ad8264804f1edc01382670171009e01e81a1007a11740e98305108e1fe40138e0b028a3c7465a8eeb116a015c1af8481026600d4122816906220b7c69985711aee3da40e24027807a0c1422e81d30c32031c013835f108e1fe445a8093038e145435f8145137103460dd812304a1033e5828093150a210c3398af4818314ec22d805c814f03044a8400f801e024a047ce631cca081404740238bb2008a001c003014d033600180f0818f000c13540b980061212056c003065d02a600186ce812f000c141409580060bba048c0031dad020600187ba80f3000c0fb40778006043a039c0031e990196001823a80bb000c6ec40538006406a027c0030be901360018592809702a449a8127123d01061ad83f11e2100f600186190f7500ee27e80568073007c206402b86a2015a014c73d0431008e29180be8033000c251401184aa1bda005c6910d26368c35886ad0bfd000e2cf859d0032145400c80110016000c2cf85810afe16741d7839d0a1e13d41668b948033002c00c80290056008c5d940298b3a10ec2cf859d007500462cf859d002200a401c803b838e2eba01ccceb0053000c1d6801100162ecc00c8023971a15645d740118022000c07d84811dbd004600188330046000c07d8b69175a00441cc808080232ebc0058bb3174a35340084023800603ec1d680850005004621784cf13f5002e001859f0bda))) (q (q (ReplayFast.packedGroup 6 0x17c0e9802713d626bc159808d11ce3474580408d80be074c0498003004e27ac2cd8617024e39940438df30a4209d2045c0030bae009c30b812700a602fa044c12d0c86290c0338ad280df009c2cd805519ca27aa035c02713da26c482289f880bf000c30b83050655009e00180271c160ea478d402780060b7c00180270262382c21b819900d6330c02f8d4680d7000c01381311c1610dc0cc805f06be24fc4cf8e191332018e0cb8cc4804f000c705843700be009c035894f0465017e0018e0b00c6017c051843680bf000c4cc8063110e01bc4cd806713420224510808b144a14fc219805f1455022e0b580028113000c037899b1332018c0ef842d1342022409f87511dca022a044c00300c63e8c4d08347011205ac52b4089800608bc2a0808880cf000c30b808080c7000c0318067097a000c443806f133629e4537892901da022e02f8a8680cf000c033806304f22672033c003096e265c0018e0b00ce188421b40678b3226944cf899912ea14bc2eb841b069e088c0cc899a80c7018c03388f5000601bc4cd8887133203b4044c05f134901ae16f800280cf000c031892305be000c536888700de266c1678a7100ce12b453b406780be000a031c18300c600ac4cb40638006382c21b8199134238fc38586e50852265a02ec1831339016602c899a809b000c026861700f626bc64e80538a42021a026cab1009a26bc64e83090a9a07b4472404d86020ae42cc85d7009a1c046e4870d0af2046c587404d8a462c3a024cb0f0252008a022c9eb024e008c5034041894a045450b403f937e05d40f8403d840a148c2f74033982e35d402b8d7a804b036470640158b561b7470740078e02189438486e1007d000e0588041000600cc0d780070049000e00a8003018201142cd81c71eda00f2022c08f009a176401982570dca056405c40418066071c0ac8c9c807b00cc07e81771c1e031a01ac0351bcd00ce7d181c7011e011406d402582be071c0c040158162001c05781c7004a00cc047803d0162166402685d90bbe1a9c34d813f0ea2010402485410029012686080f4802b16642ec85df0d3604a416387010e1a199402983090616038c753841f023e0ad438385790092146419a8623002a196c34081e70ade3d240d28a6080a716643a6856f1d4d010602680d501ba02ac08783091a9e18b4301815108ae0ecc0df403d809a00f42a080fe807b023c2cc804d00c604fc39081c702b61582019c08f009a010401981c7004a03742ec812f08d6024a019c0af038e00940198599009a1764031813f0ea200f47c085ab0f56031a01ec0af009a071c01280330a82166413a86e11be6010418580b100c60f0c2ec8025038e014c0a8803d083605fc5448090807b00f42ec8599070100f601285d9038e050c0838171151217bc213811f056a1c1c04d81e7069600f2029c02500c6071c0298171038a3652029c5d9053a0222020c1c7004a00cc2cc82751be6010406f90c102090106026813f0ea20c240b18f80806701342ec80d501161a6c01980f5218202c2019c0f70b32018c07c829d013a094c11682b905f603840a88a88804b00cc01280ff00820132027c3090bae177c079869b0d4e1c7a020cbe9009e010401981c701a615042eb84590c56368c34e86f300a60c241c9874d0c060ecc2b784610352412a029c16d01b5013e020816d038e26fc0908105008b01540494041815e02c42cd804d0a82175c1c0403397d201140e38041006602c2020c04d008a010405780ff016a15040c240459f46036a020c007016100ce2ed805c800f18840038093008200cc7d1804500aa04ba019c0c10066024c0208149043900ce012853701260104093803300a6115c02740538262076c0be84391951013e30980528067001c09780930082009402a814d00660232020c133000f024c2cd80250c42001c02089eb009e3e8c00f86d701d603f44df85db0a5e070c829404f8c42010401280070a6e10e40ac813102d206d465481db063a184c22b804e8083024c09380230099001e0498007008214ac33940418c4210e404985b713d614ac0208159026205a40358b5d19520dd451c81da808314ac0128fa301d6176c64e88a10636047410281b30d3a062407e402580ce2fa402085db0dfa1bdc05480251b6611d2012c0d3008202c404f80670bb62fa439f86250dc237cc04c89bf1cc608144e080251bce001c1a480a48133010405882b300ce176c04c81591b910266054804100ce176c5f487410df63e9c03384590152010405882b30bb62fa439f869d0e0218a436c85b71b92047404c815105d2183429e85610626190a04cc5db089e0ecc7a980990e2e063204fc0b100822fa403380a90bee0134069808f0bb61cfc34e86250dc21c0436c80350c861b44679826d078e0f2c6f38d2b033e0394230812b07660ed423484190dda114c31d815105da027a052cae1009a02940b94087860a116402740418082036c0668fa30162166c04380af0222030412780a98c42040a043c08700ce03ec06081070b36177c35c81cc810f0a64043815a8083036c0018161009a056417f8f8b045a40ac0a881610162166c03385d90c42177c34d87410df61b942db81131b9203c43838579171614f45ee83c50c1a2a24085403388ae02a2006c041081900260d08cc280070bfc03d8d0f0066) (ReplayFast.packedGroup 6 0x162eb809300ee00144fc89990c7a2402002c00d014e04c406880f1001232bc03b85d708e2024c27b80c108360014295802b000e11ac21388fd00c21b9c00c869b00a1001605380770bae024c0608905016e267405d846504d2293400c89b0800302e40298001000a027c006805b072a162c16c80eb0eba0042002c0011cc2191411480048023027c00e8112800b016c16a80130159000602d801109560004010800500623f3424783c11cde164403c807e800b0004010801b00a6003400883a9022612641fb80930296051c0128005007e02ca012c1ad1831008602d810700020b5411582bb05b1000600680530eba0004010801d0752044a00ec5e50bce0c3400e402181d6003200ec5e503ad000600881310156062c295801d1946000405f80fe803b04c400e80ab09aa155409e80210906038200ec0ab039600ba00dc00d073e014a00ac0850106032c064801d003608ac7ad40118022005401e83df004a01140e183bd134201143658a6907dd011605a84330a820362012c0d308c6009453488d50a462982012c33b0a46120c47740119336004402288e68023266c008805b001a10dc04c81130bc6011c01280fd0092132c261820500263edc6b7855b114201d44d74049873e003200ac011002a236c4cd89eb00b2008c57f4015807a024c006843707be27ec035805b0386012400a8543056e01d454a404987be27ec0358543056e29540238d391f4602aa00ac06b038602642eb821d024e095432b814f040604e485986708023004446e8ae714f2049c0118b02802301240518461002a23b4588808b13da0044543401589060052024c0df007a118c4cd89eb11c20164024804d12c100564f5801511c1037e029800d0752028c06f8d7d1b0e133c0238d8881bf042400640a393f62a0c58680a3162e23a43658af081a7011c2cc8a69173501f637b8f54805f00bc651400580fa00fc002401180223812059c0ab016502e609880ab014e02ce0448ca2811f00ac295837e80a710dc006400982aa00c41f08eeb001100ce4c3829d013500962a18166801b014c06f8025017203dc069808f013e178c2f285e7016635ac324840d0b6a003477f80331b020f6c01e81031a3e09da059c02501a6027c07a4025822a360406f80251dfe06dc059411581be04544fd803d08c6281208ac0df008e0452081c10b08c6040a08acd8501be045208cc9a1082e26d201fc5e50bce0aaa000c001007d033e00084088007033c00141178c36000a089c7eb0005039e073800282230b44001402f800200ba087c1790005042e00085d0820f0004604410580021f3a081c001130503fe00081bc81fb065400140fb800209ca07cc13b000503de2ea8002800b000400240f58002194a078c4a7000503be2a38002816702cc00140ed8cfe000a075c00107a103a60008d9081cb000448140e39016000a070c0010ffd037e6de800281bb1dfc00140db9966000a06cc001157503566f4800281a7370c00140d1886a000a066c5cf0005031e2e580028187183c00140c18c2a000a05ec5c7000502e62d88002816f00044e240b5800226fa058c001137902be00088f8815700040ed40a98002297a052c0011391028e0008ab681431414001409f8a12000a04ec001054d026e00089c68133142c00140918b9a000a047c5d30005023600089788117000455c40898002270a043c003022e01ee2cd85d71f82064c4f84077805223fa037c0c30002221c33589c080d700044e040678002264202fc0291245016e2d9800280ab429402d80030b8a12ec03b40538afa000a01bc9a500a604a401b40539402269402a8a110a56014a02ac90b134a01544f3801f131a14bc0294055934a14b4029c673012500f64d2809313ea049c01bc023143500b629189f08053000400189970b3626fc098802913d6076c01f8093024600b45a58ca319521b4c2e6843713da27740f5803d13e100a604980010c4204c44cb859b137e06ec091805313ea00dc2eb86b30a5a26b46fb802901a225fa01bc03713b9014e4cb862100a6101c4ee40538002048c4df81bb0b3614b464e8df702f602744fa89ad12fe175c01440378002000c09189bf0376188430a89f508ca26b400c82a70f9e32842de8cbe805b000429589bf0382165c5a582b1049e37cc4cb809312fe399401489ac804f08b40d389f08003000c16f8053014e000c049802d00a6062c03d8001000601ec01384bd00d614ac05f8c9d1359003e29780be800300040018e0b0922014c49740018006014c70580550332120424581311066017c00480011e2e003a000c00300a604c40cc8e0b10662f341dc80370002328c07484811992067c2398311193605bc05e81c9191e19a431d80a107863794423814480bf371c775834508950156001840d064e0984181853b026e115c206402d805a000a029c003005a000c03d8052802b01642a1801480a7000c02f81b9060a009c2cd8617011a014c2eb8093011601543218a8f00ce035c1eb8a9480ab017c0dc81d300a60234049808b0bae009c2cd864313ba019c12d806e80a7024c01380531536049c0118aa280a7000c046805f03720c14013859b0c2e176c02a805304b2190c4f340558006176c78d84f7004e166c0448003004e176c2cd8617024e39940438df3218d014e00180270c2e27b40298054811b)) (q (ReplayFast.packedGroup 6 0x27c00940038bee267c005800305fe043a005c5430b5214ac238874c801317dc2eb80050015001e0028001048a0274003803d0bae03ec29784711fbd001e07d806708e2007427b8b8f01cd00160008025000e00f4004800d000a028400880b500ee25fc4f78eab0b52150c06289ac802300242208022800b00040028007001200440498a4d002a006c4f64015a10600ac0f04011807a175c0498099149a004410e908280232934008400d801228f40498471003628f4003803d0bae000427b81051ee10026003803d000a0814000802500420034004801500ee2774183852d081a1e8c018845d0a7203e40398243019d0056049812700650026003803d0002007400a80a1003e029c09880090136150c0238ce08013024c0068015003e01dc09880a7000a081400b80010142009400e80270a4600bc00481b100320df45e98cd700ae0462013c015003e008c03b4015800213dc4718023002a27b2011c0930037049c014400d800e000404f809911c601040064015800e00f403b804313e100462eb821d13d9003623884f7000e00f42eb8fd68013148c5034005800e00f4004800109ee00340828471000a27c2006c03d0bae0024049800d00ce0234093852f0bdd00360008009007a024c006897504822602006c5990bae13dc2979016801300242eb800e8013000427b8009132e001c005899d030e37344cf809f0055002e01e8471000202844cf854309ba00ea004c0090126000427b88e30442087c4f6400980020264050800901da01dc00e8093014e12d40988bc717a6015c4f18cd68013000404c8039000200740538089026202ac65440058bae15041464001812600240038001024e002c002897f1f4602d42cd89ad121a0acc17389f08017016c00880c1019a00340048001024e0474005801500ed002e02d80b50b36029c4ee845d060e14b4018804f001626b200ac4911f1100460048001024e02d402c81c3001a166c00880150bae02d44f6852b063603cc37989ad0572009c3334015802200240008127016a01640e1800d0bae166c053801f0c862772008c0090002049c05a8059038600342eb859b04b60042006c0010012049c0064003807a425c03340018012001c000899b0006135402f80ff024a066c4924003800e00044cd8003016a3e8c00d4003800e008c000899b000600b400a80a8805b001c0118003001e00044cd81c30335000e53f806b06123e8c52a4001801e008c004800100b6037402e80a700ce0c244c7800b1d510006060800300ce030402d80cd0922003c01183090012047423d875d000200b4002902b009500b67a1898e8047001c01e802300de266a011c023000e00b401e4005800a21b2016c5d708e20a940334023801e26644cb89a10b563e0400487510dbe008c02d80dd006a2652011c0c10102029a00dca7714a6082c5364015867e10ca004c009132e001c01e85d70012266420d84dd0445002e29c80c100b6033417f80648013002c00480b48017002c00a802d0046002c00a802d0202006c2918afe803714843239045040a26bc17f810f01c6006a011c67313ed002e011800b002a003c2eb8005130223cc220846a8047002c00a8029004614842978a450222411406b400b81820054007800b08ba0c1c01b853b012a01c400f8c1101ba023c0118a9e806f002c00a8037208a19cc58d8521022100de00a82030051002e00a800b004627f2005c0c1002a003c2eb85ab00b60374019845b012e002c23f84650a4626d2019c76d0051002e09880971286014447b86b3061206e40058a72802b003c00a803312fe26b4269883a806700b44f5800f00b600cc01689eb00ee117418380da802b00b44f5800f00b60054019811100ed00ce29085390063021c4f640158572016c7168005002900b6007802f0b36175c0e18031005a1bf2018c6f708ee118c4f4402f84aa01f2014c315017d00061658000804b031c0004021817a000200ec0910001006e29187fa802b00a448a40138056063a008c0b5020a3902007c007007900364fa80078c4200345038523000d0036007852313e200344d0400f88e2024c007800d016a27c42ec8116801f11c404988a9022e019a006c0930186016c12a8127062e002601180a4800f024c4cd89f70ce627aa002c131014e00140498245013a0a745a98077000e003c47a40078a5e06ec6c79050800b024c0008005015604c405380b500ce091407280af19520244003806b20621964373820501d219940f58eb90161001e21b8ca8800b02d40338621015e00dc2eb852f08fd0006006800101aa0ea4000862100a5000600080f109ee00340688093007a001400a8511000e029c076809d0022049c4f780b512fe04142a180088023267c03389750a860a74004c0690d51001e000800d01a200f4002801501e21444003800900aa32d41be8047094a068a004c09d001a034465d81090066018c085400780020034060810d026212040238bf2800b175c04980c101de0014003800913da26744718d22801303c427b852b001201ec4cb40098bae03040778005000e03c427b800d01a2106c01580091ac626540408fa312ea263c03689a080130034068802b012603c427b8127084e1b8c37387090d3610f2003c471001a024c07884f701a203044f489f91332049c295802b000e12e44ef80811301) (ReplayFast.packedGroup 0 0xf000200140038975132e13dc004899d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24142 : (runProg 6 (evenMask 217) (s24142,get4 s24142 0) p24142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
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
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h56 h64 h76 h84 h90 h91 h95 h104 h106 h107 h109 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24142 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4311 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2023 71),(R Z6796 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z190 u84 84),(R Z4749 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),(R Z5397 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2485 104),(R Z6994 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3524⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u126 Z1536 126),(R Z5801 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u56 Z2678 56),Z7212,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3773⟩,⟨⟨Z687,(R (R (R Z5064 u20 20) u84 84) u107 107),Z687,Z687⟩,⟨(R Z1817 u107 107),Z6442,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2951 121),(R (R Z7763 u28 28) u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4431 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R (R Z5198 u90 90) u106 106),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z2145,(R Z6859 u44 44),Z2145,Z2145⟩,Z3322⟩,⟨⟨Z269,(R (R Z4768 u76 76) u90 90),Z269,Z269⟩,⟨Z1210,Z5575,Z1210,Z1210⟩,⟨(R u121 Z2535 121),Z7071,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3593⟩,⟨⟨Z450,(R Z4939 u90 90),Z450,Z450⟩,⟨Z1649,(R Z5871 u117 117),Z1649,Z1649⟩,⟨Z2772,(R Z7288 u44 44),Z2772,Z2772⟩,Z3827⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u104 Z1856 104),(R Z6614 u44 44),(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z3018,Z4119⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4587 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1074 u117 117),(R Z5275 u106 106),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u109 Z2323 109),(R Z6892 u95 95),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3384⟩,⟨⟨(R u7 Z316 7),(R Z4824 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1280 121),(R Z5666 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2602,(R (R Z7128 u28 28) u95 95),Z2602,Z2602⟩,Z3645⟩,⟨⟨(R Z519 u27 27),Z4989,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u65 Z1695 65),(R Z6086 u44 44),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2827 56),(R Z7470 u44 44),(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z3874⟩,⟨⟨Z774,(R (R (R Z5118 u20 20) u84 84) u107 107),Z774,Z774⟩,⟨(R Z1920 u117 117),(R Z6721 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z4162 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4719 u117 117),Z88,Z88⟩,⟨Z1113,(R Z5357 u90 90),Z1113,Z1113⟩,⟨Z2401,Z6920,Z2401,Z2401⟩,Z3455⟩,⟨⟨Z334,(R Z4883 u76 76),Z334,Z334⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5743 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2649,(R Z7169 u44 44),Z2649,Z2649⟩,Z3710⟩,⟨⟨(R u109 Z635 109),Z5036,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1760 u106 106),Z6174,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z7641,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z810 u76 76),(R (R Z5142 u20 20) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1977,Z6753,Z1977,Z1977⟩,(R u126 Z3200 126),(R Z4215 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4383 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z885 u20 20),(R (R Z5176 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 Z2069 104),Z6827,(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R (R Z3260 u95 95) u125 125)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5414 u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2490,Z7039,Z2490,Z2490⟩,Z3534⟩,⟨⟨(R u1 Z398 1),(R (R Z4919 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1557,(R Z5810 u107 107),Z1557,Z1557⟩,⟨Z2700,Z7240,Z2700,Z2700⟩,Z3780⟩,⟨⟨Z693,(R (R (R Z5069 u20 20) u84 84) u117 117),Z693,Z693⟩,⟨Z1828,(R Z6495 u28 28),Z1828,Z1828⟩,⟨(R u121 Z2956 121),(R Z7767 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4463,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z961 91),(R Z5206 u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6867,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3335⟩,⟨⟨Z290,(R (R Z4785 u76 76) u90 90),Z290,Z290⟩,⟨(R (R Z1231 u84 84) u120 120),Z5602,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2548 121),(R Z7078 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3609⟩,⟨⟨Z459,(R Z4946 u90 90),Z459,Z459⟩,⟨(R Z1654 u95 95),Z5970,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u62 Z2781 62),Z7337,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3835⟩,⟨⟨(R u7 Z723 7),(R (R Z5103 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 Z1861 104),(R Z6658 u44 44),(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u57 Z3029 57),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4615 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,Z5292,Z1079,Z1079⟩,⟨(R u109 Z2336 109),(R Z6897 u44 44),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3390⟩,⟨⟨(R u71 Z320 71),(R Z4833 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1369 91),Z5687,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2611,(R Z7134 u28 28),Z2611,Z2611⟩,Z3656⟩,⟨⟨Z548,(R Z5008 u117 117),Z548,Z548⟩,⟨Z1712,Z6110,Z1712,Z1712⟩,⟨Z2869,Z7510,Z2869,Z2869⟩,Z3878⟩,⟨⟨Z782,(R (R (R Z5123 u20 20) u84 84) u117 117),Z782,Z782⟩,⟨(R (R Z1948 u40 40) u46 46),Z6733,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,Z3107,(R (R Z4167 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4731,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1119,(R (R Z5369 u90 90) u117 117),Z1119,Z1119⟩,⟨(R Z2427 u45 45),(R Z6936 u28 28),(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3470⟩,⟨⟨(R u7 Z339 7),(R Z4889 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1470 u30 30),(R (R Z5756 u106 106) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2658,Z7189,Z2658,Z2658⟩,Z3716⟩,⟨⟨Z652,Z5042,Z652,Z652⟩,⟨Z1770,(R Z6218 u44 44),Z1770,Z1770⟩,⟨(R u57 Z2938 57),(R Z7690 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u1 Z821 1),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u7 Z1995 7),Z6758,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3204 126),Z4245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4407 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5182 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R u104 Z2079 104) u120 120),(R (R Z6839 u28 28) u95 95),(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5533 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2498 104),Z7045,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3563⟩,⟨⟨(R u65 Z422 65),Z4925,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1606,Z5842,Z1606,Z1606⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z7253 u28 28) u44 44),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3801⟩,⟨⟨Z701,(R (R (R Z5075 u20 20) u84 84) u90 90),Z701,Z701⟩,⟨Z1846,Z6526,Z1846,Z1846⟩,⟨(R u121 Z2963 121),(R Z7799 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4079⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4551,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,(R Z5231 u117 117),Z1044,Z1044⟩,⟨(R Z2210 u44 44),Z6884,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3352⟩,⟨⟨Z295,(R (R (R Z4795 u76 76) u90 90) u117 117),Z295,Z295⟩,⟨Z1235,Z5632,Z1235,Z1235⟩,⟨Z2579,Z7092,Z2579,Z2579⟩,Z3615⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4951 u90 90),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1658,Z5998,Z1658,Z1658⟩,⟨(R u62 Z2789 62),Z7436,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3860⟩,⟨⟨(R u71 Z740 71),(R (R Z5109 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1868,(R Z6695 u44 44),Z1868,Z1868⟩,(R u121 Z3046 121),(R (R Z4138 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4667,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,Z5312,Z1095,Z1095⟩,⟨(R (R u109 Z2346 109) u125 125),Z6902,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3427⟩,⟨⟨(R u71 Z326 71),(R (R Z4862 u76 76) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1381 91),(R Z5715 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2620,(R Z7148 u44 44),Z2620,Z2620⟩,Z3666⟩,⟨⟨Z599,(R Z5016 u106 106),Z599,Z599⟩,⟨Z1726,Z6126,Z1726,Z1726⟩,⟨(R (R Z2875 u117 117) u120 120),Z7520,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,Z3882⟩,⟨⟨Z798,(R (R (R Z5129 u20 20) u84 84) u107 107),Z798,Z798⟩,⟨(R u104 Z1953 104),Z6741,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3119,(R (R (R Z4175 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4737 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1125,(R (R Z5377 u90 90) u106 106),Z1125,Z1125⟩,⟨(R Z2452 u107 107),Z6957,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3498⟩,⟨⟨(R u71 Z362 71),(R (R Z4900 u76 76) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1490,(R Z5774 u106 106),Z1490,Z1490⟩,⟨Z2663,Z7194,Z2663,Z2663⟩,Z3756⟩,⟨⟨Z663,(R Z5053 u117 117),Z663,Z663⟩,⟨Z1788,(R Z6333 u44 44),Z1788,Z1788⟩,⟨(R u57 Z2942 57),(R Z7714 u44 44),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z3999 u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6773,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u126 Z3208 126),(R (R Z4274 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4415,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R (R (R Z5188 u20 20) u84 84) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2083,(R Z6846 u28 28),Z2083,Z2083⟩,(R u126 Z3306 126)⟩,⟨⟨Z247,(R (R (R Z4763 u20 20) u76 76) u84 84),Z247,Z247⟩,⟨Z1182,(R Z5549 u106 106),Z1182,Z1182⟩,⟨(R u57 Z2509 57),Z7051,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3569⟩,⟨⟨(R u65 Z431 65),Z4932,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5858 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2740,Z7269,Z2740,Z2740⟩,Z3808⟩,⟨⟨Z705,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z705,Z705⟩,⟨(R u104 Z1851 104),(R Z6562 u28 28),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7828 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4575 u106 106) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,(R Z5258 u106 106),Z1054,Z1054⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6888,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3372⟩,⟨⟨(R u7 Z304 7),(R (R Z4816 u76 76) u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5642,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2586,(R Z7114 u44 44),Z2586,Z2586⟩,Z3619⟩,⟨⟨Z493,(R Z4975 u117 117),Z493,Z493⟩,⟨(R u1 Z1672 1),Z6029,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2816 126),(R Z7452 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3864⟩,⟨⟨Z758,(R (R Z5114 u20 20) u84 84),Z758,Z758⟩,⟨Z1894,Z6713,Z1894,Z1894⟩,(R u121 (R u91 Z3059 91) 121),(R (R (R Z4151 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4690,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,(R (R Z5336 u90 90) u117 117),Z1103,Z1103⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6911,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3443⟩,⟨⟨(R u71 Z330 71),(R (R Z4867 u76 76) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5732,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2635,Z7155,Z2635,Z2635⟩,Z3675⟩,⟨⟨Z628,(R Z5023 u107 107),Z628,Z628⟩,⟨Z1750,Z6138,Z1750,Z1750⟩,⟨(R u56 Z2885 56),(R Z7614 u44 44),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z3895 u76 76)⟩,⟨⟨(R Z806 u76 76),(R (R Z5136 u20 20) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u104 Z1962 104),Z6748,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4187 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4744 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1129,(R (R Z5384 u90 90) u107 107),Z1129,Z1129⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6984,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3505⟩,⟨⟨(R u71 Z366 71),(R (R Z4908 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1498 u125 125),(R Z5782 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u56 Z2667 56),Z7200,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3760⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5060 u20 20) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1813 u107 107),Z6370,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2946 57),(R Z7747 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4011 u76 76) u106 106)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2018 71),Z6786,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3230,(R Z4294 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4371,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R (R Z5172 u20 20) u84 84),Z859,Z859⟩,⟨(R u104 Z2057 104),Z6804,(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4750 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R Z5403 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2487,(R Z7018 u44 44),Z2487,Z2487⟩,Z3527⟩,⟨⟨Z387,(R (R Z4914 u20 20) u84 84),Z387,Z387⟩,⟨(R u126 Z1541 126),(R (R Z5803 u107 107) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u56 Z2683 56),Z7219,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3775⟩,⟨⟨Z689,(R (R Z5066 u20 20) u84 84),Z689,Z689⟩,⟨Z1818,Z6486,Z1818,Z1818⟩,⟨(R u121 Z2952 121),(R (R Z7764 u28 28) u44 44),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4434 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R Z5199 u90 90) u107 107),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6860,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3323⟩,⟨⟨Z270,(R Z4770 u76 76),Z270,Z270⟩,⟨Z1222,(R Z5583 u117 117),Z1222,Z1222⟩,⟨(R u121 Z2541 121),(R Z7072 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3594⟩,⟨⟨Z452,(R (R Z4942 u90 90) u106 106),Z452,Z452⟩,⟨Z1650,(R Z5915 u28 28),Z1650,Z1650⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7290,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3829⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u104 Z1857 104),Z6622,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u57 Z3019 57),(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4598 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1075 u117 117),(R Z5276 u106 106),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u109 Z2325 109),Z6893,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3385⟩,⟨⟨(R u7 Z317 7),(R Z4825 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5670 u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2607,(R Z7129 u28 28),Z2607,Z2607⟩,Z3647⟩,⟨⟨(R u91 Z531 91),Z4996,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u65 Z1698 65),Z6094,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2830 56),(R Z7483 u44 44),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3875⟩,⟨⟨Z777,(R (R Z5120 u20 20) u84 84),Z777,Z777⟩,⟨Z1924,(R Z6727 u44 44),Z1924,Z1924⟩,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z4163 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4720 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R Z5361 u90 90),Z1114,Z1114⟩,⟨Z2407,(R Z6922 u28 28),Z2407,Z2407⟩,Z3456⟩,⟨⟨(R u7 Z335 7),(R Z4884 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1447,(R Z5748 u117 117),Z1447,Z1447⟩,⟨Z2652,Z7170,Z2652,Z2652⟩,Z3712⟩,⟨⟨(R u109 Z641 109),Z5037,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1762 u106 106),Z6178,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z7669 u44 44),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩,⟨⟨Z811,(R (R (R Z5144 u20 20) u84 84) u117 117),Z811,Z811⟩,⟨(R u7 Z1990 7),(R Z6754 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3201 126),(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4386 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z887 u20 20),(R (R Z5178 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 Z2074 104),(R Z6829 u28 28),(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R (R Z3261 u95 95) u125 125)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5417 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2491 104),Z7040,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3545⟩,⟨⟨(R u65 Z415 65),(R (R Z4920 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1562,(R Z5816 u107 107),Z1562,Z1562⟩,⟨Z2706,(R Z7244 u44 44),Z2706,Z2706⟩,Z3782⟩,⟨⟨Z695,(R (R Z5071 u20 20) u84 84),Z695,Z695⟩,⟨Z1834,Z6502,Z1834,Z1834⟩,⟨(R u121 Z2957 121),(R Z7768 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4467,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R Z5207 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2202,(R Z6878 u44 44),Z2202,Z2202⟩,Z3337⟩,⟨⟨Z292,(R (R Z4792 u76 76) u90 90),Z292,Z292⟩,⟨(R Z1232 u120 120),Z5606,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2560,Z7079,Z2560,Z2560⟩,Z3610⟩,⟨⟨Z460,(R Z4947 u90 90),Z460,Z460⟩,⟨(R Z1655 u95 95),Z5974,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7355 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3854⟩,⟨⟨(R u7 Z725 7),(R (R Z5104 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 Z1862 104),Z6666,(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u57 Z3030 57),(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4618 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R Z5294 u117 117),Z1082,Z1082⟩,⟨(R (R u109 Z2342 109) u125 125),Z6898,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3422⟩,⟨⟨(R u71 Z321 71),(R Z4836 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1370 91),Z5696,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2612,(R Z7136 u28 28),Z2612,Z2612⟩,Z3661⟩,⟨⟨Z551,Z5010,Z551,Z551⟩,⟨Z1717,Z6111,Z1717,Z1717⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z7512 u28 28),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,Z3879⟩,⟨⟨Z783,(R (R Z5125 u20 20) u84 84),Z783,Z783⟩,⟨(R (R Z1950 u40 40) u46 46),Z6735,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,Z3115,(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1121,(R Z5371 u90 90),Z1121,Z1121⟩,⟨(R u109 Z2430 109),(R Z6942 u44 44),(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3471⟩,⟨⟨(R u7 Z340 7),(R (R Z4890 u76 76) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1471 u30 30),(R (R Z5759 u106 106) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2660,Z7191,Z2660,Z2660⟩,Z3722⟩,⟨⟨Z653,(R Z5043 u117 117),Z653,Z653⟩,⟨Z1771,Z6226,Z1771,Z1771⟩,⟨(R u57 Z2939 57),(R (R Z7693 u28 28) u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z3993 u76 76)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1996 7),(R Z6760 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3205 126),(R Z4258 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4408 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R u104 Z2080 104) u120 120),(R Z6840 u28 28),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5538 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2500 104),Z7046,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3564⟩,⟨⟨(R u65 Z424 65),Z4926,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1614,(R Z5843 u117 117),Z1614,Z1614⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7255 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3803⟩,⟨⟨Z702,(R (R (R Z5076 u20 20) u84 84) u90 90),Z702,Z702⟩,⟨Z1847,(R Z6538 u28 28),Z1847,Z1847⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7813 u44 44),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4554 u106 106) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,Z5245,Z1046,Z1046⟩,⟨(R Z2212 u44 44),Z6885,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3353⟩,⟨⟨Z296,(R (R Z4797 u76 76) u90 90),Z296,Z296⟩,⟨(R u57 Z1242 57),Z5633,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2581,Z7100,Z2581,Z2581⟩,Z3616⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4968,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u1 Z1663 1),Z6002,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2790 62),(R Z7445 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3861⟩,⟨⟨(R u71 Z742 71),(R (R Z5110 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,(R Z6698 u44 44),Z1871,Z1871⟩,(R u121 (R u91 Z3048 91) 121),(R (R Z4142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4671,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1100 u30 30),(R (R Z5330 u90 90) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6904,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3428⟩,⟨⟨(R u71 Z327 71),(R (R Z4863 u76 76) u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1387 91),(R Z5716 u106 106),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2623,Z7149,Z2623,Z2623⟩,Z3670⟩,⟨⟨(R Z621 u45 45),(R (R Z5017 u106 106) u117 117),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1729,Z6127,Z1729,Z1729⟩,⟨(R Z2876 u120 120),(R Z7562 u44 44),(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z3884⟩,⟨⟨Z800,(R (R Z5131 u20 20) u84 84),Z800,Z800⟩,⟨(R u104 Z1954 104),(R Z6744 u44 44),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3120,(R (R Z4182 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4740 u76 76),Z141,Z141⟩,⟨Z1126,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1126,Z1126⟩,⟨Z2454,Z6976,Z2454,Z2454⟩,Z3500⟩,⟨⟨(R u71 Z363 71),(R (R Z4904 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z5775 u106 106) u117 117),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2664,Z7195,Z2664,Z2664⟩,Z3757⟩,⟨⟨(R Z673 u30 30),Z5056,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1790,(R Z6334 u44 44),Z1790,Z1790⟩,⟨(R u57 Z2943 57),(R Z7728 u44 44),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4002 u76 76)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6780,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u126 Z3209 126),(R (R Z4275 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4418,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5189 u20 20) u84 84) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2086 57),(R Z6847 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3318⟩,⟨⟨Z265,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z265,Z265⟩,⟨(R u56 Z1191 56),(R Z5550 u106 106),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2512 57),(R Z7058 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3570⟩,⟨⟨Z436,(R Z4933 u117 117),Z436,Z436⟩,⟨Z1643,(R Z5859 u117 117),Z1643,Z1643⟩,⟨Z2741,Z7270,Z2741,Z2741⟩,Z3809⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1852,(R Z6565 u28 28),Z1852,Z1852⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7832,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4582 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1070,Z5262,Z1070,Z1070⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6889,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3373⟩,⟨⟨(R u7 Z306 7),(R (R Z4817 u76 76) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5643 u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2589,(R Z7118 u28 28),Z2589,Z2589⟩,Z3620⟩,⟨⟨(R Z514 u27 27),Z4977,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u65 Z1689 65),Z6030,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2818 126),(R Z7459 u95 95),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3866⟩,⟨⟨Z770,(R (R Z5115 u20 20) u84 84),Z770,Z770⟩,⟨(R Z1897 u45 45),Z6714,(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z3071,(R (R (R Z4152 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4691,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R Z5346 u90 90),Z1105,Z1105⟩,⟨(R u126 Z2388 126),(R Z6913 u44 44),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3446⟩,⟨⟨(R u71 Z331 71),(R (R Z4869 u76 76) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5736,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2643,Z7160,Z2643,Z2643⟩,Z3677⟩,⟨⟨(R u109 Z629 109),(R Z5024 u107 107),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1754,(R Z6154 u44 44),Z1754,Z1754⟩,⟨(R u56 Z2891 56),(R Z7627 u44 44),(R u56 Z2891 56),(R u56 Z2891 56)⟩,(R Z3973 u76 76)⟩,⟨⟨(R Z807 u76 76),(R (R Z5137 u20 20) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u104 Z1963 104),Z6749,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4745 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1135 7),(R (R Z5385 u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),(R Z6988 u44 44),(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,Z3519⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4909 u20 20) u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z5785 u106 106) u117 117),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u56 Z2671 56),(R Z7205 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3762⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5061 u20 20) u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1814,(R Z6386 u44 44),Z1814,Z1814⟩,⟨(R u57 Z2947 57),(R (R Z7750 u28 28) u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2019 71),(R Z6789 u44 44),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3231,(R Z4306 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4379,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R (R Z5173 u20 20) u84 84),Z864,Z864⟩,⟨(R u104 Z2061 104),(R Z6814 u44 44),(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R Z3258 u125 125)⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4751 u20 20) u76 76) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R Z5406 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2488 104),(R Z7032 u44 44),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3530⟩,⟨⟨(R u1 Z389 1),(R (R Z4915 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1542 126),(R Z5805 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2694,(R Z7223 u44 44),Z2694,Z2694⟩,Z3776⟩,⟨⟨Z690,(R (R Z5067 u20 20) u84 84),Z690,Z690⟩,⟨Z1821,(R Z6493 u28 28),Z1821,Z1821⟩,⟨(R u121 Z2953 121),(R (R Z7765 u28 28) u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4051 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4435 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z954 91),(R Z5203 u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6861,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3325⟩,⟨⟨Z287,(R (R Z4774 u76 76) u106 106),Z287,Z287⟩,⟨(R Z1229 u84 84),Z5586,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2542 121),Z7074,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3595⟩,⟨⟨Z453,(R (R Z4943 u90 90) u107 107),Z453,Z453⟩,⟨Z1652,Z5958,Z1652,Z1652⟩,⟨(R u62 Z2777 62),(R Z7297 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3830⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1858,(R Z6638 u44 44),Z1858,Z1858⟩,(R u57 Z3020 57),(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4607 u107 107) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R (R Z5281 u107 107) u117 117),Z1076,Z1076⟩,⟨(R u109 Z2328 109),Z6894,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3386⟩,⟨⟨(R u71 Z318 71),(R (R Z4828 u76 76) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5674 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2608,(R Z7130 u28 28),Z2608,Z2608⟩,Z3649⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5003 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1700 65),Z6095,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2832 56),Z7488,(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3876⟩,⟨⟨Z779,(R (R Z5121 u20 20) u84 84),Z779,Z779⟩,⟨Z1931,Z6729,Z1931,Z1931⟩,Z3105,(R (R Z4165 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4729,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1115,(R (R Z5364 u90 90) u107 107),Z1115,Z1115⟩,⟨(R Z2425 u45 45),(R Z6923 u95 95),(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3458⟩,⟨⟨(R u7 Z336 7),(R Z4887 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1461,(R Z5749 u117 117),Z1461,Z1461⟩,⟨Z2655,Z7180,Z2655,Z2655⟩,Z3713⟩,⟨⟨(R u109 Z644 109),(R Z5038 u117 117),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1763 u106 106),(R Z6194 u28 28),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 Z2933 57),(R Z7683 u44 44),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩,⟨⟨(R u1 Z814 1),(R (R Z5146 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1992 7),Z6756,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3202 126),Z4228⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4387 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,(R (R (R Z5179 u20 20) u84 84) u117 117),Z897,Z897⟩,⟨(R (R u104 Z2077 104) u120 120),(R Z6835 u44 44),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,(R (R Z3263 u95 95) u125 125)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),Z5519,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2495 104),Z7042,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3546⟩,⟨⟨(R u65 Z418 65),(R Z4921 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1574 u27 27),Z5838,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2713 u120 120),(R Z7249 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3784⟩,⟨⟨Z699,(R (R Z5072 u20 20) u84 84),Z699,Z699⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6518 u44 44),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u121 Z2961 121),(R Z7773 u95 95),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4067⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4518 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R Z5225 u106 106),Z1023,Z1023⟩,⟨Z2204,(R Z6879 u44 44),Z2204,Z2204⟩,Z3341⟩,⟨⟨Z293,(R (R Z4793 u76 76) u90 90),Z293,Z293⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5613 u106 106) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2570,Z7080,Z2570,Z2570⟩,Z3611⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4948 u90 90) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1656 u95 95),(R Z5990 u28 28),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7401 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3858⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u104 Z1863 104),(R Z6690 u44 44),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u57 Z3032 57),(R (R Z4135 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4619 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R Z5299 u117 117),Z1088,Z1088⟩,⟨(R (R u109 Z2344 109) u125 125),Z6899,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3424⟩,⟨⟨(R u71 Z322 71),(R Z4843 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1375 91),(R Z5711 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2613,(R Z7138 u95 95),Z2613,Z2613⟩,Z3663⟩,⟨⟨Z557,(R (R Z5012 u106 106) u107 107),Z557,Z557⟩,⟨Z1723,Z6114,Z1723,Z1723⟩,⟨(R (R Z2873 u117 117) u120 120),Z7514,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,Z3880⟩,⟨⟨Z787,(R (R Z5127 u20 20) u84 84),Z787,Z787⟩,⟨(R u104 Z1951 104),(R Z6738 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3117,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4734 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1123,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1123,Z1123⟩,⟨(R u109 Z2441 109),Z6945,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3472⟩,⟨⟨(R u7 Z342 7),(R Z4893 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1472 u30 30),(R (R Z5770 u106 106) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2661,(R Z7192 u28 28),Z2661,Z2661⟩,Z3752⟩,⟨⟨Z654,(R Z5047 u117 117),Z654,Z654⟩,⟨Z1773,Z6294,Z1773,Z1773⟩,⟨(R u57 Z2940 57),(R Z7695 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z3994 u76 76)⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5151 u20 20) u84 84) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1997 7),Z6761,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3206 126),(R Z4259 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4413,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R (R Z5185 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z6841 u28 28),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5542 u106 106) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2503,(R Z7049 u44 44),Z2503,Z2503⟩,Z3566⟩,⟨⟨(R u65 Z427 65),(R Z4927 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5846,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7258 u95 95),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3805⟩,⟨⟨Z703,(R (R (R Z5077 u20 20) u84 84) u90 90),Z703,Z703⟩,⟨(R u104 Z1849 104),(R (R Z6554 u28 28) u44 44),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7819 u44 44),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨Z35,(R Z4567 u106 106),Z35,Z35⟩,⟨Z1049,Z5252,Z1049,Z1049⟩,⟨Z2285,Z6886,Z2285,Z2285⟩,Z3355⟩,⟨⟨Z297,(R (R Z4798 u76 76) u90 90),Z297,Z297⟩,⟨(R u57 Z1244 57),Z5636,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2582,(R Z7103 u44 44),Z2582,Z2582⟩,Z3617⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4969 u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u1 Z1666 1),(R Z6014 u44 44),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2792 62),(R Z7446 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3862⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1874,Z6702,Z1874,Z1874⟩,(R u121 Z3055 121),(R (R Z4147 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4679 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1101 u30 30),(R (R Z5331 u90 90) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6906,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3430⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4864 u76 76) u106 106) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z5721 u107 107) u117 117),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2632,Z7152,Z2632,Z2632⟩,Z3671⟩,⟨⟨(R Z625 u45 45),(R Z5019 u106 106),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1741,(R Z6130 u28 28),Z1741,Z1741⟩,⟨(R u56 Z2879 56),(R Z7608 u44 44),(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3885⟩,⟨⟨Z804,(R (R Z5132 u20 20) u84 84),Z804,Z804⟩,⟨Z1957,Z6745,Z1957,Z1957⟩,Z3121,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4741 u76 76) u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1127,(R (R Z5380 u90 90) u106 106),Z1127,Z1127⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z6978 u44 44),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,Z3501⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5777 u106 106),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2665,(R Z7198 u44 44),Z2665,Z2665⟩,Z3758⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5057 u20 20) u84 84) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1791,Z6342,Z1791,Z1791⟩,⟨(R u57 Z2944 57),(R (R Z7744 u28 28) u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4007 u76 76)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6783 u28 28),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u126 (R Z3210 u125 125) 126),(R (R Z4278 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4419,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z5192 u20 20) u84 84),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z6852 u44 44) u95 95),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3319⟩,⟨⟨Z267,(R (R (R Z4766 u20 20) u76 76) u84 84),Z267,Z267⟩,⟨(R u56 Z1197 56),(R Z5557 u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2518 57),Z7061,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3589⟩,⟨⟨Z440,Z4935,Z440,Z440⟩,⟨Z1644,(R Z5864 u117 117),Z1644,Z1644⟩,⟨Z2743,(R Z7274 u44 44),Z2743,Z2743⟩,Z3823⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1854,(R Z6594 u95 95),Z1854,Z1854⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7850 u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4115⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4583 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),(R Z5264 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6890,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3375⟩,⟨⟨(R u7 Z314 7),(R Z4820 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5652,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2598,Z7121,Z2598,Z2598⟩,Z3642⟩,⟨⟨Z515,(R Z4982 u107 107),Z515,Z515⟩,⟨(R u65 Z1692 65),Z6031,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,Z7465,Z2825,Z2825⟩,Z3868⟩,⟨⟨Z771,(R (R Z5116 u20 20) u84 84),Z771,Z771⟩,⟨(R u109 Z1899 109),Z6715,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R (R Z3092 u44 44) u64 64),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4702,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1106,(R Z5350 u90 90),Z1106,Z1106⟩,⟨(R u126 Z2390 126),Z6914,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3451⟩,⟨⟨(R u71 Z332 71),(R (R Z4870 u76 76) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5739 u117 117),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2645,(R Z7167 u44 44),Z2645,Z2645⟩,Z3707⟩,⟨⟨Z631,(R (R Z5025 u107 107) u117 117),Z631,Z631⟩,⟨Z1757,(R Z6155 u44 44),Z1757,Z1757⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z7628 u44 44),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,(R Z3974 u76 76)⟩,⟨⟨Z808,(R (R (R Z5138 u20 20) u84 84) u106 106),Z808,Z808⟩,⟨(R u104 Z1966 104),Z6750,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u62 Z3181 62),Z4199⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4746 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R (R Z5388 u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z6990,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,Z3521⟩,⟨⟨(R u71 Z368 71),(R (R Z4910 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u126 Z1530 126),(R Z5788 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u56 Z2672 56),Z7207,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3763⟩,⟨⟨Z684,(R (R Z5062 u20 20) u84 84),Z684,Z684⟩,⟨(R Z1815 u107 107),Z6394,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2948 57),(R Z7751 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4026 u76 76)⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2021 71),Z6790,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3232 u64 64),(R Z4307 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4382 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,(R (R (R Z5174 u20 20) u84 84) u117 117),Z882,Z882⟩,⟨(R u104 Z2067 104),(R Z6825 u44 44),(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R (R Z3259 u95 95) u125 125)⟩,⟨⟨Z194,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),Z194,Z194⟩,⟨(R u7 Z1146 7),(R Z5407 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2489 104),Z7038,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3531⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1546 126),(R Z5806 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2695,Z7224,Z2695,Z2695⟩,Z3778⟩,⟨⟨Z692,(R (R Z5068 u20 20) u84 84),Z692,Z692⟩,⟨Z1822,(R Z6494 u28 28),Z1822,Z1822⟩,⟨(R u121 Z2955 121),(R Z7766 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4455 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z958 91),(R (R Z5204 u90 90) u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2161 u46 46),(R Z6865 u44 44),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3326⟩,⟨⟨Z288,(R (R Z4780 u76 76) u117 117),Z288,Z288⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5598 u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2547 121),Z7075,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3596⟩,⟨⟨Z456,(R Z4945 u90 90),Z456,Z456⟩,⟨(R Z1653 u95 95),Z5962,(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R u62 Z2780 62),(R Z7303 u44 44),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3833⟩,⟨⟨(R u7 Z722 7),(R (R Z5102 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1859,Z6646,Z1859,Z1859⟩,(R u57 Z3021 57),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4614 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R Z5283 u107 107),Z1077,Z1077⟩,⟨(R u109 Z2334 109),Z6895,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3388⟩,⟨⟨(R u71 Z319 71),(R (R Z4829 u76 76) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5678 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2610,(R (R Z7133 u28 28) u44 44),Z2610,Z2610⟩,Z3651⟩,⟨⟨Z547,Z5006,Z547,Z547⟩,⟨(R u65 Z1701 65),Z6102,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2868,(R Z7508 u44 44),Z2868,Z2868⟩,Z3877⟩,⟨⟨Z780,(R (R Z5122 u20 20) u84 84),Z780,Z780⟩,⟨(R (R Z1945 u40 40) u46 46),Z6731,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,Z3106,(R (R Z4166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4730,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,(R Z5367 u90 90),Z1118,Z1118⟩,⟨Z2426,(R Z6928 u44 44),Z2426,Z2426⟩,Z3469⟩,⟨⟨(R u7 Z337 7),(R Z4888 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1469 u30 30),(R (R Z5755 u106 106) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2657,Z7188,Z2657,Z2657⟩,Z3715⟩,⟨⟨Z646,Z5040,Z646,Z646⟩,⟨(R Z1764 u106 106),Z6202,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 Z2935 57),(R Z7689 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z3983 u76 76)⟩,⟨⟨(R u1 Z817 1),(R (R Z5147 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1993 7),Z6757,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3203 126),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4394,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,(R (R Z5181 u20 20) u84 84),Z909,Z909⟩,⟨(R u104 Z2078 104),Z6837,(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5532 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2497 104),(R Z7043 u28 28),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3550⟩,⟨⟨(R u65 Z421 65),Z4923,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1578 u27 27),(R Z5839 u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7250 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3786⟩,⟨⟨Z700,(R (R (R Z5074 u20 20) u84 84) u90 90),Z700,Z700⟩,⟨(R u104 Z1845 104),(R Z6519 u44 44),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2962 121),(R (R Z7778 u44 44) u95 95),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4539 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R Z5226 u107 107),Z1032,Z1032⟩,⟨Z2207,Z6881,Z2207,Z2207⟩,Z3351⟩,⟨⟨Z294,(R (R Z4794 u76 76) u90 90),Z294,Z294⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5616 u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2576,(R Z7085 u28 28),Z2576,Z2576⟩,Z3613⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4950 u90 90),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1657 u95 95),(R Z5991 u28 28),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7415,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3859⟩,⟨⟨(R u71 Z736 71),(R (R Z5108 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1864,(R Z6694 u44 44),Z1864,Z1864⟩,(R u121 Z3045 121),(R (R Z4136 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4659 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1092,(R Z5308 u117 117),Z1092,Z1092⟩,⟨(R (R u109 Z2345 109) u125 125),Z6900,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3425⟩,⟨⟨(R u71 Z325 71),(R (R Z4861 u76 76) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1376 91),(R (R Z5713 u106 106) u117 117),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2619,(R Z7143 u95 95),Z2619,Z2619⟩,Z3665⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5015 u106 106),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1724,Z6118,Z1724,Z1724⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7518 u44 44),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z3881⟩,⟨⟨Z794,(R (R (R Z5128 u20 20) u84 84) u106 106),Z794,Z794⟩,⟨(R u104 Z1952 104),Z6740,(R u104 Z1952 104),(R u104 Z1952 104)⟩,Z3118,(R (R (R Z4174 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4735 u76 76) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1124,(R (R Z5376 u90 90) u106 106),Z1124,Z1124⟩,⟨(R u109 Z2443 109),(R Z6955 u44 44),(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3489⟩,⟨⟨(R u71 Z361 71),(R (R Z4894 u76 76) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1481,(R Z5772 u106 106),Z1481,Z1481⟩,⟨Z2662,(R Z7193 u95 95),Z2662,Z2662⟩,Z3754⟩,⟨⟨Z657,(R Z5052 u117 117),Z657,Z657⟩,⟨Z1787,(R Z6310 u28 28),Z1787,Z1787⟩,⟨(R u57 Z2941 57),(R Z7696 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z3995 u76 76)⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6762,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u126 Z3207 126),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4414,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5186 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R u104 Z2082 104) u120 120),(R (R Z6844 u28 28) u44 44),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5547 u106 106) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2507,Z7050,Z2507,Z2507⟩,Z3568⟩,⟨⟨(R u65 Z428 65),(R Z4928 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5856,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2735,(R Z7268 u44 44),Z2735,Z2735⟩,Z3806⟩,⟨⟨Z704,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z704,Z704⟩,⟨(R u104 Z1850 104),(R (R Z6555 u28 28) u44 44),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7827 u44 44),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4570 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1051,(R Z5254 u117 117),Z1051,Z1051⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6887,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3357⟩,⟨⟨Z298,(R Z4815 u76 76),Z298,Z298⟩,⟨(R u57 Z1245 57),Z5638,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2585,(R Z7108 u28 28),Z2585,Z2585⟩,Z3618⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4970 u107 107),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u1 Z1669 1),Z6022,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u126 Z2815 126),(R Z7451 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3863⟩,⟨⟨(R u71 Z749 71),(R (R Z5113 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1893 u45 45),Z6710,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u121 (R u91 Z3057 91) 121),(R (R (R Z4150 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4687,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1102 u30 30),(R Z5335 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6909,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3433⟩,⟨⟨(R u71 Z329 71),(R (R Z4866 u76 76) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5723 u107 107),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2634,(R Z7154 u44 44),Z2634,Z2634⟩,Z3672⟩,⟨⟨Z626,(R Z5020 u106 106),Z626,Z626⟩,⟨Z1744,(R Z6131 u28 28),Z1744,Z1744⟩,⟨(R u56 Z2882 56),Z7609,(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3886⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5134 u20 20) u84 84) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u104 Z1961 104),Z6746,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4186 u20 20) u84 84)⟩⟩,⟨⟨⟨Z163,(R (R Z4742 u76 76) u107 107),Z163,Z163⟩,⟨Z1128,(R (R Z5381 u90 90) u106 106),Z1128,Z1128⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6980,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3503⟩,⟨⟨(R u71 Z365 71),(R (R Z4907 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z5779 u106 106) u117 117),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2666,Z7199,Z2666,Z2666⟩,Z3759⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5059 u20 20) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1797,(R Z6362 u28 28),Z1797,Z1797⟩,⟨(R u57 Z2945 57),(R Z7745 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2016 71),Z6785,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3211,(R (R Z4279 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4427,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R Z5197 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6854 u95 95),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3321⟩,⟨⟨Z268,(R (R (R Z4767 u20 20) u76 76) u84 84),Z268,Z268⟩,⟨(R Z1203 u20 20),(R Z5573 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2530,(R Z7064 u44 44),Z2530,Z2530⟩,Z3591⟩,⟨⟨Z446,(R Z4938 u90 90),Z446,Z446⟩,⟨Z1646,Z5868,Z1646,Z1646⟩,⟨Z2744,(R Z7287 u44 44),Z2744,Z2744⟩,Z3826⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u104 Z1855 104),Z6602,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u126 (R u121 Z2996 121) 126),Z4118⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4586 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1073 u117 117),(R (R Z5273 u106 106) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6891 u28 28),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3382⟩,⟨⟨(R u7 Z315 7),(R (R Z4822 u76 76) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1279 121),Z5661,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2599,(R Z7124 u44 44),Z2599,Z2599⟩,Z3644⟩,⟨⟨(R Z518 u27 27),Z4986,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u65 Z1694 65),(R Z6062 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2826 56),Z7466,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3873⟩,⟨⟨Z773,(R (R (R Z5117 u20 20) u84 84) u106 106),Z773,Z773⟩,⟨(R u109 Z1902 109),Z6719,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R (R Z3093 u28 28) u64 64),(R (R (R Z4156 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨Z87,(R Z4715 u117 117),Z87,Z87⟩,⟨Z1108,(R Z5351 u90 90),Z1108,Z1108⟩,⟨(R u126 Z2394 126),Z6915,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3454⟩,⟨⟨(R u71 Z333 71),(R (R Z4875 u76 76) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1427 91),Z5741,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2646,(R Z7168 u44 44),Z2646,Z2646⟩,Z3708⟩,⟨⟨(R u109 Z632 109),(R Z5027 u107 107),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1759 u106 106),Z6162,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7639 u44 44),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R Z3975 u76 76)⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5139 u20 20) u84 84) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1975,Z6751,Z1975,Z1975⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z4203⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4747 u76 76) u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1139 7),(R (R Z5389 u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2482 104),(R Z6993 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3522⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u126 Z1535 126),(R (R Z5798 u107 107) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u56 Z2677 56),(R Z7211 u44 44),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3764⟩,⟨⟨Z686,(R (R (R Z5063 u20 20) u84 84) u106 106),Z686,Z686⟩,⟨(R Z1816 u107 107),(R Z6434 u44 44),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2949 121),(R Z7753 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4030 u76 76)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2022 71),Z6791,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3233 u64 64),(R Z4310 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24142 ok24142)
