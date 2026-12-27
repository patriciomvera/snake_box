import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s36359 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348770959412) (lf 972881979022753824) (lf 90117)) (node (lf 30239724216359) (lf 119852807929896) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979623499) (lf 109958277005384) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056371) (lf 138002266783818) (lf 2056371) (lf 2056371))) (node (node (lf 900799099506311300) (lf 112159514853452) (lf 1071975470382039128) (lf 900799099506311300)) (node (lf 105564995944592) (lf 837769590141796404) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085573325) (lf 1026943867054456918) (lf 123709085573325) (lf 123709085573325)) (node (lf 3383707) (lf 6272586614173472079880) (lf 3383707) (lf 3383707))) (node (node (lf 10403111059) (lf 1035913683047612444) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 8486367065097252634678) (lf 1564735) (lf 1564735)) (node (lf 794701) (lf 138000521592844) (lf 794701) (lf 794701)) (node (lf 3277119) (lf 7674755336560062316552) (lf 3277119) (lf 3277119))) (node (node (lf 103914386137229) (lf 1035913683316555804) (lf 103914386137229) (lf 103914386137229)) (node (lf 112713432342661) (lf 1008908577555513402) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108016365720846502) (lf 138001460477984) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 837755301926486044) (lf 855766396733489174) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1335431) (lf 100064887128118) (lf 1071953479344177188) (lf 1335431)) (node (lf 2751782921) (lf 1117018059967332392) (lf 2751782921) (lf 2751782921)) (node (lf 5436448843) (lf 9150611991234194735176) (lf 5436448843) (lf 5436448843)) (node (lf 16712130743) (lf 1130534361507938372) (lf 16712130743) (lf 16712130743))) (node (node (lf 95118293082253) (lf 126452897726548) (lf 1071978769453793374) (lf 95118293082253)) (node (lf 1387137825643986964) (lf 105560230330420) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569923) (lf 9150621008329054142554) (lf 14698569923) (lf 14698569923)) (node (lf 3293455) (lf 7010501413119470108680) (lf 3293455) (lf 3293455))) (node (node (lf 819742003734659206) (lf 7527091322972686172188) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 864796144299327646) (lf 9150503894947532996662) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123160269275294) (lf 134701986775060) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195211) (lf 765688905285763084) (lf 3195211) (lf 3195211))) (node (node (lf 6375858207) (lf 136347495333928) (lf 6375858207) (lf 6375858207)) (node (lf 113812943986883) (lf 9150593969139103825978) (lf 113812943986883) (lf 113812943986883)) (node (lf 827433) (lf 1103490771363348516) (lf 827433) (lf 827433)) (node (lf 100064886702120) (lf 7305766419586253045782) (lf 100064886702120) (lf 100064886702120)))) (node (node (node (lf 4630618117) (lf 1035930177937129530) (lf 7453340380972290916390) (lf 4630618117)) (node (lf 24741897609229) (lf 8043645201829859950636) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027697804) (lf 1008918473831350348) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056381) (lf 5460866824533992112136) (lf 2056381) (lf 2056381))) (node (node (lf 1187979) (lf 1026940571136852058) (lf 8191291226307494019142) (lf 1187979)) (node (lf 9076653869361651925158) (lf 126450682986548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 1130488177992351752) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244321) (lf 7305676339897124077576) (lf 3244321) (lf 3244321))) (node (node (lf 118759605043336) (lf 8486367050803601473564) (lf 118759605043336) (lf 118759605043336)) (node (lf 141300197695665) (lf 9150566945342316298294) (lf 141300197695665) (lf 141300197695665)) (node (lf 123709958062288) (lf 138000521674774) (lf 123709958062288) (lf 123709958062288)) (node (lf 3457387) (lf 7674755338759085572108) (lf 3457387) (lf 3457387))) (node (node (lf 2886000675) (lf 1008908577555300392) (lf 2886000675) (lf 2886000675)) (node (lf 5973286983) (lf 9150503900445091135552) (lf 5973286983) (lf 5973286983)) (node (lf 1957999) (lf 1130525563401519142) (lf 1957999) (lf 1957999)) (node (lf 126452897726504) (lf 972862187813208090) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 188423) (lf 1116998269764829248) (lf 7969885246033140170794) (lf 188423)) (node (lf 130304007577741) (lf 1116987273641623596) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989007) (lf 119853881704532) (lf 14966989007) (lf 14966989007)) (node (lf 17248821441) (lf 7231790284410349322248) (lf 17248821441) (lf 17248821441))) (node (node (lf 5436088337) (lf 125353654567012) (lf 5436088337) (lf 5436088337)) (node (lf 1414162721943142426) (lf 1117019159478976564) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6376087579) (lf 1103492968507588616) (lf 6376087579) (lf 6376087579)) (node (lf 3522861) (lf 999900281473581064) (lf 3522861) (lf 3522861))) (node (node (lf 120409073885339) (lf 1026906483659014172) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161600707) (lf 9150449853951027707962) (lf 14161600707) (lf 14161600707)) (node (lf 125909316706469) (lf 1130507970409906202) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539321) (lf 7305658332095684329492) (lf 3539321) (lf 3539321))) (node (node (lf 29140078370853) (lf 1026930672914726952) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614601) (lf 8486529200181396406336) (lf 114912455614601) (lf 114912455614601)) (node (lf 909393) (lf 138001461411902) (lf 909393) (lf 909393)) (node (lf 1116987274648551468) (lf 7305793443383040573466) (lf 1116987274648551468) (lf 1116987274648551468))))) (node (node (node (node (lf 286731) (lf 918834388870463542) (lf 999907975236206624) (lf 286731)) (node (lf 88859811084653856798556166) (lf 7114244136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385855918090) (lf 1026930672914841672) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9224480056518695862450) (lf 138004682702958) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 352267) (lf 1026932874287022156) (lf 999903583229689918) (lf 352267)) (node (lf 12886352016) (lf 1008906378532012084) (lf 12886352016) (lf 12886352016)) (node (lf 123709085556881) (lf 1035953265466703958) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260681) (lf 8781343808202534502408) (lf 3260681) (lf 3260681))) (node (node (lf 1220629) (lf 8264916049926136627228) (lf 1220629) (lf 1220629)) (node (lf 4362592315) (lf 900819986669961270) (lf 4362592315) (lf 4362592315)) (node (lf 630813) (lf 1103490769752735756) (lf 630813) (lf 630813)) (node (lf 3408193) (lf 8191327221019652587528) (lf 3408193) (lf 3408193))) (node (node (lf 846763051944411276) (lf 1008900880973791272) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8412634141899923931268) (lf 1116994970223018042) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 138002265882656) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 85770967367708) (lf 792724803948953622) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 1597579) (lf 900822189115768890) (lf 8191327236412815376420) (lf 1597579)) (node (lf 58827831877675) (lf 94563637559340) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436448781) (lf 981896874993287244) (lf 5436448781) (lf 5436448781)) (node (lf 8121147481) (lf 1130522267014070342) (lf 8121147481) (lf 8121147481))) (node (node (lf 112710479093893) (lf 119855827861590) (lf 7674755366246876266558) (lf 112710479093893)) (node (lf 34638307581975) (lf 981894675969933364) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973385237) (lf 9150612004428334268512) (lf 5973385237) (lf 5973385237)) (node (lf 3211543) (lf 828753600028393480) (lf 3211543) (lf 3211543))) (node (node (lf 12416376969) (lf 8486322014807327686684) (lf 12416376969) (lf 12416376969)) (node (lf 105015844192414) (lf 1035927976699134006) (lf 105015844192414) (lf 105015844192414)) (node (lf 6510338129) (lf 1130512368053829652) (lf 6510338129) (lf 6510338129)) (node (lf 3178833) (lf 792727002301153292) (lf 3178833) (lf 3178833))) (node (node (lf 12819095703) (lf 918834384642424872) (lf 12819095703) (lf 12819095703)) (node (lf 8486430125394151096454) (lf 1116994970223198266) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 598057) (lf 1130525563267301412) (lf 598057) (lf 598057)) (node (lf 109960491499560) (lf 7674737329858134196246) (lf 109960491499560) (lf 109960491499560)))) (node (node (node (lf 9463472261) (lf 102263910383674) (lf 7674737338654227218470) (lf 9463472261)) (node (lf 164929764360204) (lf 900814489246040108) (lf 164929764360204) (lf 164929764360204)) (node (lf 5436465227) (lf 1035940071595622476) (lf 5436465227) (lf 5436465227)) (node (lf 2007277) (lf 6272523563778688778248) (lf 2007277) (lf 2007277))) (node (node (lf 1302667) (lf 119855827992666) (lf 1302667) (lf 1302667)) (node (lf 9076653868811560468630) (lf 126450683002932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 1130494775062216712) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162407) (lf 855780695350951944) (lf 3162407) (lf 3162407))) (node (node (lf 50031738724379) (lf 900805693153017884) (lf 50031738724379) (lf 50031738724379)) (node (lf 1153027620231151792) (lf 8486529194683838267446) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6913040483) (lf 1130511268676403222) (lf 6913040483) (lf 6913040483)) (node (lf 3408241) (lf 792716007721582612) (lf 3408241) (lf 3408241))) (node (node (lf 11476967587) (lf 900825483422728232) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 1035933474257272896) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960495) (lf 138001058709546) (lf 7449960495) (lf 7449960495)) (node (lf 136348770959400) (lf 7010510430214329516058) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 1237127) (lf 109956934729735) (lf 130854233178222) (lf 1237127)) (node (lf 8707709976289488486564) (lf 1116987273641639980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714443) (lf 123152416637012) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 8191020976244990836744) (lf 3195139) (lf 3195139))) (node (node (lf 11879456905) (lf 1117019160754192486) (lf 11879456905) (lf 11879456905)) (node (lf 102816351084699) (lf 837769591886659638) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 1130522262853320712) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473717) (lf 8191210127429340741640) (lf 3473717) (lf 3473717))) (node (node (lf 8043618171440365453450) (lf 1008892084881113116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8338874188302428700867) (lf 8043681238323460374586) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099004218327990436) (lf 1130514567479771162) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359103) (lf 7305793440084505690132) (lf 3359103) (lf 3359103))) (node (node (lf 55528894341157) (lf 112155958018088) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502109321) (lf 1116998268758081600) (lf 119310502109321) (lf 119310502109321)) (node (lf 1666396739890462770) (lf 134703731834954) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 109960223064116) (lf 7674755346455666966554) (lf 109960223064116) (lf 109960223064116))))) (node (node (node (node (lf 77978150488493595035746308) (lf 981884783653765174) (lf 828753601907441700) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 1035947767908483112) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416439491) (lf 8412697192288196706376) (lf 120410416439491) (lf 120410416439491)) (node (lf 991351) (lf 1130517868430622782) (lf 991351) (lf 991351))) (node (node (lf 1400971) (lf 1117004867103031372) (lf 999906881764573252) (lf 1400971)) (node (lf 3959873587) (lf 102260219002932) (lf 3959873587) (lf 3959873587)) (node (lf 941365585509941392) (lf 136347495776342) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3244301) (lf 882780298318970888) (lf 3244301) (lf 3244301))) (node (node (lf 85771907383428) (lf 85767544537116) (lf 85771907383428) (lf 85771907383428)) (node (lf 4228341807) (lf 8486403093894271664182) (lf 4228341807) (lf 4228341807)) (node (lf 6510338135) (lf 1130525561656688652) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 7305577262904345001996) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 105557411659816) (lf 2214846487) (lf 2214846487)) (node (lf 47833655337027) (lf 102261695627322) (lf 47833655337027) (lf 47833655337027)) (node (lf 6913040425) (lf 138004682096672) (lf 6913040425) (lf 6913040425)) (node (lf 1035913685262712860) (lf 7305676347593705472022) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 7158066364012550996100) (lf 102263641784378) (lf 8191120071929467584550) (lf 7158066364012550996100)) (node (lf 90068884532267570048622602) (lf 8043600165833586163756) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886871749) (lf 112157300260940) (lf 130305886871749) (lf 130305886871749)) (node (lf 1153058410315284664) (lf 1130522267282505802) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7526974222789667537028) (lf 123154631229526) (lf 8781650082664010203198) (lf 7526974222789667537028)) (node (lf 101717107957911) (lf 1117002666804314164) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775721031) (lf 9150621013826612281444) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326231) (lf 7453232278088559411208) (lf 3326231) (lf 3326231))) (node (node (lf 14563844233) (lf 837755298235498524) (lf 14563844233) (lf 14563844233)) (node (lf 175926223028256) (lf 1008906378532274230) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510288977) (lf 1130534358286712852) (lf 6510288977) (lf 6510288977)) (node (lf 3318163) (lf 972874285931233292) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293661) (lf 1026920777309929512) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646665) (lf 8412616123096857378880) (lf 1646665) (lf 1646665)) (node (lf 1630363545429098570) (lf 138000521805862) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 9328820264) (lf 8191264178321450680342) (lf 9328820264) (lf 9328820264)))) (node (node (node (lf 10000375941) (lf 105562176651328) (lf 7969930279830390702118) (lf 10000375941)) (node (lf 130304007577771) (lf 8265060173910305767468) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302214727) (lf 123151745466452) (lf 5302214727) (lf 5302214727)) (node (lf 7449862207) (lf 7305541231908302716936) (lf 7449862207) (lf 7449862207))) (node (node (lf 1695903) (lf 1026943869671735392) (lf 1695903) (lf 1695903)) (node (lf 16711688377) (lf 119853881704500) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930377) (lf 134702523547656) (lf 136904298930377) (lf 136904298930377)) (node (lf 3309863) (lf 936845488643768328) (lf 3309863) (lf 3309863))) (node (node (lf 85231410240267290920763402) (lf 918820091528314908) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 9150620988537844842550) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 1130525562327777302) (lf 15369789635) (lf 15369789635)) (node (lf 3391859) (lf 6125012668180596998164) (lf 3391859) (lf 3391859))) (node (node (lf 12013854883) (lf 1026926274868150312) (lf 12013854883) (lf 12013854883)) (node (lf 5973352521) (lf 1035933474257289280) (lf 5973352521) (lf 5973352521)) (node (lf 7449960527) (lf 1130514568553513002) (lf 7449960527) (lf 7449960527)) (node (lf 900814492534374444) (lf 7305676349792728727578) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 40134925950981) (lf 981894678989979720) (lf 936857585956028486) (lf 40134925950981)) (node (lf 8707709976289488437388) (lf 9150566939844758159404) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125297862) (lf 1117018059967332436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3285391) (lf 7231799291609604079624) (lf 3285391) (lf 3285391))) (node (node (lf 1543675923) (lf 864776894657396764) (lf 1543675923) (lf 1543675923)) (node (lf 9224218816401005428890) (lf 8486340043499488362550) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126021967331803290) (lf 1130485979237498892) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3424567) (lf 7674728314962298044424) (lf 3424567) (lf 3424567))) (node (node (lf 18143888236557) (lf 8486484144393913319452) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505183301) (lf 9150485882748046737466) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449927751) (lf 1130534358689366042) (lf 7449927751) (lf 7449927751)) (node (lf 3473791) (lf 8191327227616722354196) (lf 3473791) (lf 3473791))) (node (node (lf 94569074278532) (lf 1117004865827602472) (lf 94569074278532) (lf 94569074278532)) (node (lf 936859236700815496) (lf 8265060189303468556360) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007251) (lf 134704671359064) (lf 2007251) (lf 2007251)) (node (lf 9060401204) (lf 999890383049900064) (lf 9060401204) (lf 9060401204))))) (node (node (node (node (lf 1335429) (lf 1035927979182309430) (lf 855780697230000164) (lf 1335429)) (node (lf 126456052375686) (lf 1035951066443415592) (lf 126456052375686) (lf 126456052375686)) (node (lf 981896882577490058) (lf 1008916274808094792) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974935) (lf 1103490773510832196) (lf 974935) (lf 974935))) (node (node (lf 80999653353768227677749252) (lf 119856096297044) (lf 999907981276201030) (lf 80999653353768227677749252)) (node (lf 12550824099) (lf 105558753935412) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 9150593986731289870426) (lf 1728595) (lf 1728595)) (node (lf 3162383) (lf 6125057697579801018376) (lf 3162383) (lf 3162383))) (node (node (lf 10256777031044682629126) (lf 1116978477548339228) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691405495) (lf 8043699250522946633782) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025195679) (lf 137998641659924) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227975) (lf 6272586616372495335436) (lf 3227975) (lf 3227975))) (node (node (lf 4228112411) (lf 123151745187880) (lf 4228112411) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 9150566947541339553850) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121016361) (lf 138000521789476) (lf 8121016361) (lf 8121016361)) (node (lf 1116978478555529244) (lf 999895884366594070) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 2483101701) (lf 1008908577555300359) (lf 855785095410728998) (lf 2483101701)) (node (lf 102266125508746) (lf 837764094328520748) (lf 102266125508746) (lf 102266125508746)) (node (lf 114912724033677) (lf 8265123241897275113548) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056411) (lf 1130525566220091472) (lf 2056411) (lf 2056411))) (node (node (lf 647185) (lf 136348502523990) (lf 7969930296323065118788) (lf 647185)) (node (lf 135802102669479) (lf 5772050484) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641372183) (lf 1130480481410842632) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277083) (lf 792727002032717832) (lf 3277083) (lf 3277083))) (node (node (lf 118757323341960) (lf 7527136358968959959068) (lf 118757323341960) (lf 118757323341960)) (node (lf 106115691389105) (lf 1116992771199778870) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345490649) (lf 1130493676490096662) (lf 141302345490649) (lf 141302345490649)) (node (lf 3457381) (lf 7674701295563557027852) (lf 3457381) (lf 3457381))) (node (node (lf 10625756967207516225552) (lf 864793387331960872) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 40136939708425) (lf 918839882737614912) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676941) (lf 1130512369261789222) (lf 15906676941) (lf 15906676941)) (node (lf 123154362794024) (lf 747682203089240090) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 13221666949) (lf 1026926277485690944) (lf 909823893161197610) (lf 13221666949)) (node (lf 103915728511141) (lf 1008900880974118956) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731143) (lf 136347495612500) (lf 7449731143) (lf 7449731143)) (node (lf 210014103650366) (lf 666607513789169672) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 2214731789) (lf 123154631311456) (lf 2214731789) (lf 2214731789)) (node (lf 32439015923739) (lf 1117015860944044084) (lf 32439015923739) (lf 32439015923739)) (node (lf 136354476007624) (lf 1103489669972656136) (lf 136354476007624) (lf 136354476007624)) (node (lf 3309867) (lf 882806691161735176) (lf 3309867) (lf 3309867))) (node (node (lf 102815008792731) (lf 9150503880653881835548) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624713411) (lf 8265006138411358617658) (lf 13624713411) (lf 13624713411)) (node (lf 1035953273856082082) (lf 1130494776270176282) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375481) (lf 765693303332274196) (lf 3375481) (lf 3375481))) (node (node (lf 8338730055520019054755) (lf 918844280247222312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455614661) (lf 981890278997311552) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040902862) (lf 1130534359763107882) (lf 16040902862) (lf 16040902862)) (node (lf 981879286095626284) (lf 891813891624452122) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 79791760605864921497911300) (lf 1035937874786959432) (lf 936859784979284042) (lf 79791760605864921497911300)) (node (lf 4228243495) (lf 9150593961442522431532) (lf 4228243495) (lf 4228243495)) (node (lf 6510223437) (lf 1008926169741606998) (lf 6510223437) (lf 6510223437)) (node (lf 3416479) (lf 7969669054559328321544) (lf 3416479) (lf 3416479))) (node (node (lf 10134659219) (lf 85767678656540) (lf 10134659219) (lf 10134659219)) (node (lf 12685107357) (lf 864791189650931766) (lf 12685107357) (lf 12685107357)) (node (lf 745557) (lf 1130493675819008012) (lf 745557) (lf 745557)) (node (lf 3440955) (lf 7674737322161552801800) (lf 3440955) (lf 3440955))) (node (node (lf 18143888187405) (lf 8486511165991677591580) (lf 18143888187405) (lf 18143888187405)) (node (lf 112713432342723) (lf 8486421110491804434490) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808136231) (lf 138000118136864) (lf 61029808136231) (lf 61029808136231)) (node (lf 9060401163) (lf 7305604289999667413014) (lf 9060401163) (lf 9060401163))) (node (node (lf 1026915284114751620) (lf 125351037141032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 109956934828104) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 134706147754094) (lf 2023635) (lf 2023635)) (node (lf 126453166161972) (lf 108863462883360) (lf 126453166161972) (lf 126453166161972)))))) (node (node (node (node (node (lf 155653) (lf 837769595577647158) (lf 891820483057057824) (lf 155653)) (node (lf 56628540153895) (lf 123151745466408) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979639883) (lf 1117002666804412488) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859795) (lf 138002669437008) (lf 1859795) (lf 1859795))) (node (node (lf 1138699) (lf 112159514869836) (lf 1071978768916922462) (lf 1138699)) (node (lf 12886352044) (lf 864791188308672564) (lf 12886352044) (lf 12886352044)) (node (lf 123709085573321) (lf 1035951066443415638) (lf 123709085573321) (lf 123709085573321)) (node (lf 3178761) (lf 828747002958528520) (lf 3178761) (lf 3178761))) (node (node (lf 14161207443) (lf 1116978477548240924) (lf 14161207443) (lf 14161207443)) (node (lf 35738356244535) (lf 864791191127326774) (lf 35738356244535) (lf 35738356244535)) (node (lf 794653) (lf 138001058463756) (lf 794653) (lf 794653)) (node (lf 3309887) (lf 8191264170624869285896) (lf 3309887) (lf 3309887))) (node (node (lf 86321998758028) (lf 9150620974244193681436) (lf 86321998758028) (lf 86321998758028)) (node (lf 125907571875973) (lf 1026922976333430842) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071983720075411622) (lf 138001863180320) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 900805696441352220) (lf 891795194289324054) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 1597575) (lf 1116992772206690358) (lf 1071957877390688292) (lf 1597575)) (node (lf 2751766537) (lf 126450951569448) (lf 2751766537) (lf 2751766537)) (node (lf 44535388921869) (lf 1035937872572366920) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781943) (lf 1130514570432561222) (lf 16577781943) (lf 16577781943))) (node (node (lf 112710479126669) (lf 9329000532) (lf 7674737351848366751806) (lf 112710479126669)) (node (lf 169328347742228) (lf 1116998268757737524) (lf 169328347742228) (lf 169328347742228)) (node (lf 14698569875) (lf 1117012562409242714) (lf 14698569875) (lf 14698569875)) (node (lf 3326223) (lf 7305649318299359805448) (lf 3326223) (lf 3326223))) (node (node (lf 10134659209) (lf 819740899725983772) (lf 10134659209) (lf 10134659209)) (node (lf 105565935583414) (lf 981884780365381686) (lf 105565935583414) (lf 105565935583414)) (node (lf 122610177917086) (lf 138000521658388) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244363) (lf 855760899175350284) (lf 3244363) (lf 3244363))) (node (node (lf 10671579287) (lf 837769590141796392) (lf 10671579287) (lf 10671579287)) (node (lf 127007083520195) (lf 9150611983537613340730) (lf 127007083520195) (lf 127007083520195)) (node (lf 8120999977) (lf 1130512369127571492) (lf 8120999977) (lf 8120999977)) (node (lf 102263909990440) (lf 7674701301061115166742) (lf 102263909990440) (lf 102263909990440)))) (node (node (node (lf 2483200005) (lf 1035930178205564986) (lf 7969849215037097885734) (lf 2483200005)) (node (lf 164929764409380) (lf 8265006130714777223212) (lf 164929764409380) (lf 164929764409380)) (node (lf 1062962225558880396) (lf 9150593979034708475980) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2105589) (lf 5534653800828964536328) (lf 2105589) (lf 2105589))) (node (node (lf 1187975) (lf 1035947770123173978) (lf 8781587036667273412678) (lf 1187975)) (node (lf 9076653869361651925142) (lf 7114227764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 134699301470216) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277089) (lf 8191120055436793167880) (lf 3277089) (lf 3277089))) (node (node (lf 1269787) (lf 864776897476165660) (lf 1269787) (lf 1269787)) (node (lf 869299194305118384) (lf 8412724203990356328502) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140752589668568) (lf 138001058545686) (lf 140752589668568) (lf 140752589668568)) (node (lf 3539307) (lf 7969930265536739541004) (lf 3539307) (lf 3539307))) (node (node (lf 3422871587) (lf 1026922976333217832) (lf 3422871587) (lf 3422871587)) (node (lf 48933166964745) (lf 981890277923520576) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960551) (lf 1130534359494672422) (lf 7449960551) (lf 7449960551)) (node (lf 126453166161960) (lf 792723704705744922) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 319495) (lf 1116998270033264704) (lf 7674755355251759988778) (lf 319495)) (node (lf 103915460010125) (lf 981879282807259180) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730831) (lf 1117012562409111636) (lf 16040730831) (lf 16040730831)) (node (lf 141303889002688) (lf 7305577260705321746440) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 9731940489) (lf 1117018060974129252) (lf 9731940489) (lf 9731940489)) (node (lf 105016045559963) (lf 136347495776308) (lf 105016045559963) (lf 105016045559963)) (node (lf 6107521051) (lf 1130514566271811592) (lf 6107521051) (lf 6107521051)) (node (lf 3375413) (lf 1071957875511640072) (lf 3375413) (lf 3375413))) (node (node (lf 6862900449933387776138) (lf 1035913683047972892) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235342531) (lf 7527172404258653405242) (lf 15235342531) (lf 15235342531)) (node (lf 130307497435301) (lf 1130511268944838682) (lf 130307497435301) (lf 130307497435301)) (node (lf 3187075) (lf 8191102047635353419796) (lf 3187075) (lf 3187075))) (node (node (lf 55528357437477) (lf 1035937872303685672) (lf 55528357437477) (lf 55528357437477)) (node (lf 119310502125705) (lf 9150611986836148224064) (lf 119310502125705) (lf 119310502125705)) (node (lf 24696963152) (lf 134703329181764) (lf 24696963152) (lf 24696963152)) (node (lf 1116987274916986924) (lf 7453376403172240179226) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 286739) (lf 100064618512438) (lf 972891874627551264) (lf 286739)) (node (lf 88859811120682653817520134) (lf 136347495612456) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 1035937872303800392) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040053) (lf 1130511271360757822) (lf 2040053) (lf 2040053))) (node (node (lf 614411) (lf 1035940073541779532) (lf 1071961177267748926) (lf 614411)) (node (lf 1466419) (lf 1035927976698888244) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 125351439925334) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293449) (lf 747672307484590088) (lf 3293449) (lf 3293449))) (node (node (lf 46732801187861) (lf 9150359765465805717532) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356211759) (lf 900819986804178998) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826911) (lf 1130512367516958732) (lf 1826911) (lf 1826911)) (node (lf 3440961) (lf 8781650052977196253192) (lf 3440961) (lf 3440961))) (node (node (lf 103364630315148) (lf 1035922479140667432) (lf 103364630315148) (lf 103364630315148)) (node (lf 1026930679425286276) (lf 981886979388653626) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 843877) (lf 138002668584992) (lf 843877) (lf 843877)) (node (lf 85771235803164) (lf 828753600967917590) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 1335443) (lf 918836587893719098) (lf 792727004045983782) (lf 1335443)) (node (lf 58827831894059) (lf 1008900880973856812) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082885) (lf 1008918473160163404) (lf 114912724082885) (lf 114912724082885)) (node (lf 206716307161176) (lf 1130525565549002822) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 112711552835717) (lf 119856096297046) (lf 8781560010671462629438) (lf 112711552835717)) (node (lf 11437512784544503578662) (lf 1008916274136809524) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48933972254741) (lf 1035951066711900256) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227927) (lf 7010510420318724866056) (lf 3227927) (lf 3227927))) (node (node (lf 14563860617) (lf 819740901202378780) (lf 14563860617) (lf 14563860617)) (node (lf 1581121) (lf 100062672355382) (lf 1581121) (lf 1581121)) (node (lf 6510338081) (lf 1130514567077117972) (lf 6510338081) (lf 6510338081)) (node (lf 3211601) (lf 8781415867995595816972) (lf 3211601) (lf 3211601))) (node (node (lf 14966579351) (lf 100061195714600) (lf 14966579351) (lf 14966579351)) (node (lf 1035937878814244998) (lf 7527172407557188288576) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8120770601) (lf 1130534359360454692) (lf 8120770601) (lf 8120770601)) (node (lf 112159246352424) (lf 8191246163922941165590) (lf 112159246352424) (lf 112159246352424)))) (node (node (node (lf 10000343173) (lf 1116994971498381370) (lf 7969885243834116915238) (lf 10000343173)) (node (lf 97318390292645) (lf 8265042159511796252716) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 9150621000632472748108) (lf 5436465223) (lf 5436465223)) (node (lf 2007229) (lf 792710509358055432) (lf 2007229) (lf 2007229))) (node (node (lf 1695883) (lf 119856096428122) (lf 1695883) (lf 1695883)) (node (lf 12953526455) (lf 7114244148) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769429) (lf 1130496974085505032) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211559) (lf 882802293115224072) (lf 3211559) (lf 3211559))) (node (node (lf 50029859659795) (lf 8043681221830785957916) (lf 50029859659795) (lf 50029859659795)) (node (lf 1153027620231119024) (lf 1026920777712959542) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7181475939) (lf 1130512368188047382) (lf 7181475939) (lf 7181475939)) (node (lf 3457393) (lf 7305586274501646270484) (lf 3457393) (lf 3457393))) (node (node (lf 12013838499) (lf 918839882200645672) (lf 12013838499) (lf 12013838499)) (node (lf 5973286981) (lf 105560230494272) (lf 5973286981) (lf 5973286981)) (node (lf 909415) (lf 1130507971483648042) (lf 909415) (lf 909415)) (node (lf 94567328546860) (lf 7305658335394219212826) (lf 94567328546860) (lf 94567328546860)))) (node (node (node (lf 1368199) (lf 109960223178824) (lf 936853187909517374) (lf 1368199)) (node (lf 8707655931444491223180) (lf 8265123224305089069100) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972615) (lf 1117015860944044116) (lf 14966972615) (lf 14966972615)) (node (lf 3219847) (lf 8781316786604770230280) (lf 3219847) (lf 3219847))) (node (node (lf 14026940553) (lf 136348502524010) (lf 14026940553) (lf 14026940553)) (node (lf 9224227824150620029098) (lf 8043618185729653817398) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 120410684874907) (lf 1130525561388253192) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522869) (lf 8781505937789120135176) (lf 3522869) (lf 3522869))) (node (node (lf 8043618172539877081226) (lf 1035913683047989276) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1613893) (lf 8265042167208377647162) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 1130517866014703642) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3383707) (lf 7453376399873705295892) (lf 3383707) (lf 3383707))) (node (node (lf 88255274378863047984037892) (lf 1008918473160097832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311039013001) (lf 918844280784126024) (lf 119311039013001) (lf 119311039013001)) (node (lf 2023669) (lf 138002266718282) (lf 2023669) (lf 2023669)) (node (lf 112159514787892) (lf 7969930273233320935450) (lf 112159514787892) (lf 112159514787892))))) (node (node (node (node (lf 1106053) (lf 1008906381149601846) (lf 8781397866791225835556) (lf 1106053)) (node (lf 100066766635142) (lf 119853881704488) (lf 100066766635142) (lf 100066766635142)) (node (lf 8043708269824413548682) (lf 981894677043822664) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147479) (lf 1130522266477199422) (lf 8121147479) (lf 8121147479))) (node (node (lf 1663115) (lf 9060401236) (lf 909835988728627270) (lf 1663115)) (node (lf 12550856883) (lf 1008908577555300404) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322190992) (lf 8412724223781565628506) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3260685) (lf 891787497707929608) (lf 3260685) (lf 3260685))) (node (node (lf 1237015) (lf 981870486713958428) (lf 1237015) (lf 1237015)) (node (lf 4228341791) (lf 900819988146356278) (lf 4228341791) (lf 4228341791)) (node (lf 6376087639) (lf 1130534357749841932) (lf 6376087639) (lf 6376087639)) (node (lf 3178821) (lf 5682272791614206427148) (lf 3178821) (lf 3178821))) (node (node (lf 4228128799) (lf 109955995041832) (lf 4228128799) (lf 4228128799)) (node (lf 47834058006599) (lf 8265123232001670463546) (lf 47834058006599) (lf 47834058006599)) (node (lf 991335) (lf 1130494776941264932) (lf 991335) (lf 991335)) (node (lf 1035913685531148316) (lf 7674611229068567592982) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 1089541) (lf 102263910219834) (lf 101166882275366) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 8264961094718503436332) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 1117004865827668044) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445854497302812229816) (lf 1130525565817438282) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7527046280383705464964) (lf 125353654517846) (lf 7674737355146901635140) (lf 7527046280383705464964)) (node (lf 105015777091751) (lf 112155823800372) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775720983) (lf 1117018059967381604) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162395) (lf 7674593206973476683784) (lf 3162395) (lf 3162395))) (node (node (lf 14564139157) (lf 8043618171436002656284) (lf 14564139157) (lf 14564139157)) (node (lf 21475368992) (lf 1026920777310191670) (lf 21475368992) (lf 21475368992)) (node (lf 6510223393) (lf 1130488178931875862) (lf 6510223393) (lf 6510223393)) (node (lf 3342687) (lf 1071953477733564428) (lf 3342687) (lf 3342687))) (node (node (lf 10625612834976808796176) (lf 1035927976698888232) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535120453701) (lf 8486403099391829803072) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098538) (lf 138001058676774) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 9060401192) (lf 7969930271034297679894) (lf 9060401192) (lf 9060401192)))) (node (node (node (lf 11074117765) (lf 105562176667712) (lf 8191327237512327004198) (lf 11074117765)) (node (lf 95119232770189) (lf 9150503889449974857772) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 125351037157460) (lf 6375989323) (lf 6375989323)) (node (lf 210014640652382) (lf 7453115184498247565320) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 927828394321723526) (lf 1035951068658057312) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 136352328261814) (lf 1117012562409111604) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101272265) (lf 138001058430984) (lf 15101272265) (lf 15101272265)) (node (lf 3195179) (lf 972874285662797832) (lf 3195179) (lf 3195179))) (node (node (lf 85232590831888008332066826) (lf 8265060165114212745244) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033730115) (lf 1116992771199942710) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 1130534358420930582) (lf 15369789603) (lf 15369789603)) (node (lf 3424627) (lf 6272586620770541846548) (lf 3424627) (lf 3424627))) (node (node (lf 15235080355) (lf 1035933474257109032) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852041) (lf 8265123235300205346880) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449960495) (lf 1130517867088445482) (lf 7449960495) (lf 7449960495)) (node (lf 94567060373548) (lf 8781415875692177211418) (lf 94567060373548) (lf 94567060373548)))) (node (node (node (lf 40134926016521) (lf 1008916276754251848) (lf 972886382975057990) (lf 40134926016521)) (node (lf 3154468903) (lf 8412724198492798189612) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 126450951569492) (lf 1712209) (lf 1712209)) (node (lf 3293443) (lf 7305586267904576503816) (lf 3293443) (lf 3293443))) (node (node (lf 1812111379) (lf 900805692213231644) (lf 1812111379) (lf 1812111379)) (node (lf 9224227823600260169882) (lf 837769593363054646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126020317460381850) (lf 1130488178260787212) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3522871) (lf 7969876220142187741192) (lf 3522871) (lf 3522871))) (node (node (lf 2214830107) (lf 981870487788011548) (lf 2214830107) (lf 2214830107)) (node (lf 55531042054213) (lf 918836584202731578) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449927719) (lf 134701180551200) (lf 7449927719) (lf 7449927719)) (node (lf 3539327) (lf 693636808134836246) (lf 3539327) (lf 3539327))) (node (node (lf 125355869642914) (lf 5772050472) (lf 125355869642914) (lf 125355869642914)) (node (lf 972888033719779464) (lf 8412634141893413404744) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2007219) (lf 138003206242392) (lf 2007219) (lf 2007219)) (node (lf 9328836660) (lf 891806189405683744) (lf 9328836660) (lf 9328836660))))) (node (node (node (node (lf 1597573) (lf 100062672109575) (lf 891809494249029668) (lf 1597573)) (node (lf 1035927981061849222) (lf 123152416636968) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982089117834) (lf 9150593976835685220424) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974903) (lf 1130512371275055172) (lf 974903) (lf 974903))) (node (node (lf 81000833945388945089052676) (lf 123154362794068) (lf 999910180299456586) (lf 81000833945388945089052676)) (node (lf 12550824083) (lf 1008911876090232884) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 1026940568922259546) (lf 5839167571) (lf 5839167571)) (node (lf 3211535) (lf 6272631650169745866760) (lf 3211535) (lf 3211535))) (node (node (lf 10256777044239291965446) (lf 6863008536317934354460) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115691405471) (lf 8265060179407863906358) (lf 106115691405471) (lf 106115691405471)) (node (lf 123160269373646) (lf 1130493676355878932) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260743) (lf 7010456379322219577356) (lf 3260743) (lf 3260743))) (node (node (lf 6375596059) (lf 125351036878888) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821732469624815622) (lf 8412724206189379584058) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912811049) (lf 138001058660388) (lf 6912811049) (lf 6912811049)) (node (lf 1116978478823964700) (lf 1071953478404653078) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 4630585349) (lf 1008908580172857402) (lf 891813892429758502) (lf 4630585349)) (node (lf 837764100167843978) (lf 8043618180232095678508) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323533) (lf 9150566957436944203852) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056379) (lf 1130534362313244752) (lf 2056379) (lf 2056379))) (node (node (lf 385035) (lf 136348770959446) (lf 8781587035567761784900) (lf 385035)) (node (lf 100617327796375) (lf 119852807913524) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 1130484879457419272) (lf 1777753) (lf 1777753)) (node (lf 3326235) (lf 828755799051681800) (lf 3326235) (lf 3326235))) (node (node (lf 118759605059732) (lf 864776895999770652) (lf 118759605059732) (lf 118759605059732)) (node (lf 141300197744825) (lf 8265123229802647207990) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345490641) (lf 1130494776001740822) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359083) (lf 8781505939988143390732) (lf 3359083) (lf 3359083))) (node (node (lf 1335331) (lf 900822184887795752) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 8043699256020504772672) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676909) (lf 1130514568285077542) (lf 15906676909) (lf 15906676909)) (node (lf 123154631229480) (lf 765696601867157530) (lf 123154631229480) (lf 123154631229480)))) (node (node (node (lf 13221798021) (lf 1035933476472012864) (lf 972874287944499242) (lf 13221798021)) (node (lf 97318390243469) (lf 1026915279752036396) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 1008926169741606996) (lf 7449862223) (lf 7449862223)) (node (lf 1720439936224313406) (lf 6124985639985762959368) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 5435957261) (lf 1117015861950873696) (lf 5435957261) (lf 5435957261)) (node (lf 1414164371814629418) (lf 1035953265466703924) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1794139) (lf 1130511267736879112) (lf 1794139) (lf 1794139)) (node (lf 3375405) (lf 891813890416492552) (lf 3375405) (lf 3375405))) (node (node (lf 120407194837147) (lf 85767679016988) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161584323) (lf 8412580091001303466042) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 1130496975293464602) (lf 1876069) (lf 1876069)) (node (lf 3408249) (lf 855765297221861396) (lf 3408249) (lf 3408249))) (node (node (lf 1351717) (lf 109956800512040) (lf 1351717) (lf 1351717)) (node (lf 119310502125765) (lf 8412724209487914467392) (lf 119310502125765) (lf 119310502125765)) (node (lf 1958094) (lf 16443179184) (lf 1958094) (lf 1958094)) (node (lf 1008900883859898412) (lf 999900282681540634) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 9740205152083120300038) (lf 1117002667811340360) (lf 972891880533196880) (lf 9740205152083120300038)) (node (lf 7449468967) (lf 9150611975841031946284) (lf 7449468967) (lf 7449468967)) (node (lf 6510223433) (lf 1035947767908483158) (lf 6510223433) (lf 6510223433)) (node (lf 3449251) (lf 8191029983444245594120) (lf 3449251) (lf 3449251))) (node (node (lf 10403094675) (lf 981870486713860124) (lf 10403094675) (lf 10403094675)) (node (lf 12953559213) (lf 8043645207327418089526) (lf 12953559213) (lf 12953559213)) (node (lf 745549) (lf 1130494775330652172) (lf 745549) (lf 745549)) (node (lf 3473723) (lf 7969885227341442498568) (lf 3473723) (lf 3473723))) (node (node (lf 86322065875085) (lf 1008892085552283676) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907571876035) (lf 918836585679126586) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526567) (lf 16443113504) (lf 131407143526567) (lf 131407143526567)) (node (lf 85771235426332) (lf 7674539171474529533974) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 125355869642884) (lf 126450682986536) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829174317131) (lf 981894675970031688) (lf 58829174317131) (lf 58829174317131)) (node (lf 2023603) (lf 138004682637422) (lf 2023603) (lf 2023603)) (node (lf 9060565044) (lf 108863999754272) (lf 9060565044) (lf 9060565044)))))) (node (node (node (node (node (lf 286725) (lf 864791193341919286) (lf 936857579513495584) (lf 286725)) (node (lf 30239724199971) (lf 125351037157416) (lf 30239724199971) (lf 30239724199971)) (node (lf 58829979607107) (lf 981894675970048072) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859763) (lf 138003206307928) (lf 1859763) (lf 1859763))) (node (node (lf 106507) (lf 981896878281670732) (lf 891817192172601406) (lf 106507)) (node (lf 11879678096) (lf 100061195714612) (lf 11879678096) (lf 11879678096)) (node (lf 123709085556937) (lf 123152416637014) (lf 123709085556937) (lf 123709085556937)) (node (lf 3211529) (lf 7305604282303086018568) (lf 3211529) (lf 3211529))) (node (node (lf 12013756563) (lf 774704903452196892) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244527) (lf 9150449851752004452406) (lf 35738356244527) (lf 35738356244527)) (node (lf 696397) (lf 1130507969470382092) (lf 696397) (lf 696397)) (node (lf 3350935) (lf 7969930263337716285448) (lf 3350935) (lf 3350935))) (node (node (lf 103364630364308) (lf 1116978477548781596) (lf 103364630364308) (lf 103364630364308)) (node (lf 125907840311429) (lf 1035930175722389562) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108012517094375590) (lf 134703462531104) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 918820094950866972) (lf 936831191234117654) (lf 918820094950866972) (lf 918820094950866972)))) (node (node (node (lf 1204363) (lf 1116992772475125814) (lf 7674737337554715590692) (lf 1204363)) (node (lf 1400875) (lf 1117019159478976552) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 9150620998433449492552) (lf 42336231399437) (lf 42336231399437)) (node (lf 136356019617974) (lf 1130517868967493702) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 112711552868493) (lf 136348502523988) (lf 7969885257028256448574) (lf 112711552868493)) (node (lf 1499191) (lf 918844280247222324) (lf 1499191) (lf 1499191)) (node (lf 119860928987282) (lf 8486529217773582450784) (lf 119860928987282) (lf 119860928987282)) (node (lf 3227925) (lf 6272640657369000624136) (lf 3227925) (lf 3227925))) (node (node (lf 12416376981) (lf 8043600157037493141532) (lf 12416376981) (lf 12416376981)) (node (lf 105565935583390) (lf 1008906378532257846) (lf 105565935583390) (lf 105565935583390)) (node (lf 1843297) (lf 1130507970007253012) (lf 1843297) (lf 1843297)) (node (lf 3260747) (lf 891789696731185164) (lf 3260747) (lf 3260747))) (node (node (lf 12819095707) (lf 864791188308672552) (lf 12819095707) (lf 12819095707)) (node (lf 127007486189767) (lf 1035930175990972474) (lf 127007486189767) (lf 127007486189767)) (node (lf 991305) (lf 1130514568150859812) (lf 991305) (lf 991305)) (node (lf 105562444922920) (lf 8191210135125922136086) (lf 105562444922920) (lf 105562444922920)))) (node (node (node (lf 4630683653) (lf 102261695397895) (lf 8191210143922015158310) (lf 4630683653)) (node (lf 164929764409356) (lf 9150449846254446313516) (lf 164929764409356) (lf 164929764409356)) (node (lf 1062963875027648652) (lf 8486529206778466173004) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2105581) (lf 5682227753418909384712) (lf 2105581) (lf 2105581))) (node (node (lf 1302673) (lf 1035947770391609434) (lf 8191327255104513048646) (lf 1302673)) (node (lf 9076626847213796245654) (lf 136347495596084) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769431) (lf 137997836353544) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195173) (lf 8781415865796572561416) (lf 3195173) (lf 3195173))) (node (node (lf 32437539397651) (lf 7527172387765978988572) (lf 32437539397651) (lf 32437539397651)) (node (lf 9445602264933595545776) (lf 1008906379203444790) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140752589668560) (lf 1130507970141470742) (lf 140752589668560) (lf 140752589668560)) (node (lf 3285391) (lf 8191327223218675843084) (lf 3285391) (lf 3285391))) (node (node (lf 6644097059) (lf 102261695397928) (lf 6644097059) (lf 6644097059)) (node (lf 4899528713) (lf 1008911876090396736) (lf 4899528713) (lf 4899528713)) (node (lf 909419) (lf 134701986955306) (lf 909419) (lf 909419)) (node (lf 9329000488) (lf 7305649328194964455450) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 581639) (lf 918844284206678088) (lf 118759605272664) (lf 581639)) (node (lf 130303739076749) (lf 1008900880974135340) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 1026943867054456916) (lf 13893198023) (lf 13893198023)) (node (lf 3162371) (lf 7453151213295266594824) (lf 3162371) (lf 3162371))) (node (node (lf 11879456909) (lf 1117018061242564708) (lf 11879456909) (lf 11879456909)) (node (lf 103916399583387) (lf 7379535399074901999670) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909840411) (lf 1130517864806744072) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391797) (lf 7305766411889671651336) (lf 3391797) (lf 3391797))) (node (node (lf 8043492070650799079562) (lf 85769021194268) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161633475) (lf 900822185693216826) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820260036) (lf 1103490770692259866) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3219847) (lf 891809493175287828) (lf 3219847) (lf 3219847))) (node (node (lf 29139809902597) (lf 1117002666804314152) (lf 29139809902597) (lf 29139809902597)) (node (lf 119311039013061) (lf 1035933474525855808) (lf 119311039013061) (lf 119311039013061)) (node (lf 974947) (lf 134703463399494) (lf 974947) (lf 974947)) (node (lf 100064886702132) (lf 7674737332057157451802) (lf 100064886702132) (lf 100064886702132))))) (node (node (node (node (lf 548883) (lf 100064886947894) (lf 999917870841004064) (lf 548883)) (node (lf 88859811120685952419553286) (lf 1008926169741606952) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410416455883) (lf 109958277021768) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007269) (lf 1130512370872401982) (lf 2007269) (lf 2007269))) (node (node (lf 1155211) (lf 1035940073810214988) (lf 891820490707484740) (lf 1155211)) (node (lf 3691421747) (lf 100062672109620) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322191048) (lf 1117018059967332438) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3178765) (lf 96766150311944) (lf 3178765) (lf 3178765))) (node (node (lf 10182981046450943836164) (lf 900805692213329948) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362592311) (lf 8043681236124437119030) (lf 4362592311) (lf 4362592311)) (node (lf 53332690034775) (lf 1130514566540247052) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473729) (lf 6272559594774731063308) (lf 3473729) (lf 3473729))) (node (node (lf 1302559) (lf 1116987273641295912) (lf 1302559) (lf 1302559)) (node (lf 1026932878448541828) (lf 1008908577555529786) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121016421) (lf 138003205521440) (lf 8121016421) (lf 8121016421)) (node (lf 981870490002604060) (lf 7010510428015306260502) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1597587) (lf 102263641767994) (lf 7010528451209908797478) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 1116987273641361452) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323595) (lf 1026932871938080844) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905775325369) (lf 1130534361642156102) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 112711552966797) (lf 123154362794070) (lf 7969930293024530235454) (lf 112711552966797)) (node (lf 11437512784544503578646) (lf 1026930672914726964) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5704818709) (lf 9150621011627589025888) (lf 5704818709) (lf 5704818709)) (node (lf 3277079) (lf 7231871349203642138632) (lf 3277079) (lf 3277079))) (node (node (lf 14564139159) (lf 7084387479601361141788) (lf 14564139159) (lf 14564139159)) (node (lf 21475369022) (lf 1116992771199762486) (lf 21475369022) (lf 21475369022)) (node (lf 53332690018337) (lf 1130517865612050452) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244369) (lf 855780695619387404) (lf 3244369) (lf 3244369))) (node (node (lf 14966841503) (lf 981884780365135912) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177416278150) (lf 900825484362317888) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076604459) (lf 1130496976098770982) (lf 61030076604459) (lf 61030076604459)) (node (lf 112159514787880) (lf 7674755344256643710998) (lf 112159514787880) (lf 112159514787880)))) (node (node (node (lf 11074084997) (lf 900825487650652224) (lf 8191246172719034187814) (lf 11074084997)) (node (lf 103915728511147) (lf 9150485875051465343020) (lf 103915728511147) (lf 103915728511147)) (node (lf 6376005711) (lf 1117004865827848268) (lf 6376005711) (lf 6376005711)) (node (lf 1941693) (lf 828739306377019400) (lf 1941693) (lf 1941693))) (node (node (lf 1302663) (lf 1117012563684425818) (lf 1302663) (lf 1302663)) (node (lf 136902151184567) (lf 136347495612468) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865737) (lf 134701986676744) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227943) (lf 891809492369981448) (lf 3227943) (lf 3227943))) (node (node (lf 50031738740763) (lf 8412616103305648078876) (lf 50031738740763) (lf 50031738740763)) (node (lf 1153027620096901296) (lf 9150611981338590085174) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7181492323) (lf 1130514567211335702) (lf 7181492323) (lf 7181492323)) (node (lf 3482023) (lf 7674521155976508391444) (lf 3482023) (lf 3482023))) (node (node (lf 15235063971) (lf 105558753935400) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 1116998268757901376) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960551) (lf 1130511270018580522) (lf 7449960551) (lf 7449960551)) (node (lf 819749699509993516) (lf 7453232287984164061210) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 1630343) (lf 109956934729739) (lf 972881984928546878) (lf 1630343)) (node (lf 8707709976289488486540) (lf 8486484153190006341676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714439) (lf 1035953265466703956) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 5682272789415183171592) (lf 3227907) (lf 3227907))) (node (node (lf 14027202705) (lf 136348770959466) (lf 14027202705) (lf 14027202705)) (node (lf 9224227824150620029082) (lf 8264979114614571089974) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126021967331868874) (lf 1130534357481406472) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3359031) (lf 7305793433487435923464) (lf 3359031) (lf 3359031))) (node (node (lf 1286173) (lf 1116978477548617756) (lf 1286173) (lf 1286173)) (node (lf 42336097181763) (lf 8412616119798322495546) (lf 42336097181763) (lf 42336097181763)) (node (lf 1099008066820014244) (lf 1130522264061280282) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3408255) (lf 7674737328758622568468) (lf 3408255) (lf 3408255))) (node (node (lf 125905692565667) (lf 1026932871938015272) (lf 125905692565667) (lf 125905692565667)) (node (lf 972891882211819716) (lf 918844280918343752) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2056437) (lf 134704134488144) (lf 2056437) (lf 2056437)) (node (lf 9060384820) (lf 891802890870751264) (lf 9060384820) (lf 9060384820))))) (node (node (node (node (lf 1138821) (lf 1026920779927552054) (lf 792727003911766052) (lf 1138821)) (node (lf 126455045701766) (lf 1117012562409111592) (lf 126455045701766) (lf 126455045701766)) (node (lf 927853687049044106) (lf 9150566955237920948296) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147447) (lf 1130525565012131902) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 9328836692) (lf 936857586492899398) (lf 1155085)) (node (lf 12282388643) (lf 102261695397940) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229322158224) (lf 8486511200076538052698) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3293453) (lf 936823494652723208) (lf 3293453) (lf 3293453))) (node (node (lf 47832446984211) (lf 1008892084880834588) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228309039) (lf 9150485880549023481910) (lf 4228309039) (lf 4228309039)) (node (lf 105784551419033653416149022) (lf 1130485979774369812) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162439) (lf 7674521151578461880332) (lf 3162439) (lf 3162439))) (node (node (lf 6375612447) (lf 112155286732840) (lf 6375612447) (lf 6375612447)) (node (lf 56630687899719) (lf 8486484160886587736122) (lf 56630687899719) (lf 56630687899719)) (node (lf 843849) (lf 1130496975964553252) (lf 843849) (lf 843849)) (node (lf 85770967531548) (lf 936845489583292438) (lf 85770967531548) (lf 85770967531548)))) (node (node (node (lf 872488965) (lf 981886982408585274) (lf 891809494383247398) (lf 872488965)) (node (lf 102815948431523) (lf 819749697295401004) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886871693) (lf 1035940071327055948) (lf 130305886871693) (lf 130305886871693)) (node (lf 1121531563521802424) (lf 1130534361910591562) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7527046286980976582794) (lf 126452897726550) (lf 7969885260326791331908) (lf 7527046286980976582794)) (node (lf 105015777091735) (lf 1008918473160097844) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 1117019159479009382) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195163) (lf 8191102041038283653128) (lf 3195163) (lf 3195163))) (node (node (lf 14564139145) (lf 8264979100320919928860) (lf 14564139145) (lf 14564139145)) (node (lf 106115691421881) (lf 1035927976699150390) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332287299617) (lf 137998775877654) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375461) (lf 891813890684928012) (lf 3375461) (lf 3375461))) (node (node (lf 10625756950164884652048) (lf 100062672109608) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933166964805) (lf 900825485704495168) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545428901930) (lf 1130507971215212582) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 9328836648) (lf 8191291199919214952470) (lf 9328836648) (lf 9328836648)))) (node (node (node (lf 13221601413) (lf 981890281211904064) (lf 855780697632653354) (lf 13221601413)) (node (lf 103915460059277) (lf 94563772039212) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 126450683002964) (lf 7449731147) (lf 7449731147)) (node (lf 210014640652350) (lf 7674476113383164837896) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1187857) (lf 1035951068926492768) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 1026943867054456884) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 1103486371437723656) (lf 16711950553) (lf 16711950553)) (node (lf 3244331) (lf 999895883427069960) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957989897477251082) (lf 8486421093999130017820) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033746499) (lf 864793388674187322) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 137999044313114) (lf 15504007363) (lf 15504007363)) (node (lf 3539315) (lf 7010456383720266088468) (lf 3539315) (lf 3539315))) (node (node (lf 12013887651) (lf 105560230330408) (lf 12013887651) (lf 12013887651)) (node (lf 5436416009) (lf 8412697187890150195264) (lf 5436416009) (lf 5436416009)) (node (lf 7449927759) (lf 1130522265135022122) (lf 7449927759) (lf 7449927759)) (node (lf 94567328809004) (lf 936845489851727898) (lf 94567328809004) (lf 94567328809004)))) (node (node (node (lf 9740061023700435124228) (lf 1026930675263766600) (lf 999907980739330118) (lf 9740061023700435124228)) (node (lf 4228243499) (lf 8486511174787770613804) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412361) (lf 1117019159478976596) (lf 53331750412361) (lf 53331750412361)) (node (lf 3318163) (lf 7453160220494521352200) (lf 3318163) (lf 3318163))) (node (node (lf 1812127763) (lf 918820090991149084) (lf 1812127763) (lf 1812127763)) (node (lf 12953559227) (lf 9150422830154240180278) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956382669815962) (lf 137998104789004) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3359035) (lf 8781532959386884407304) (lf 3359035) (lf 3359035))) (node (node (lf 15944730714125) (lf 9150566931048665137180) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 8043699252721969889338) (lf 55531042086981) (lf 55531042086981)) (node (lf 6912794663) (lf 137999715434528) (lf 6912794663) (lf 6912794663)) (node (lf 112159246352395) (lf 6125012669280108625942) (lf 112159246352395) (lf 112159246352395))) (node (node (lf 1026915284114751620) (lf 119852807913512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972891882211819656) (lf 918844282260521032) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2056439) (lf 134705074012254) (lf 2056439) (lf 2056439)) (node (lf 123154362794036) (lf 972870983906312224) (lf 123154362794036) (lf 123154362794036))))) (node (node (node (node (lf 1138823) (lf 100064618692662) (lf 909823892758544420) (lf 1138823)) (node (lf 22542605918217) (lf 1117015860944044072) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 8486529204579442917448) (lf 1679437) (lf 1679437)) (node (lf 7986667575) (lf 1130517868833275972) (lf 7986667575) (lf 7986667575))) (node (node (lf 81000834017446539126980612) (lf 123154631229524) (lf 999913478834339920) (lf 81000834017446539126980612)) (node (lf 169328347856932) (lf 1026926274868150324) (lf 169328347856932) (lf 169328347856932)) (node (lf 6107603027) (lf 9150612001129799385178) (lf 6107603027) (lf 6107603027)) (node (lf 3244303) (lf 792723703497785352) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279781031942) (lf 7084369465202851627036) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691372703) (lf 8486421108292781178934) (lf 106115691372703) (lf 106115691372703)) (node (lf 123160269373598) (lf 1130494775867523092) (lf 123160269373598) (lf 123160269373598)) (node (lf 3293511) (lf 7305604284502109274124) (lf 3293511) (lf 3293511))) (node (node (lf 4228112407) (lf 126450682724392) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768226848774) (lf 8486511182484352008250) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 991333) (lf 1130507971080994852) (lf 991333) (lf 991333)) (node (lf 94567328481320) (lf 891813891356016662) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 1409392645) (lf 1008908580441292858) (lf 999900283486847014) (lf 1409392645)) (node (lf 102266058326154) (lf 8264979109117012951084) (lf 102266058326154) (lf 102266058326154)) (node (lf 1062963875027697860) (lf 8412724216084984234060) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2105595) (lf 1130525566756962392) (lf 2105595) (lf 2105595))) (node (node (lf 647215) (lf 1008926172358901850) (lf 8781560015069509140550) (lf 647215)) (node (lf 105015642742935) (lf 123151745450036) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 1130485978969063432) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178785) (lf 7010528434717234380808) (lf 3178785) (lf 3178785))) (node (node (lf 972878684649324680) (lf 8043645193033766928412) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 141300197744817) (lf 8486484158687564480566) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345441489) (lf 1130496975025029142) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391851) (lf 7305793435686459179020) (lf 3391851) (lf 3391851))) (node (node (lf 2617548835) (lf 102260219002920) (lf 2617548835) (lf 2617548835)) (node (lf 5436416071) (lf 8265060184905422045248) (lf 5436416071) (lf 5436416071)) (node (lf 15906480301) (lf 1130517866820010022) (lf 15906480301) (lf 15906480301)) (node (lf 125353386082344) (lf 855768595756744730) (lf 125353386082344) (lf 125353386082344)))) (node (node (node (lf 1105927) (lf 1035933476740448320) (lf 8781505956480817807402) (lf 1105927)) (node (lf 130304007577765) (lf 1035922479140995116) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448523) (lf 1026940568519524436) (lf 14027448523) (lf 14027448523)) (node (lf 17249018081) (lf 792714907404632072) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214731785) (lf 1117015862219309152) (lf 2214731785) (lf 2214731785)) (node (lf 1414164371814629402) (lf 1117018059967332404) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6376087635) (lf 1103490769484300296) (lf 6376087635) (lf 6376087635)) (node (lf 3391789) (lf 909828288926007304) (lf 3391789) (lf 3391789))) (node (node (lf 102814874558611) (lf 981870486714220572) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235326147) (lf 8486367067296275890234) (lf 15235326147) (lf 15235326147)) (node (lf 6778560549) (lf 138000521707546) (lf 6778560549) (lf 6778560549)) (node (lf 3424633) (lf 891794094777696276) (lf 3424633) (lf 3424633))) (node (node (lf 29139809902627) (lf 109956934729768) (lf 29139809902627) (lf 29139809902627)) (node (lf 110514274869385) (lf 1008911876761583680) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040902862) (lf 16845832368) (lf 16040902862) (lf 16040902862)) (node (lf 1026915282369413164) (lf 8191210137324945391642) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 13490004101) (lf 1117002668079775816) (lf 1071971072335528016) (lf 13490004101)) (node (lf 7449600047) (lf 9150620983040286703660) (lf 7449600047) (lf 7449600047)) (node (lf 101553310987325458780586000) (lf 119853881704534) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3482023) (lf 693629111553441800) (lf 3482023) (lf 3482023))) (node (node (lf 12013707411) (lf 1008892084880736284) (lf 12013707411) (lf 12013707411)) (node (lf 12953559197) (lf 8265006136212335362102) (lf 12953559197) (lf 12953559197)) (node (lf 745501) (lf 1130496974353940492) (lf 745501) (lf 745501)) (node (lf 3522875) (lf 8191246156226359771144) (lf 3522875) (lf 3522875))) (node (node (lf 103914386186389) (lf 9150593952646429409308) (lf 103914386186389) (lf 103914386186389)) (node (lf 125907840311491) (lf 9150503897146556252218) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 16845766688) (lf 131407143297191) (lf 131407143297191)) (node (lf 774704907143184412) (lf 8191048005539336503318) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 1368103) (lf 7114227752) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 1008916274136907848) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056419) (lf 138001461477438) (lf 2056419) (lf 2056419)) (node (lf 9329000500) (lf 122058139484192) (lf 9329000500) (lf 9329000500)))))) (node (node (node (node (node (lf 548869) (lf 900819990092513334) (lf 972886377069330464) (lf 548869)) (node (lf 88858040197222780681601030) (lf 126450683002920) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 1008916274136924232) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1728691) (lf 138003608961118) (lf 1728691) (lf 1728691))) (node (node (lf 221195) (lf 1008918476045942860) (lf 972881985465417790) (lf 221195)) (node (lf 105564995944592) (lf 100061329932340) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912724066449) (lf 1117015860944044118) (lf 114912724066449) (lf 114912724066449)) (node (lf 3227913) (lf 7453178234893030866952) (lf 3227913) (lf 3227913))) (node (node (lf 14161240211) (lf 8043555121041219354652) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244511) (lf 7527172402059630149686) (lf 35738356244511) (lf 35738356244511)) (node (lf 696349) (lf 1130511268005314572) (lf 696349) (lf 696349)) (node (lf 3375425) (lf 8191291192222633558024) (lf 3375425) (lf 3375425))) (node (node (lf 103364630364300) (lf 94563637493800) (lf 103364630364300) (lf 103364630364300)) (node (lf 918844288368394372) (lf 102261695610938) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1108016365720617126) (lf 138001997414432) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 85770967351324) (lf 792723704437309462) (lf 85770967351324) (lf 85770967351324)))) (node (node (node (lf 1335435) (lf 864793392365174842) (lf 7969885242734605287460) (lf 1335435)) (node (lf 58827026571307) (lf 136347495776296) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388872717) (lf 1117002666804592712) (lf 44535388872717) (lf 44535388872717)) (node (lf 2039929) (lf 1103500669249847366) (lf 2039929) (lf 2039929))) (node (node (lf 95118293049477) (lf 136348770959444) (lf 8191246185913173721150) (lf 95118293049477)) (node (lf 30239992635415) (lf 109956934729780) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933445) (lf 1026943867457142880) (lf 5704933445) (lf 5704933445)) (node (lf 3162391) (lf 792724803009429512) (lf 3162391) (lf 3162391))) (node (node (lf 14563860629) (lf 8264961085922410414108) (lf 14563860629) (lf 14563860629)) (node (lf 105565935550622) (lf 1026920777310175286) (lf 105565935550622) (lf 105565935550622)) (node (lf 6510338137) (lf 1130511268542185492) (lf 6510338137) (lf 6510338137)) (node (lf 3342667) (lf 792723703766220812) (lf 3342667) (lf 3342667))) (node (node (lf 14966579355) (lf 900819985864507432) (lf 14966579355) (lf 14966579355)) (node (lf 927851487757353094) (lf 9150620990736868098106) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 991273) (lf 1103500666968145956) (lf 991273) (lf 991273)) (node (lf 109960223064104) (lf 8781505945485701529622) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 4630814725) (lf 102263641948218) (lf 7453376409769309945894) (lf 4630814725)) (node (lf 1351104630041640972) (lf 900814489111822380) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695823) (lf 9150611993433217990732) (lf 1695823) (lf 1695823)) (node (lf 2105533) (lf 630578716770140168) (lf 2105533) (lf 2105533))) (node (node (lf 1695889) (lf 119853881704455) (lf 8191327260602071187536) (lf 1695889)) (node (lf 9076653869361651826838) (lf 123151745466420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882121) (lf 1130493675550572552) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309861) (lf 101166882029576) (lf 3309861) (lf 3309861))) (node (node (lf 50029725442067) (lf 900805693018800156) (lf 50029725442067) (lf 50029725442067)) (node (lf 1153027620231151800) (lf 9150593966940080570422) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589619408) (lf 1103489670912180246) (lf 140752589619408) (lf 140752589619408)) (node (lf 3375473) (lf 5682272796012252938260) (lf 3375473) (lf 3375473))) (node (node (lf 11208532131) (lf 1116994970222805032) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 1026926274868314176) (lf 5436416069) (lf 5436416069)) (node (lf 7449960527) (lf 138000521838634) (lf 7449960527) (lf 7449960527)) (node (lf 136348502523944) (lf 6272640667264605274138) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 1122439) (lf 109960223162440) (lf 122058140155998) (lf 1122439)) (node (lf 6936768500368374268044) (lf 1035922479141011500) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972619) (lf 1035951066443415636) (lf 14966972619) (lf 14966972619)) (node (lf 3187075) (lf 7674512142180183867400) (lf 3187075) (lf 3187075))) (node (node (lf 14026940557) (lf 126453166194790) (lf 14026940557) (lf 14026940557)) (node (lf 105015911211163) (lf 7527109351664846848054) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 1103500665089097736) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424565) (lf 7453340364479616499720) (lf 3424565) (lf 3424565))) (node (node (lf 8043618172539944263818) (lf 1116978477548601372) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235375299) (lf 900822185827434554) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820260004) (lf 1130512368456482842) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3416479) (lf 891813891221798932) (lf 3416479) (lf 3416479))) (node (node (lf 55528894308389) (lf 112155823800360) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912455598217) (lf 9150620994035402981440) (lf 114912455598217) (lf 114912455598217)) (node (lf 974899) (lf 138001998282822) (lf 974899) (lf 974899)) (node (lf 105562444922932) (lf 7969885237237047148570) (lf 105562444922932) (lf 105562444922932))))) (node (node (node (node (lf 548899) (lf 100064618528822) (lf 792724804888477732) (lf 548899)) (node (lf 88859811120685952352403462) (lf 1026940568519524392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 1117002666804428872) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023543) (lf 1130514569895690302) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 1117004866834595916) (lf 936856486981271620) (lf 1269899)) (node (lf 3959857203) (lf 1116992771199516724) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 1117019159478976598) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3195149) (lf 101164196823048) (lf 3195149) (lf 3195149))) (node (node (lf 10537312403) (lf 918820090991247388) (lf 10537312403) (lf 10537312403)) (node (lf 4228341815) (lf 8412616117599299239990) (lf 4228341815) (lf 4228341815)) (node (lf 6510338139) (lf 1130517865075179532) (lf 6510338139) (lf 6510338139)) (node (lf 3522881) (lf 7010429357724455305228) (lf 3522881) (lf 3522881))) (node (node (lf 2214846491) (lf 100059182432296) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 1035930175722405946) (lf 1630279) (lf 1630279)) (node (lf 6913040457) (lf 138003608223776) (lf 6913040457) (lf 6913040457)) (node (lf 1026906486276390940) (lf 8191102048734865047574) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1597603) (lf 102263910203450) (lf 7453250308979743342630) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 819749695819005996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 1035940071327039564) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153058410315284696) (lf 1130517869235929162) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 6346382602072256233604) (lf 123151745466379) (lf 8781623061066245931070) (lf 6346382602072256233604)) (node (lf 101717107957927) (lf 109958276907060) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587159) (lf 1117015860944126048) (lf 48934106587159) (lf 48934106587159)) (node (lf 3293463) (lf 7305658325498614562824) (lf 3293463) (lf 3293463))) (node (node (lf 12416360585) (lf 7527109337371195686940) (lf 12416360585) (lf 12416360585)) (node (lf 175926223028256) (lf 981884780365398070) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332689952801) (lf 1130525562193559572) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277151) (lf 891809492638416908) (lf 3277151) (lf 3277151))) (node (node (lf 999903581552459926) (lf 1008906378532012072) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1035941177349128326) (lf 8043681241621995257920) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 58830516477995) (lf 134701986922534) (lf 58830516477995) (lf 58830516477995)) (node (lf 9060384808) (lf 7969903249436533407766) (lf 9060384808) (lf 9060384808)))) (node (node (node (lf 13221568645) (lf 918839886160166976) (lf 8781559997477323096102) (lf 13221568645)) (node (lf 97318390292621) (lf 918828887621337132) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 119852807929940) (lf 7449747535) (lf 7449747535)) (node (lf 1153058959936815292) (lf 7231754255613330292744) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1695879) (lf 1026943869403299936) (lf 1695879) (lf 1695879)) (node (lf 16711622839) (lf 1008926169741606964) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769417) (lf 138000521560072) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260711) (lf 909823890879496200) (lf 3260711) (lf 3260711))) (node (node (lf 50031738707987) (lf 9150485866255372320796) (lf 50031738707987) (lf 50031738707987)) (node (lf 1597507) (lf 1035927976967716918) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 1130517865746268182) (lf 15504023779) (lf 15504023779)) (node (lf 3359091) (lf 8191029990041315360788) (lf 3359091) (lf 3359091))) (node (node (lf 11476983971) (lf 1008911876090232872) (lf 11476983971) (lf 11476983971)) (node (lf 4899512329) (lf 1008911876090413120) (lf 4899512329) (lf 4899512329)) (node (lf 61030076833871) (lf 1130512369530224682) (lf 61030076833871) (lf 61030076833871)) (node (lf 864785695783780396) (lf 8191102050933888303130) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 1122313) (lf 109960491614280) (lf 999903582692819006) (lf 1122313)) (node (lf 8707709974640019669132) (lf 981879283881033772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845519) (lf 125351439925332) (lf 16040845519) (lf 16040845519)) (node (lf 3252619) (lf 828744803935240200) (lf 3252619) (lf 3252619))) (node (node (lf 1204243) (lf 819740897712603164) (lf 1204243) (lf 1204243)) (node (lf 9224227824150619963546) (lf 8412553067204515938358) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126021967331868826) (lf 1130484879725854732) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3408183) (lf 7453367386077380771848) (lf 3408183) (lf 3408183))) (node (node (lf 18143888236565) (lf 8265123215508996046876) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734412161093) (lf 900822187169611834) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1130525562596212762) (lf 1892455) (lf 1892455)) (node (lf 3441023) (lf 8191246162823429537812) (lf 3441023) (lf 3441023))) (node (node (lf 125905692565637) (lf 1035940071326973992) (lf 125905692565637) (lf 125905692565637)) (node (lf 7969930299079227113608) (lf 8043699260418551283784) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2007267) (lf 138002669371472) (lf 2007267) (lf 2007267)) (node (lf 9328820276) (lf 891803990382395424) (lf 9328820276) (lf 9328820276))))) (node (node (node (node (lf 1204357) (lf 1035927978913873974) (lf 101166882258980) (lf 1204357)) (node (lf 1035927981061849222) (lf 1026943867054456872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982156300426) (lf 8412724213885960978504) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974951) (lf 1130534361105285182) (lf 974951) (lf 974951))) (node (node (lf 42334217805837) (lf 119855827861588) (lf 972886383511928902) (lf 42334217805837)) (node (lf 12282388627) (lf 1116994970222805044) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229187940496) (lf 1008926170412744794) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3326221) (lf 972852292208558088) (lf 3326221) (lf 3326221))) (node (node (lf 10256632915856606773254) (lf 85769020932124) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 96111964126363120197550110) (lf 918834385179476022) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195727) (lf 1130488178797658132) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211591) (lf 6125012663782550487052) (lf 3211591) (lf 3211591))) (node (node (lf 2080595991) (lf 5637570600) (lf 2080595991) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 981886980462428218) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843817) (lf 134701986906148) (lf 843817) (lf 843817)) (node (lf 85771235967004) (lf 972874286602321942) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 1409359877) (lf 981886982677020730) (lf 972874287676063782) (lf 1409359877)) (node (lf 94569476931722) (lf 9150404810258172526636) (lf 94569476931722) (lf 94569476931722)) (node (lf 130306155323589) (lf 1117004865827684428) (lf 130306155323589) (lf 130306155323589)) (node (lf 1153058410180837560) (lf 1130522267685158992) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 385041) (lf 126450683002891) (lf 8781541999571487998020) (lf 385041)) (node (lf 101717107859607) (lf 1117004865827602484) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 1103458883646619656) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244315) (lf 8781397851398063046664) (lf 3244315) (lf 3244315))) (node (node (lf 101165137297544) (lf 837755299711893532) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115691421873) (lf 100062672371766) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025179345) (lf 1103472078725873686) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391845) (lf 999900281742016524) (lf 3391845) (lf 3391845))) (node (node (lf 10625756967207516225564) (lf 1116992771199516712) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4899528773) (lf 9150485886046581620800) (lf 4899528773) (lf 4899528773)) (node (lf 1630361895557480490) (lf 1130511269750145062) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 119856096297000) (lf 8191327228716233981974) (lf 119856096297000) (lf 119856096297000)))) (node (node (node (lf 11074183301) (lf 1008911878707740736) (lf 891809494651682858) (lf 11074183301)) (node (lf 130303739125901) (lf 981879282807242796) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 7114244180) (lf 6375989319) (lf 6375989319)) (node (lf 210014640521278) (lf 8190984947447971807240) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1140957193) (lf 123154362876000) (lf 1140957193) (lf 1140957193)) (node (lf 34638576050203) (lf 123152416636980) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885001) (lf 1130507969201946632) (lf 16711885001) (lf 16711885001)) (node (lf 3260715) (lf 855785093397463048) (lf 3260715) (lf 3260715))) (node (node (lf 85232590957989897410068490) (lf 918820093004709916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 8043645209526441345082) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 1130493676758532122) (lf 15504007331) (lf 15504007331)) (node (lf 3252619) (lf 7305604288900155785236) (lf 3252619) (lf 3252619))) (node (node (lf 15235113123) (lf 1116998268757737512) (lf 15235113123) (lf 15235113123)) (node (lf 5973286921) (lf 8486484164185122619456) (lf 5973286921) (lf 5973286921)) (node (lf 1958118) (lf 1130525563669954602) (lf 1958118) (lf 1958118)) (node (lf 94567328825388) (lf 1071953478673088538) (lf 94567328825388) (lf 94567328825388)))) (node (node (node (lf 9740205138888510980100) (lf 1035937874518523976) (lf 1071965574777389126) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 1008900881645305900) (lf 7449468971) (lf 7449468971)) (node (lf 5436448841) (lf 136347495776340) (lf 5436448841) (lf 5436448841)) (node (lf 3350935) (lf 7674521149379438624776) (lf 3350935) (lf 3350935))) (node (node (lf 3422773267) (lf 85767544438812) (lf 3422773267) (lf 3422773267)) (node (lf 12685107373) (lf 7527136373262611120182) (lf 12685107373) (lf 12685107373)) (node (lf 794715) (lf 1103472078054785036) (lf 794715) (lf 794715)) (node (lf 3391803) (lf 7453376393276635529224) (lf 3391803) (lf 3391803))) (node (node (lf 1946378253) (lf 8412724189696705167388) (lf 1946378253) (lf 1946378253)) (node (lf 97926681079912863791333380) (lf 8265060181606887161914) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808365639) (lf 137999849668640) (lf 61029808365639) (lf 61029808365639)) (node (lf 9060384779) (lf 7010456384819777716246) (lf 9060384779) (lf 9060384779))) (node (node (lf 125355399856260) (lf 123151745450024) (lf 125355399856260) (lf 125355399856260)) (node (lf 972891882211803272) (lf 9150503904843137646664) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2023651) (lf 138003608895582) (lf 2023651) (lf 2023651)) (node (lf 125353654517812) (lf 1071950177184858144) (lf 125353654517812) (lf 125353654517812))))) (node (node (node (node (lf 1204359) (lf 100062672109579) (lf 972874287541846052) (lf 1204359)) (node (lf 2751782949) (lf 1035953265466703912) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921925) (lf 1026930673317609544) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130791) (lf 1130525565414785092) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321394720901) (lf 125353386082388) (lf 999917876880851032) (lf 86321394720901)) (node (lf 169328347856916) (lf 1035933474257109044) (lf 169328347856916) (lf 169328347856916)) (node (lf 6107619411) (lf 1035947768177016922) (lf 6107619411) (lf 6107619411)) (node (lf 3260687) (lf 828752500516749320) (lf 3260687) (lf 3260687))) (node (node (lf 12282159251) (lf 7379517370382741323804) (lf 12282159251) (lf 12282159251)) (node (lf 105015911309471) (lf 918834386655871030) (lf 105015911309471) (lf 105015911309471)) (node (lf 1008928926708908190) (lf 1130496974890811412) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342663) (lf 7674539165976971395084) (lf 3342663) (lf 3342663))) (node (node (lf 6375596055) (lf 7113965608) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 1008908578226700346) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 827465) (lf 1130511269615927332) (lf 827465) (lf 827465)) (node (lf 9328558120) (lf 999900282413105174) (lf 9328558120) (lf 9328558120)))) (node (node (node (lf 2483134469) (lf 1026922978950807610) (lf 7305766428382346068006) (lf 2483134469)) (node (lf 1417261) (lf 864785692092792876) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 8486511192379956658252) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056429) (lf 1130534363252768862) (lf 2056429) (lf 2056429))) (node (node (lf 81605370723245044590002182) (lf 1008926172627337306) (lf 7969930297422576746566) (lf 81605370723245044590002182)) (node (lf 7010591510958326464662) (lf 125351037141044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 1103466580228128776) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211553) (lf 7231889363602151653384) (lf 3211553) (lf 3211553))) (node (node (lf 118759605059720) (lf 8265006121918684200988) (lf 118759605059720) (lf 118759605059720)) (node (lf 106115557171377) (lf 981884781439172662) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564909264) (lf 134701986791446) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3441003) (lf 7674737324360576057356) (lf 3441003) (lf 3441003))) (node (node (lf 2885984291) (lf 981886979388424232) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 8486421113790339317824) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307430383788) (lf 1130522264866586662) (lf 130307430383788) (lf 130307430383788)) (node (lf 125353654517800) (lf 891797393312579610) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 73735) (lf 105562445267008) (lf 7674737340853250474026) (lf 73735)) (node (lf 103915728511117) (lf 94565114216492) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448519) (lf 1035947767908483156) (lf 14027448519) (lf 14027448519)) (node (lf 17249018049) (lf 828743704423596040) (lf 17249018049) (lf 17249018049))) (node (node (lf 5435957257) (lf 1035953267949748324) (lf 5435957257) (lf 5435957257)) (node (lf 1414164371814563866) (lf 126450951569460) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6376087627) (lf 1130512367248523272) (lf 6376087627) (lf 6376087627)) (node (lf 3457325) (lf 936849886690279432) (lf 3457325) (lf 3457325))) (node (node (lf 120407060603027) (lf 1008892084881096732) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 864793390150582330) (lf 13624729795) (lf 13624729795)) (node (lf 1603336999258325028) (lf 138001058578458) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3449251) (lf 792724803814735892) (lf 3449251) (lf 3449251))) (node (node (lf 55528088969251) (lf 1008916274136809512) (lf 55528088969251) (lf 55528088969251)) (node (lf 119311039013063) (lf 9150593972437638709312) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040902862) (lf 134702926528574) (lf 16040902862) (lf 16040902862)) (node (lf 1035922481624170540) (lf 8781505947684724785178) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 13490069641) (lf 112159246417996) (lf 999917876343980120) (lf 13490069641)) (node (lf 106114751766673) (lf 1116987273641803820) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912858317001) (lf 1117012562409111638) (lf 114912858317001) (lf 114912858317001)) (node (lf 3547567) (lf 6051225685288554807304) (lf 3547567) (lf 3547567))) (node (node (lf 14161191059) (lf 1026906483658653724) (lf 14161191059) (lf 14161191059)) (node (lf 12684992669) (lf 8412580088802280210486) (lf 12684992669) (lf 12684992669)) (node (lf 794709) (lf 134701986709516) (lf 794709) (lf 794709)) (node (lf 3244351) (lf 8781541966586139164680) (lf 3244351) (lf 3244351))) (node (node (lf 103914386186381) (lf 9150611967044938924060) (lf 103914386186381) (lf 103914386186381)) (node (lf 125907840344261) (lf 981886979388637242) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365720846534) (lf 16845832224) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 819740903416971292) (lf 96767089836054) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 30239321546787) (lf 136347495596072) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829040083011) (lf 1026930672914825288) (lf 58829040083011) (lf 58829040083011)) (node (lf 2056403) (lf 138001998348358) (lf 2056403) (lf 2056403)) (node (lf 136348502523956) (lf 891817184522125344) (lf 136348502523956) (lf 136348502523956)))))))
set_option maxRecDepth 524288 in
private def p36359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45228c7d0ff1c55456e35581169bbb03bc07a91691ab5241e03a8003022d1c963928ddd231e456c03586410c7618e415983290426032406881ad034a00bc0e38187083635f46ae8d011b32371c6fb8deb02e2139412089068e4b01ac39281c7233546de8d880bea35b46b405f51b58eae1aaa8d9c4b91a8546c635591af8eae1a728d6c6710d3d46ae1f0857ea353469c6b7819f1a65469e0cb819b1aa146960038398a34716b46a651a1810e02246ad519f80a607c28cec7630d4d1c96392806b2337084c1598ddca2db01848b6519780c200e406e8075017e451e8a38682a32b12e408e516f80d60acc10947258c8218fc0468e0904d219ac31c8019005e461c06280d1031a06b405980af083610740b68dc7005645a4044916f1aba37dc6f580f508b613942d684090e4a054a35cc7450d71461e320863d0c760c9419482b3069945be31d916f06520acc15e8d42a2df06a46a04d9f9b3e331c1dc8da29c1318ec8c3466b8c8218fc31d916f0cd602348ca914f1c1209a48c3c1cf047938268a7915d1c11011e0df8089087210bc7108e35008e0d4c0085167865606ca8aec63b06720acc191514fa32a36ac6e1821f229e46546d58dc3037a018c335808d230e45bc31d8dfb049e3764044827322ce45741948325054a0ce410386cd0eae45c434e80d3088e02fa8aed16f0cd6093c6ec82730112018c31d81ad1c7e450405f869d0cde1b348a582a522b9459e6e1916f0cd637ec1278dd904e646542fe860103b236446d581bd011a461c31d80dd01c233b471d8049232e06a40d28d531ae203d48b3915da2ba0c8a8b3c063054a459a8ccc6cf0ce319c43568116a32f019c31d86010bfe17f42fa8329064a034c19c845d08be43741628369023e43c28cac66b22de096c6fd519186560a94191515fa2be1b228bfc197022d45363b186c88cd719ac06491948cd7344c6c880d9010a46446ec917f232a03340d681a9034a38fc6a98d7102e203d40309141229a45ac05f82731b86084c15281170d4e1aa4333866b0d7a1ad40da850f02a546568b7918f0c7646528bfd16f231e18ec8bf9195a2ba0c928bfcd1322de364401591691ae205c48c88dd90c8218fc13781c71b8609cc031802f01b24534042863901a206b40d4841b1c7e354c71a914101ea13948bf51938eca1ad28c8cd1322de463c6c880d9229a021411f863b0c72092c11e8dab005600bc01f91691ae205c404c868d0cce1acc8c8832501a206b40d4841b1c7e354c71a80f509ca054a8c8d16f22ba463e320863f231b18ec1368271231302448c4518b84e246260e4823ca30f45bc31d80c5064a09fc6fd518588ce148a8c1c7630e2946062258065033602fc34c869d0cce19bc394871908fa14341cb517f82a602fc8bec6b522f71d9434d516fa2de3822392c6b90e8a1c928b5c0f500c245aa899c6410c7a18ec89951798c760c94069832b088e45de0d980bf228e1af28bac63b0c7245ce0478166a28b45140b8808d1a2545c630085f500d201ac162913ca2df18ec6fd8339064a0314140516d81ea02fc8b5c6990d361a74333866b0cde1af435a86ab036a054c2868118a2d306943795167822e081c8b2c6ad0e8a1b3a8b1c11700ea4586353915f8ec61a0a8aec3391c11456e31d9159812208e28abc0e11c7545562178416a2a71db439ec7670e79454636880bf0cea1a828a4c63b0c7245220f9c1f3003207ea8a7cd91229b063431d8639031e06446b88d53011e45228a5c1c1040d4526080816aa28f1d8c34c514582da05bc0b88d311a26450e02880aea28318e422b8453227f38b487f8e34a27b18ec0668328a2771d2c6d551398c7644de0628328a26b01ac3a5c1c7042519f633e874aa26703a41a68324a263006c897c02f03e144b602790dca257038c04046f38c7618e4377c08f02d51a0623585228cff19fc379467985ba1bd437b86810cf21b8c3779115853a087c15541d3a22a1bd20e8c1d103a61822894c2fd221544868908768a24f028c22251258c22195a891c7670dc919ee3ae867b0e160cb2890c6810eb218aa88fc6210c16197c1668632a23b1a04383511b8c36195a88cc7070ddb1dac37646e78dce0cbc33d870aa22f1da488ac76b0dc5444e53984ff14b5430e2e5839521851d4e3a985e8a22318ec17682ef053208da887c75f0dcd44360eb8236a217028c0c351098bfa17bc86744978ed21dac3a3448d891a031c24b51078c360c341555105802e00b41c351038396072487d5101a1f602440e48236a1ff024c232835f08353116622858b0b3a312a622cc470b26311287ed0fd1e0a0ef477d46378cba18da87ec3d107823be2178c63b05ee0bc287dc63b05e143e617d864ea1ef01b41d350f58e3643ce3a286aca1e3032c0678030839b072c0e68608a1df01b423283a6a1db01b4317861f075d3dc623780d29e9f3dc47a784b51edd43ae32f8636a1d3134431b50e78c1618da872c06701d20202871c7630e51438631e8546a1bf14ec32750d799c61394675451d81260d6486b451b8a3a034428d50dd80ce03ac86dc3e701014366033845f07c20ea286bc42b08ba104a86ac45f07c20e9a869c5bd0bfe17c4868c2ff0c9d433e17e864e8e6f1d9c39b50cd8906122c06950cb8caa1d64864c76b0ed142c630a862a8b93171c2e480bea14f42c485385792089) (ReplayFast.packedGroup 6 0x45243208b0324b218f4180834703ca34bc189927305a204d471e41e58c722cfc2898b3683bb0c3c1888639167e45240ee81e5034e3544328850f24c6354a0f2c63d0c822c0c92c830124ce0d220eec639167e207c40d9149011e18f43208b0324b20c041a4863b1a722a340ee81e503c228d493081670de6062c056802d01de093c58f84191a7a353411783fd0ce71b6400887310ce549868a49260a4f7354493cc6511aa549de12d8284952b19e4423830f1529451e05f914700ed49d6546810b16552a5693686791606496418086410c7a0d1c6aa8d19229234d41898a95198949c600b80491627062c0b44a959a3218f4168813516a6363459584ab099613346c18b45152a2c4a189c0f10c8219e458192590c7a0c041a3884706260c4440f881b24da26d4037811705a204e43568a8d16a612ec3a2828f0c2218ac36b875b0ece1b9437b829d05c207740f0822ea4db19e4423926d01f61bcc0d39270a4e733ac31c8b3f0ca2143c6769263a4c62d1259bc30f166d49c63208b0324b218f4180834705a204cc1878e3d8c722cfc5958b53166e144c2608e3c9b7f18f42a18d3b1aee37046df926f896614b4642526d8cf20c04581925924d63304423926d061e2072936c9b5044608846ab874b1ab149ae320863d025e0d1a934c6410c7a04941a352638c7a48f42a2526181a2069c6a890db8ca22e462ed8d52952b0f9c2a348478c7618e437acb9709f22e1a33cc9b50cf22a544e28d610c7218ec424811324c2349437a816b002e059c42386410c7a498c7098b870956382c5c88b9f031604e42a380e321b52e4631d84bd1721498e31c863b172e498c5cf850f0a363852931c63b09aa134c5d485ab16dd1bd631c863b0dea2e5a930c6390c762e5c07d86f30deb069c37a8e14952b19e431d8a9524c2491c31d86411a2e061449b810b170d49869188d5f16963572645c641018a49841404b4b8c760ce419146f58a262e4233cc679151a19e44da85ed0bfa18fc14782dd0dea1dac371829d03b6079c2b38b4a8cf318ec6458329191606940d68d6f0c3626d431c86789917322c30d89b50c7235846f09267034e385433cc67924c5499e04786390c7605ac0b386410056005c07d926103e1499629684b30a16150c642526184b6062a645c291136a498416e86f50dfa1dac38886e30ee60a740f3911b0bda17f431f85670c72326c2898c8aa4c3499488d92610ed9499631c926395a2144c56552618ece1bdc9204679852219e2504c2cb058527563af875c938b35848a48d44936b18ec4e286410c7a28241808309061e27544da925f85960d1a91fd1491abd282631d89c50c72284c50486190a26195c3b687670dee48fa92ec28f053d496e20d8e0ea4a308f46e54b03865618ec5819250a4b318ec5818b5ea4af35646b086010bea18ec69982c905522c0c57952558672357a581c30f06122c0a88ec2dd065a447437a525388da176a928c30d15e5493e30c85110cad4936147829ca497383c22a8e16a493023c31d8238a48f0694194514983464522921c08f0c7218ec9215245811e18e431d8035006e3414692924381f605ec0b4524185220c3c16e523f85ba0a3c4cf523d88c6176a3b4c76b0ed2449291dcd5b0b5a35a2899c0c52265435e86b8cc0a47311bc2ed519588c6034a6eec0611bae373c6ee819f232948de1aa8010a46b48a4194520788ae114c90352338c7606a415a8328a46303ec8b4522f838e07c28a1c0c50192450a916d22d245e33bc0b78cf2a45f05e40b88d16a45b34646aa817519e9489e31d9226a45718ec16882cf064548a606885daa44f0ca41658324a44b36240c88d4ca4030a3c90051f7a3ee34cc0c78d34a44706346bc818f0322356c8a48d3c8ce319c42ea5221822e03d40788d168bab018c34f86cf017e1754107517b817e45ec369521f835a148a895c45908aa113c223806723f21b246868e2f07c20124895521da3f200d403a521b8c72374487f8dcea43318e420b91f9083a485e01a809aa42b07042bc820ea42702fc8d7914aa423045c69e520f8eae1a1a906c63919c643fc66f51c18c76020c04380891ab236b40d291c0a41716b46dd466f8cde456a904c63908aa1164903cdbb21fe36e2902c061017e46c408e51fd81de03d48fe52038c7212e42918dc0a4030a740e982dca3ff1dac37a51fda2d235628fdc0d1065147e631c809321fe105c685842f1c4947de0c881971aa947d62e58b4ea3e71b9414e51f19b7615e471151ef8eca1a3a8f6c6391ab235a42bc90ff1acd47ae71291e31c7147a602980ae8d971b2c8f3c7650da546be8d786cca3cb018c8e551e388d647128f0c18f02e202fc04d91df8d321d8c34651dd811a012405751db8c7617145d251d98c8246960918184a2ab1904024804b0311199e01a867500f20824341800f0cce1c541cc471d88ba4552364c45508b2388a33bc71f017e19dc35146758d921b4433386750d061c748d251d78d3a02fa8eac0bf0d321a74333866f0d061c648d2d1a500f1474e05f83990d3a47463ab8718a39f018c0328db8a39b06ec11e51cb838208228aac08d0c7245528e4c355238f12e41cf51c58c72148a8e1c5790731470637991bf805608f28dec0630c76081c8a581bb047a371a8ddc63908aa11648dccdeb21fe379a8cdc5ad06aa13942055149811e)) (q (ReplayFast.packedGroup 6 0x33d492192891a3235e40789199229500266458e3d04f202ec0c680d100be35b43a2869f0d9e081c106800925294ac622d91409adb322c71e80bb25624aac6b651afa35e08326b6c0d11ad94ac664580bb2292069430085f503fa0b2431c89ac9c7b02ec0d281a7031a032402f86390c7649146c08e1501ba01d434186870ec61d5c35386c1022e046c07785111c794abe31c863b06122baa956cd8921fe361a955c6c30d5a0634064805f0c7218ec08b811b01de143471ec16902da06d2645c0c5051208748e381a701a20cac6458e3d255636a42ed86511b554aae0d392631bae498c06885db255319446ec52a19af2498c6ba51c7818a037406b8d7524ee33d271ec0bb028616ac0d3818d01a2017c2e787450d5a1b0c71e83ff831a032402f86390c760ffa645c0bb028616ac0d381a5031a0344064805f0c7218ec6c08d9d01ba498c6e585cf0e8a1ab436183ff822e06cc07792a08177050c2d581a7034a063406880c900be18e41ff82a90176360470a821d0402080c06e8de11b3a498c6e580890bb6385c22d85ad017e383c34e90ff08361d5c706834f0e32471a1ffc1a52292459c8a48c8b19e200d40d38d51253e06946a282791a6a03740c6805f254a02fc34d87650cd21a643b186bd0d061a340a185ab018a032431c863b00ea07fc1ff816902da06cc04c92a78656345611f828087ff452469a80d1019218e401680ef01f6106c0088d151a9a0ffc0bc809a991745240d38d51253e06946a282791a6a03740c6805f254a02fc34c87630d7a1a0c9218d15006e01d410e8d39191619e2952c089010a34f4951d28919e14a7e31c845308ae353487f8d4a81770694064805f0c7218ec15492451b02037403a86830d0a1d8c3b286990d4e1a3c94f80bb04e637846e59249251208f411f8d0500560264950c16d02d14a7e0d28d8101ba069c70a818d00be18e494f8d2501e2046425c8e0d21fe383c0458453017d4a7e0d28d8101ba069c70a818d01a2032402f86390c76490c07d8d0502d202140b680bf08a6113422b92191c1d459e6f082a91a81322e0b69149031a34e469a916719154a760c680c50c8218fc1378d7522ce0a022e7c2730382022434f86cf017e083c2b785cf0bbe450471f529b8c76491a94cc0f5032e022416b82a902a22dbc94bd1b50d6d366631d8d992312371a94ac0bf0ade116c2ef9140a5274a4c6b852638392498a949c2d71bb14a4620d8deaa51f0724136471f8e0a1c7a946c0e5251236b413a8db525170ce41445289811a18ec1278238a50f111c90492858bb6370a941d1df017d4a06029825324ff07240f8527d8d3602fa8bec2d7017e45f40a850e3817e11f48718698a4eb03746bb527381e603c46ac91491a7549be6e382d71bc149b60488e0883cb0794199526582da05c433c8d02a4c718ec048824b047545be0e3916ea4af015c917520185ae054268dc05f01ae4802677c035006e346c67786791a45480604c8077176b483c3484b6f81ea045a550c2d7045926d631d875d834a0c9237ac5db1bf51b96044822c8b5718042fa89b5036e206c8a492650b560b240d29267044236c22d5c9b5036e495c40d926524c64804037911d059649840fb85ed0c7e17f42b286112292023c31d806b0b561b9431584bb027203ec018837b16de2ed436c8aae8dcb1d6c3ae87670ebe1b943858aa1065a18e431d83090de92a8631d8b5f249a2a82932d2571036452469c9265011e06dc15289b500be01bc32086010bea18fc900911d1aea03740c8926f0592382413792431a3600dc07881170d4e1d8c34185ab00ed499692b881b036e01bc932911d059649b2937c1a5244d49b60b38d98a3e71d9c8f94167811e190431c863b05020314072816724d31bcc07d818aa4cb206c0db926103e2498e8a486010bea00ac0e391690591498604786410c7218ec00b805700a62c4a92bc22313694886184832ca403206c0db806f240244741678ae2a40306dc40d806f223a0b3c165863b17d21b645d451e984de0394144511da29218042fa813724620b0a71ecd8f1adb194468bc5db1b211bde3b386f6966f017c06e81910366045c8da86c0946b0314144481b90363572504c6390c7a146c29184830a8d250e31e92649037250c92a8943036e18042fa8a091286206c9348d169287250c40d8d170266357a4a1ca3512852a56036845f151b0d5c1d34a359ada18f431d8d55064a06a40d68d331ade150c93749439ac20a246b6863d0c7603b46b58d550a8e14d45cf830917b9211e6ab881f81ca096c140481b9abe06dc6aa881b032647dc15a8d60903735743208109030a357c0db82cb103648b433c8d5701ca023415288471ac2250c15b8d331c120a0403092211ab6468411f86ad04ea06fc3a2881e928706dc6af82cb136a356492b821d122f04a466048479aba190408481851abe06dc165881b245a19e46ab80e5054a0acc15a8d591a660a0403181bd244208fc12786ad1ab646843a28273103f1b5c117481b8c76245c4a189370db30a3c184911c8cf30234072825b23d107964ea870a83bb0c2490041b7908e19e4187864124da06dc0c28d1724ea24aa0dbc1e5034e1bcc077808f0c7218ec0b3816d136a19e4423926d152a0774187881b1606064c08b86a70ec61af40db83138a4a146a0f2c9b50cf2211c93681dd061e) (q (ReplayFast.packedGroup 6 0x89c10682731aba4a246ad422780120874185421b82da0374004818d00be18e410d87450d5a1b0c5b7811b036a35a429290ff0a36359c25c8d6e84370374344822704350c2e4238d5c844f1a7c3208009030e03740c680d10192017c31c863b0076089c87f84170e3a10cc0568e1b1c3a08e42258dcd04e602fa113c039044d086e3208009030e061402f806f00ea01dc10e821b044f369440f8dea8437014406880c90c7243fc20b841b0866367c056912e822b1904004818702da0374089818d01a2032402f86391ab2021c07a8b6f0d4e1ab435587630e8a1d5c341869f0d6e05440a981151b7643fc20b871d086636e46de8db7077e00ec03b4115810e063430085f509ca37040d682c91b6a2c0c1828403017d00260c680d1019218e430085f50c7645240d281a70012173c08a821b059249d46da8dc11aee4adc94a8dad249208f411f802b005e05a420d816d1b76022c11392af1b624aac944874519f61a4c04c4227a56e49d40d98b370d8649cc3a28d1d0d26490c04c8cfa8437173c0d380d124da086c1859279044d0c2e31e8089010a022c6bc8cfd1ba2486c38e84b90a8a374c29788ae844f49b408a85cf034a063402f82271b9635e406e839b017e1a7418587570006456a1cdd26d01a209f42ed8dd88617173c9368d7901ba086c08a818d018a032402f86390c761a6434e87630eae1a3435e86ab022e0ffc077832b02d2371c0b68281073608fc04c4227861604542e781a5031a017c1138003248a045c13a91b6844f0c2c10d81150b9e06940c680d1019a032402f86390c76089c0b4802b005a03bc20d81170d5a1d1434f871b017e09d413b82151c1e385c2b7857d23923832185c0d70615089e1138c8b034a089c930816d043604542e7818d00be02fc34c869d0ec61d5c35e86ab0236458c6be526184ea3782113c16d043606940c680d100be089c185839b017e09d413b85db1c2d465e29784b917190e6e08a85cf031a017c34c869d0ec61d5c35e86ab022e046c078839b22c714440da439b99ea490c68c430b828616ac06880dd01be362c67a871d25663622113c16d24da050c2d5818d00be025406b830b047e089c12080bf0d321d8c35e929d038e49840f8430b81ae086c08a85cf034a063406880cd00be026468d86910d1e0ec43ab87650d561a6c08d80bf097209d413b8e0d1c2e15f41d6421ba4da04542e781a7034a063406280c900be18e431d8e151b1e375c06e808904ea086c05f86990d3a1d8c3ab868d0d7a1aac1ff8117065603bc00180f11bee05a4697828102da490c11f80991a21086e0d380d10c724afc71990ff1c5611642ed8e3e822b173c00481a7034a063406880cd0192017c31c82a50616370470a8d8f24da03746eb808904ea458c6d48039037e4aec8cb80750d061d8c38a8665257e38cc87f841b1c5600bc1a783590436004470f856f022a0ee41cd52bf81a2114422a8e2b1c7e4af62be85dea5770c2c0d382a5001237048b182231b51436e2d68e32861700240d2818d01a2032402f86390c76436c93a8db51aee481c95b92951b5a492411e823f005600bc0b4841b02da36ec045830b0eca1a3c04c8cfb25734a246d8430b8d361afc05f830b03654a560049207034a36d493a81430b560634068805f011209d405f869d0eae1c6494a8dbb0b5a4a1295bc035006e33ec9218d1ca52b002490385cf01a2032402f863921fe106c6dc834f06b212e41cb83b91b6d481e31c9206a1b7034486d927988b6176c8a050db834a017c86d87150ec61a0c94a803924f24adc6c05279a52a00e486d87150ec61a0c936805f24f235e495bc0dd044601d295ac27d1bb149e686d87190eae1a740a185ab031a034402f808904ea02fc06e9279256716b468b5295a1b61c643ab869d054a06940c6805f22c64a546ce8d75011209d406e80bea54b0344064805f00de18e46d290ff0836368c1a783590972367c1cb5295a4da458c6ca50dba1b649e693682a5034a063406880cd0192017c31c863b042600ac0178169083605b46c48e0f1ba203740448275017e1a643b186bd061a06ca86dd26d054a173c0a185ab034a063404590db0b5a372c6bc827d22c646666ca8223232d458e066874aa1b70a942e780cd00be436c8b191990ade472489d857d0e96368a89dc2a5019a44ea8ccc0d1019a086c2ef81c71b55458e045926d0b9e06940c680d12332177c045926d00be15bc8e4857d1c1a361c8b18dcea333385c6c88dd922c709d48cb50db819a017c1098219038e15bc8e490db044636aa86dc57d0446368a71ec3b9073135b62b782148b9f45240d38d51034a351406890da81770cac1444009834e06948a4818d01a2017c05d80091a6a35146a880dd04f24a7c2e792a5017e1a743ab86cd1ada087469c92631a7a0704107856f0bbe49e26b6c0c90c76452c10391cd1a79173e8a48d41001300242e78c8b81ba35f22e7c009017645240d286010bea07f416481430b56069c0c680d100be322c10e8de11bee35f46cc85cf0e8a1ab436192ab255e0ffa645c0bb031a38f413c820c920f032431d914b040e47346bc420d80be241c39886d1040e002c0029162801302ec0d3818d0192017c31d8c8b1c7a09e41068009120e1cc4368914b040e47346eb490780be1a2c3578906841b322c71e82790176063402f80dd01ae) (ReplayFast.packedGroup 6 0xc04320863d06921a1a2eac0091aa90ffe0048d55043a0aa413c818d01a2017c0438d7d238e4a840e082d7062e1bfc38087570e8a1b342ea820f07fe364257dc00115f6360268ec5ad1b952bee00080c51afe4a2c6be49a3835a36020ffc32b000203140ff475187520ec403c46d78ece1d442f446a78612268a343c087055209e40c680c500be2dbc35687450d9e1b5c483821d1afa4a8414083ad83820b5c185c23f045907fe1448d7c822b00046bb4033861a4aba002c6390c762bec1878b56800304540198001000a07fc1528b4b1b6507fe0028115006600040d68dc1240e47f48e080091ab203740c680d100be2dbc59b86ad02e21d1467d869f251202fc6d682772509001601981151b6200060d680dd0012063406880c900be18e4002830b0d4e347436086c30eae1d1433686870d561b3434f800100ea08040ff8d5d1bee021c07a80bf0022114c1a79290800303740c680d100be0004001803502320eb41008df7017e12e4226845323f237aa1d6c0dd01a2033402f807b076236646fb8273239612e42b783ad1bcd34760c680dd036606e431e863b000a0a94191864106160d340d680091aba37dc0b7852d1a4604cc6f946a786160374004818d00be367c34186870ec61d5c35386c1037235740d6818d01ea04642888df68617001415281ad01ba00240c680d1019a017c5a58d5f1c0e021c07a830b1b3600e40de8d9f0d061a1c3b187570cca1a9c3608011023206e41a784b9096614bc6ff8e051c060f7c1d3430b8012357c04380dd031a0344064805f24c649946e481b322d609cc36180bf0e8a113422984570d264864700400580120c2c6ae8d5f06720012185c18d01ba017c04380f516de2cdc35386ad02da05c43b18745000a1a0c34f86cf1b3e0c2c19c8d1c9b3f017c10e803900e9347668186791b3500ce08a80dd0012063402f80331a3a35846f080f516de2cdc353816d02e21d8c4578d050d0601dc33c80391b39347668e8033022618042fa82c9022a00240688d9f0b56176c2e28d709b3f063406e8279041a0874068805f0c8218e431e808701ea2dbc59b86ad0d561d143ab80050d3e1bfc1a480bf062e176c16b8149044e171c59f4d1d8066044c00481af022a063402f8d591b6a2dbc68e86ab19f61d5c37f92b91b5a09d41cdc2d7062d00ce0898009035e18042fa82c9022a037402f80331ab236d468e8cfb1b3e05b41cd8db50c8218f41a49259245217146e14d9f9a3a33ec0048d5901ba063410582d7257236b268ec0091ab2021c08a80dd031a032431d81710366082c36182d70e8a36b43498239047e00d404c439b810e063406892890cf236b46c9827505ae06fc105816f1a3a450c11f822d0bb61b4c6e18765241249f2105c0f5010e211c0a84033801203740c680d1019a017c320863d0552358470e808701ea00cc0b68187041606cc1a486c10d864a243ab87451b9619b434386ab0d3e09cc08c80bf073601dc00883b107260d3c1d38e0c8737031401c92771b3900ce1548e1d022622bc0194115822618ec1958115054a0c8c1cd82a9041622bc70e80338066367c01a80391a0a367433c91669b3f00246b080f5010e044c0d780dd01a20334064805f0c7218f403b86830ec61994008834f0836146c707854706a60d547058e0d07b60e9a019c8af0012358407a8087022606bc06e80d10192017c31c803300ee1a0c3b1866500220d3c20d851b1c1e14946cf4033818a03240198035007634145468e0a9b3f00246b0808701ba063402f80770d061a1c3b187570cca1b0400881b506a6367c7054e1d819218ec0dd81c124a122be0898009035e18e41d88e1d1c2222bc70583cd1c2614dc28d48af8012358407a8087022606bc06e818d01a2031402f88af02321a9c3b1868d0d7a367c0da8525091e107421c92171a09367e06280c902de05c46928d0500a22a3621c80b0915f034406686390a3614dc70984b5151a3832105c0090c760a9419182a91ac203d408981af01ba063406880cd00be18e40b688af036a1b043ab86870d56082c08c83b10a36387470885371c2612d41e68d9e9c3b0ec406880cd077e0f246cfce0d151a382a457c0090c760a941918113035e18e4189420b8c8200240c3816d0c760a9419182a91ac2044c0d7850b01ba017c03b80390416459a423c6390d6a1d9435f881f862606d21cdc32b0c7604541528323061a36d208ac32b01ba00240c680c500be04540028d59010e2dbc35386ad0ec61d14346869f250e02fc40f8d93007236c46d98281251a08fc1cd8cfa903f00246ac8087065603740628db10cf20a0467d823f0b9f00d41cd40058012031400282891ab900160c6800501ba017c0438b6f0d4e1ab43b187450d061a7c3678a351a020c2c01a821d00e90ffe2b785de873705c404c42279bb2498c6d5400581ba0634062805f044e021c5b786a70d5a1d8c3a286830d3e1b3c002821d05120c2e0c680d11b32070413980bf041e46ec2b7821b8bbe37ea08ac32b001219040c38115044e021c3208009030e017c0c6822716de1a9c3b186830d5a1d143678005043a1aac3ab86b701ea05b410d815302a213941058d991bee08940d6926e84174a2440f8da91b2a06b494c8d9c800b03740c680d100be083403a827304f6001401c8d9904164a242b785df1bb1089e06e8009031a)))) (q (q (ReplayFast.packedGroup 6 0x2fa8a8ce3d0012000493691a1031a033402f8275017e45046b18d07006a47846c151418d3a1d5c38c834f005e017c1dc8d6d073144be15282129c7b48a41c7800124da00240c6845908ae112c2e78d711bb219ac71f8e3b0e3a385c0d58d1305ae36446a98171041536de20d8dd09a2f268c6c746f5a2ba350a10dc00100120634068805f1aba086c6f081a9035a1c946a08df70bbe4af407a856f1bce0f1422b84b9023243d41ce421b81a2086c8dd86f4843700049368dc70012357416b80d10c7218ec10d8de721fe37ac95e8dfb172316b437f4afb84ea0b5c006800f02ae1014119421b8012000493691a11b8e09d40c6805f017e1a743ab871901a2032431c83c504360e641a783552521086e068856f0ae2086a483c05f23a91d4687f8e328dff138c5cb46c98972481234ac00124da372c00491a101a2032402f8639007206fc008822f069e16b492d45cf8d9238b42288e3488b738540d58d4487371a6405f400181a2176c000407185ae2e4a000c001035201c408ac11504f609f46da41159b8609e470b4071873600040d4811500120634064805f0c7601c46e18d711b22385c71f9141010e02fc34c87630d06116c6ec823d0392367c6d5445b801235c4043818d00be450405f869b0eca1b4c35a80d1018a032431c82d7038208b411f914502a20554006800309ca38d487f8417083638b420e835923c2388468983b90e3a460471d4071873600040d48115001218e40388dc11c2a35bc22d8dd705ae173c22a84590d0f463c71945cf88b6375c0e080091ade021c0c680d10192017c31c80bf0d361a743b287570da61c6411985ad1c6643fc20d8e2b069e0d642bc8e3d1c3d116e0048d6f010e063406880cd0192017c31c863b047a00bc0dd81c9083636a4719821d007211542e480bf0ade15e434c8e2b0ec61a1a038c39b0002173c03886951b621bfc22d821d1b311bfe0de8d9888b7116c0c6805f010e06a42e485790ca215bc06880cd019218ec7068dcb047a00bc1d7469580123572038c5cf001201c46ae45cf88b60e6c004818d01a2032402f86390b9e16ac6ac86952342356c91d80bf0b5a43fc20d869d23da359c1a783590eae358c38c8e3c8d2b00240c680d1019a032402f863b047a4a24931802f037633cc6ab8085006a087405f85c90d3215bc2bc87631ace1a1e34187508b9f116c1cd818d00be021c05f86990ec61a0c03885cf1aee367c95045cf88b60e6c0c6805f010e02fc03886990ec61a3400081a90ca2021c064863b1b9608e4944823f0b9e3412201c6511b9501c622d839b031a017c04380bf0d3a1d5c36687190d361d9439086b50d321d8c3468001035203440648639080643fc20b841b083a0d3c343835908e61c7434a86ff00e2342c0b892188dff021c6db8cfb007605c404d4071810e017c2bc91cb073201c41dc91e11a0d1a5602f8d771b0e360c2bc8e3c8d0f03240688639000206a422d818d00be021c05f869b0eca1ad4390840308360d3c87f869d0eae1c643438d771b16361c1df91c28d0f0004064863901a206a422d818d00be021c05f869b0eca1ad43908403082e107487f86990ec61ca43288e111c1a14bc1df847c8807021c22d818d03fe194470784e50b5a100a0ffc6390c7607fc6c045d58b5a2e5a1cdc0010352045400486390c76037406b80df1aaa36046c78d911afa33d46c592890e3a35e40ffcd8905ae16b42728b96800304540008009031a032402f863b1a6634ec6a8808707364a7c0ff8d3d047a00bc0e48d39043a48a46a9827b0baa172406b92a31a81175606880cd0ade15e41d78d4a8b93454410441ff800203445c880011a7609cc08a8d51253e00246998087031a017c0ff8d4d09ca16b469a80dd017e1a6c3b286b50e42100e205800d02e6054a0ffc0091a66021c0c680d10192017c31c90ff0836352c1a783590af235241dc83990e321d5c34e80bf01ba34d208ac001001218042fa863b035a06ac1648d451a6634ec08a821d1a8234e49318d3d05ae48a46a981ff0406173457941ff800206ac69d81151a8248a40048d33035a351410e8d3924c634f416b839b010e09e469a80dd031a017c0ff83ff9aa618e42fe85f50c7608cc5d286d30b121d9487f869b1a9a115405f41ff8356000491485c51aa5045600081ab1a7606b46a28d350c0217d416480d1022a2c0c0198b9107360024699808704f203740c680d100be07fc36887310d421a2c05f8403089e116490e8d4c83ff09e41868206822b00040d58d3b073600246998087035a351413c8d3501ba0634068805f0c7207fc104856f0bbe35046a985791a9643fc6a68455017e1a6434d87630eca1a3436981151a7a0b5c2d682328737032431d81bb038208f469e41ff80be00040d581ad1a8a00246998d3501ba021c30085f50592063406886410c7a1b4439886a103fe0d2492c85c9172107fe0d580011a6a03740048d33010e34ec0d68d4504f2063402f86d10e621a8405f86cd0eae1b5434a80d1022a34f40e082d7046617445c84115801206ac69980871a6a0374064863b04724a2411f85cf19e100060c6805f000204540ff8afb04f20aa41ff85d51a2e035c343890719ea1b3494487571af21bfc1cd4d17831a0aa413c83ff0baa021c068805f120e1b4439886a1017e345c702c63908aa116495646878baa) (ReplayFast.packedGroup 6 0x5140048d27035e373433582771c7a46840c6863909ca34bc87f8d8922da3532697c0bb0012000493691a1031a361c8b68d4a951b0024000926d234202ec71e818d00be051469381af1b9a19ac13b80bf0d361d94369863902da05245468d2f1c552a360a4816d0012000493691a1043602ec71e818d00be051469381af1b9a19ac13b80bf0d3a1d5c35587190d361d94369863909ca44fc87f8d891a9a05bc0b88d2b1a1a19e48a1823f151944fe0a3818d1a96144c8a84dcd8436000400481af22ba02ec06892bd1bfd349e00080bb1c7a49b40a280092342063402f863903521a5416b8275017e373434d87650d6a1b4c9148151001608cc6938e2b1c7e43fc86d4d278176349a71ec0d10c72176c9588e2b257e1d426e6c16d000249b405d814503521a5413a82d7001246840c6805f0c7202fc34d87650da648a46e68e2b1c7e34be6c790ff02de05c47198d2f1a2216b48a1823f0461373634a8d2789ca1944389c639227d1a5631c8e0d1c2a43fc2728e0e828b486c2728dd681770024000926d2342063402f92291c7a02ec6b88d5b0e2609dc05f40bb817648a4000926d0c7218ec0a28695172e349c0d68dcb1c2e48646a4c5ad1c1d349e31c81450c761a545cb919b245200240d786f58b8a19aa34ac145233602ec0c686950dea06b44d1820b1a891bd68cd8e3d24520024000926d2342063402f81af0cd61bd405f82771b9a03d469e46f59a921a568cd8e3d2452051c34a81ad1b9a349a0a2c145233602ec71e92290012000493691a1031a017c8c886f5017e494431c81af240e19aa37ad19b0176086c004800124da46840c6869b0eca1ad40a980f50dea35128c8c145233602ec71e92290012000493691a1031a017c0a79191017e3734928c1ad243b372c13b8e169b9b00049368009031a0344064805f0c7206bc33582771a7a375c25c84e522a23744356841b0e8a0d3c1ac871b072e0ee46e651918176063431c86990ec61af46a4881f1345352634e87570d561a643b186bd2336086c0008009031a017c31d81af22ba35fc6a49141836646445b74d49a33638f400080d1019a032431c8d5109ca353420d914106b235228cdc0bb1c7a48a4004800124da46840c6805f022606a422d8dcb1c2e09dc05f869b0eca1c8490c919b1c1d4866004800124da468471e818d00be02ec9148e171b9609dc05f80d1019a032431c8e0b883645041ac8e0a828b05240a28695035a48a434a866b0352000493686391a4e481e13b8d3d1bae12e42e98c7c9a4f1a540d4821b0002457471e800924da46840c6805f017e1a743ab86ab1a86454425c8e068d2b05b405d8e3d2452086c004800124da46840c6805f1b96385c6c0827702de05c405f8d251a0a1a6c33c91430eca367411f86690da61a5205dce3d24520024000926d2342063402f915b017e02ec3894d07a342341c0ab80f524f5341e94982d706ed2a36004800124da46841168231037e36ac6d485ad25491c4e71e92290002002406880cd019218e48e3841b22820d646b140bb8012000493691a11c7a063402f922922b602fc34e87570d561a643b186bd01762a346ec87131af12a3605d8009000249b48d08e3d031a017c914915b017e1a6c3b286d30d6a086c06282d702a2002c116823f050902ee004800124da468471e818d00be48a48ad80bf0d361d9436986b50436031406680c902da13f405d922d03be0b5c8f68157001603cc1168d27047e015405741df9af205bc68f40bb89fa05b40ef8009000249b48d08e3d031a017c914915b017e1a7c3a287010d361d9436986b504360314064921905ae02ec0ab8d07001a002c546822d047e02bc90383bf1a1d48660b681df0012000493691a11c7a063402f922922b602fc34c87630d06086c6e98d79077e05c467e86791b2a00e403b5217883a11f2185c1bf0615454602f81189a0f05c46bc8d75037e09041164a8d800249b4914915b1c7a086c00491a1031a0314066805900a233f48f68d0681770004936915b031a031406681c70175077e004800124da468471e818d00be48a48ad80bf0d3a1d5c35586990ec61af48a891c7242e37646e88d792302077c389d16b06ef19446eb41df86aa1a6c3b287210cd21a643b187130d0638f410d8009000249b48d080c50192017c0b6816f0cf2347c6ca805100722a340588dcd083a0ee4203837700f2051c0ef8010a42f48a48a891c70012000493691a11c7a063402f915b017e1a6c3b286d305ae4864116823f242d48669149151238e0b5c004800124da468471e818d00be456c05f869f0e8a1c0410d80c5019a06ec936915b0177084c15280bb062d485e10d9209818a0a12903c009000249b48d08e3d031a017c914915b017e1a7c3a287010d3a1d5c38c821b018a03341cc856f23fb086414082a506560c5a8f6c05f017e1a7c3a287010d3a1d5c38c869b0eca1b4c1dc8351073215bc10a821903760a9411692a7062d475600c8214a39712e46a651c7800249b400491c38b56470691d8d70a31f16b42054a8d818a0324546516b801200049368d5b031a017c8b55181800249b46bc80091ab6063402f8cfd02e219446eb916b835634f45b7820b22c70c0c0d9515b84ea4ad28a8ce3d24520024000926d2342063406880cd0192017c31c8417083610ac38e841d22a237646e6827d2282)) (q (ReplayFast.packedGroup 6 0x8f46e081c904f200246d44145a47a176c0a2821b09ca18f431d846d08d2388c1fd8e050972143c2a28b8c843748f410d46738c76024411e8021108d086e457821b04ea349c272819b028a021c02f8e051c5e03d406f844d017e1a6434d869d0ec61d943ab87290d6a1b4c38c81510bb638bc22680df0196033c063846d1c460efc692881f0459086e272819b010e18e4339821b012611a4011841a9a4f48f469348478c8218fc31d8091047208f406981c9108d349e0348145043609d445785db010e139471780df0336017c22680bf0d3a1d5c38c869b0eca1b4c35a86990ec61ca434180690196031c2368e23077e3494116881f02a2000e00180769a4b017c0dd800f03820e646b68dba903f05b431f823f103e02bc05a80550879207e717844d1a1a025c287847c843713940cd80870ce6207c10d921a8ce718ec7178dd1089a0244704823d008e06ec0e48672828b05340a4814f1a4a05146a880010c76349c70a8329064a0a941958b371b1d36de01180d2828b22bc0a284e51a4a053c0a480010c7638147078329064a0a941958b371b11051627286390c760b5c0a28021003a008c067823d1b6d34960a7814d1a4a349c70a8dcda466381a6a4ce39010e11246a48dd704e6484a6a4ce3907f2050c320863f1bee4a246888441030e108c47a4d27810e18ec16b8dd70122382440f823d1b8238cc0dd81c904f236a410e80391a4e48f471c4d2780be037c22485c9017e15bc34d85df0eca11b433492371c553496034814509ca0fec457c4690bb50fee70792331c010516272814d010e18ec16b83fb028a0244704823d0376072440f8e230ce6117c2ed484781ce09c240fc63b012208f4017863908d2106a339c05f1c4638bc6dd8da508da037c2268279043a177c2b785c887f70b5c0a6821ba47a115c2728087000218e431f8047012611a420b841b005e0d64222863b01a608f40728dc6808f017c31d8d891ba238bc06e80911c1208f41df8dbb039209e46d28009817e087401c869d241e01e2000c0d10012011c06b80df000233cc6b5871d0bb6471a105ce3f0972354a0ffc6391c2a351470b8e111a0a12e438e8d4918f902ee688871d1c7102de6eb8cfd1ba6139438e8dd08003011c06e80011afa02dc8ae8d7e816f011c06e80d719ea037c6c5871d1b1200049368d79245236442d686390c76360405b82d706a62e5c6c183fd08722dea05bc04701ba035c67a80df1b161c746c4800124da35e49148d910b5a35f405b8009234236040ff82d71b1e06ac69a80f5017635d40e3825b233d02ee02f8039037e19cc11940478002002406886390176011c6b390ff257a471a023c81f01760024000926d23420634068805f0c7218ec69281ad035645ac9148047108e43fc10d83fb0d6a1d9434d80bf2286492c16b8b97041617446c843fb82a6055407a82d71a89086e0688001017606b48b5800924da46840c6805f1b9a454405f4047a45234940d581ad103e02ec004800124da46840c680d100be18e431d816d1a4e086c18590ff2286492c07a82d7172e055c2e886b71b221c4c3ab817108920fec33686ab1a262dbc71d8b75008e44ea185ce2d1b0e173c227817123f1086e0b68d272452034400080bb1a4a06b48b581ab103e086c004926d23420634062805f0c7202fc34c869b0ec61d9434186b50da61c848a2830b21fe466c07a815705ae360470788af231e468e0038076a33735146a68afb231d0c2e70682d70615349e91480d1000202ec69281ad22d606ac9368dcd1a4d3496000926d1a4a48a406880bb22d619ac13b821b1c7b45746e44d25a452000410d80bb1c7a207c004926d2342063402f80bf1a4a457433591a3233618e487f8009000249b48d0818d00be02fc34d87650e421a643b18683103e48048c78e00a4030344066805f069e001c1d383b100ed468e05d8dfea33700048ccd26d1b91349634d87650e421b4c35a91a1031a18e4692815502a600348c882d71c1a385c87f918f1c1d34960c680c5019218e40b69191228a46647068d8121fe05bc0b88e0f1a4a34142d680510812107405851998c7218ec16b830b172e43fc86dc65121b545166c88e17228a0b5c11f8157001608b28c8cdcb23034aa46eb516d8d4602fa702cd5109ca3532546ce3f09ca1c4a40fc0bb000206340688639151a06b40d584fd22d6207c8b6884721fe4af492582d72286082c70251439aa611546a64847835606b405d8009000249b48d0818d1b0e211c8a1516da4da373c95e8dcca2d745ac13a82771c1a4af470b516ba4da372c6e792bd22b5207e27e8a8d035606b405d8009000249b48d0818d01a2017c31c80bf0d361d9435a86d3228643fc95e9151103e054400580f50466468c6a9481f951a13f48a886990ec61af40d6818d0c720b5c40f8d80a2a31a743ab86ab0d321d8c35e81ad000249b46e5916b1af1450e6a58dcf1c1a03d49004e059c0a36428a0c3b1074d44fe3ab866c9b9b486c22a8dd89a5f456c90e430b82da361c0b781711a52342c33c91430616368a693c009000249b48d0818d00be02fc34e87570d561a643b186bd0436372c6bc8d3d1bb2460433c9198951b02ec004800124da46840c6805f0c76051471e8d27035e37343358277017e1a6434e87630eae1af43558a8d1a5e35448a08d8e9a5f2a34000926d0176) (q (ReplayFast.packedGroup 6 0x5240a784e31c1e0ca419282a5057a0cac5bdcd89166e35321feccf9016e051c23380010c760ff45bd8e0f064a0ce47004b7b816e11bc2fa846b0bfa162467c8e17000218ec2d68ba50af2467a1feccf9016e11bc70b814704ee119c22380870002017c31d814d017e1a743ab87190d9a481c0e085790296083c9008e0e828f02dc2378cf9028e0ff493687251b950ff605b846f028e33e470b846708d6111c2fe85f50b120ff40a691db16f315e46d843fd87fa1a3e13d8db0828f33e40a3926d1c7a372a0a3ccf9016e11bc70b846708d61184223808700be17f42fa85890d1e49d43958147251236b413d9279244619da0a3c147031e33d2395c63f012a108c220863b16f617345bc468f99f202dc2238087000218ec0a681490e561a3c0a392891b960c9419c8dc8828f33e405b846f1c2e119c2238cfd028e33ea395ccf9016e11bc70b8467088e37446dd814784f6051a347c0350846026c34787650e560c4a67cc0b7000233e406e923323c6361a950c2a9253f16b4579529988c211ac712523399f2037406b80df19ea02346be929505ae03540009233253a4a6438e8d8aa53b01ac0695233816e119c9195299871e17f42fa863b0bb616246c48d911aee16b46a451859c5e38ec2d69184a52b35e49448cf4a517343c9448dd2a4f737649448d12a46733e406f80b708c2138c7175185871e17f42fa863b246636f267cc639016e00048c28cf8a3f3024c31c841b06b2008c20b863f238e47e40694cf9816e000431c8cf9088e148a67cc0b7000218e467c928aa3ab148c692c46b08de38b267cc0b7000218e42918cf904ea021c0cc805f017e1a6c3b286d309c64754035869d0eae1c6416b80b708c238bc1df8d25045a08fc6f580c7050947568ea85c1071e33e416b85fd0bea16242719275a3e2476a8eac0b724f64a540358cf904ea021c0cc805f017e1a743ab87190d361d9436986990ec61ca416b80b7000218e431d927502960c4c2b7841d0802108c8ea88490462148c11f80c708de02cc689527b816e49ec94ad2391c6949ee67c8275010e066402f80bf0d361d9436986990ec61ca416b80b724ea000431c8313080208cc29181c108de370a93ac0010c72148c704c46108de38ea189c639077e0c4c23e4cf9816e33e431c8001230933e605b800124b249d4704827d033202dc043800100be18e405f869d0eae1c6467c926d1ba249ec946d28d252300048e2528da4da11846e985cb029533e6704827d033202dc0008639250a051c67c928b89c61a047114cf984fa06641fecdeb010e36c402f80bf0d3a1d5c38c80010c7215e40a5852308c237ba0a3c091010e017c05f80b7000218ec9319289047208f411f81bb028e478c711869b0eca19a434c87630d1a021c02f8da31a1600e41fe4147810e017c05f869b0eca19a434c87630d1a33e401c92871b7633ec1aa8146a50f017c2bc821d0b9133e634d87650cd21a643b1868d010e017c6d28cf906aa00d40a3c14701314a1613e80870332017c05f869d0eae1c6400086391ba236b493c927b8d02373a93cc0010c7215e40a58dd308c2148a704c0b724b200047049275a3c6173a704cdd90122382418081150332021c02f80bf1bf649ce34c87630d0637640488e091b86367c113420d8552083292dc2791b61496631c800109c1011e91e80469a4f18e4270c46f0a4505161549204816f05142708d27016e02ec70a8e1f8da237da05dc0bb010e066416b8e1e8177035c06f80ba9c3f37dc31c90ff1c3e38fc715845904ee017c05f86990ec61a0c34e87570e324964035869b0eca1b4c00091c71c72496c1fd856f042a06ec2e68232a4b709dc00785c50465496671f8e2b08b2017c6e085790d43468c1cc40b7828a138471f86391a4e43fc7158459010e375c05b86a11c2a066492c40b7816e349a92cd2591bed387e31c90ff1c560ee41df8e1f0a3a38e292cc63921fe38ac04980010012471c1df8e38a4a315c45d252379b8238fc2fe85f50c7638ac919c5891a9315e45d24d2789c2138c71946d1800218ec6a483248d43021c000805f0c7602447048dc1047a0ca413d81bb03920a946d4821d040e1b4439886a11a4e02fa1fed15101320ff40a3c147002148762e19217877e024c02f863907f60e741a7850d242e106290cd1c71b15484e7068325067237fa903c0010c76467e6da919f064948061528328a38f024c31c91c6a3f3039422251c788ba03b46dbcdb70835467e19c8db2a33717142e591db0292260270bc66b1c2d02de04980010c76035406b80df016e08f401080d308ba37bc9448d0ea2a300d404e514381ba362289dc6511c69373606382889adb380419c8dea828b22bc0a24847a41e1b520a2d23d028a176a0a5c44900be0d540a543fb80be052e1df8398828b05147198e39019611b47158355077e211c70a814b1bae0fec693cdcd234d0fee31d800106520efc0a28e3306aa112402f8d2707f5352619c8e069a4f0a94719844901be021c02f87190e361d5c3a2869d0d5a02fc1398dc1057a2dbc702414b800218ec19482a51c72037c043805f1c1208f46e081bb039236a410e803900f21a0c3b186650022052c0a38d48908f05142368e2b077e0d54065844901be021c02f81990012375c13a881f817e1a743ab871907f70e6410dc56f0bad002602f863b1c12) (ReplayFast.packedGroup 6 0x1c4c07682d703822bec203883702aa08b420e809702da08fc05a8d129b47045400480b70c7217f42fa85892546476c34d87650da61ad40cc80b7010e38ec93980ed05ae241e8a28154808f00240238115120e4a8c22f8d079c72194471d49078bfa17d41c78589254e0664043805f017e1a743ab86cd019602dc31c863b120e15e45ca82d7061e19446eb91cd041d241e0cc808700be02fc34d87650e421b4c35a80b71c7e38ec939845d22760b5c205cafb081305541d6c509080d011e0cc8009016e021c000805f08d2118c2368e2f1c7236f4712835504f202fc34d869d0eca1d5c35a8719043647241cc8d4f0786077c71b40098012011c2239290808f011c6da8009000218e429180b7010e11ac23784671c1a385c707857906aa052c9578717074f1d943904047808e111c225844f0892176c38940478012000431c80470a450d3e04880d28627024c20b40478332002405b808700be11ac2378467022a02fc34c869b0ec61d943948721008e36e46dd8dc306aa49d41894047810e066402f80bf0d361d9439086d30d321d8c346846708d6032c05b863b008e0efc6928e23075a102420385ad000e368a023c0870332017c05f869b0eca1c8436986b50d321d8c341846f08d6119c05b80471c460eb42058406808f021c0cc805f017e1a6c3b286b50d321d8c34180b70006021c0cc805f017e1a743ab871924e64a142bc9263120e052c10e8da4801302dc043805f0c72011c00483ab074e38546da8e0d033601b487f8e0f0bb6045470b80bf0d321a6c3b187650d061c84957834f228249e21d5c639089a112434343a78012011c2ed8115254618e487f80870332017c05f869b0eca1c8405b8d07074e0eac9568070874f0ec4036834f074d341e34d87650d6a1a643b18683033202dc043805f1a0e4acc001c2d70006055a959c63921fe0eae34d87650e4202dc04383ab24e5002602380b7010e017c31c80cb088e002470a8e0d033643fc2368e0f022a385c05f86990d361d8c3b2868d0e424abc00392b31b964ad62d6842108114ace31d92890472341411f842301394abe8c784071b96108c9448d04a4f3017c003822100f100262238047016e021c02f8639033249e408a80bf0d361d9439092a321fe107c00483ab255b463c955c6511c650eae3288e331bae101c94484231a210026023805f016e49e422380870332045405f92a30d361d9435a92a700120ec434e87570d9a033c1a7800d001e055c1d5856f061e083a20fc69b0eca1b4c35a8199010e1c4c9398afb083d4a9e6e086511b85002631c90ff0d361d943908d07083e19440cc8447019602dc0438008883f1a6c3b287210d6a066422380c7019602dc043871324e6101c16b841d083e108c0aa8e211a2605b402a80b080130024719918f1bad341e34c87630d06341a952c5c5192d4a8e71586511c5949e60cc84470196021c31d846908da388c6dc8279017e1a6434d87630eca1a3435a86d30e420eb4203800715f6368e6e792890472342c11f809c875b09e406380cb010e107420f84231c36342c94480551b9e0eb4059440b8332021c02f800715f601e46e7821d24c6368a023c0b70c7217f42fa838f008e176c2c4840b1b6a476c70b440b808e176c08a844b010e017c0cc840b017d36de0498db6a4eb463c21191a39b5a4a2467d440b8896176c34e87570e321a6c3b287210d321d8c341863900e2102c049841b069e172c1fd440b877e112c1c780b7010e341c1fd91f10b86102a038c4730c7a151405b86390c7638fc6c892730a5e01c2683c05f2345011e1c780b70c7217f42fa80471c2a36d40cd8d072467385c909c58923b715e42e28c9e9a0f112c05b808700be11a4707835519de33e610d814a99df1c5c38c87650eae1c8434e8407017e108c139814f9a0a4a246e54047877e112c043805f0332011c08a80bf0d321a6c3b187650d061ad467c8d07019e02dc0a1800100be190430085f5029e0484160812500ee061401c8cee9a0f021c0cc805f017e1a6c3b286b5019602dc0a1863b1a0e082c0049263047a12e469c81bb250e34ea67cc69d0eae1c6434c87630d060efc225805f23b5011e2348199089611cc05b808700be18e431e863f0a8a33e405f827504f2011c6e08dad1aee4a24297844119f6108c61c4cf988d2112c34d869d0eca1d5c35a8719028e086c1fd41df819e18042fa814f024204b4160414f8332032c043863b005603bc07c823d02ae054c16b81de828f066405b8087001a0d540ab82d7008d02de000863b016e33e40a380d501ba035c06f8d811afa33d4192808d1b160ce4230814ea40f176c70b5201817e46c408c4147816e18e400081470a45476e03b8007072d467e0a1863b031e47dc6c08e3d857a0ca25bcc6390463024c20d414fa2e2034a0a3c0b708d6051c6f380010c7633e405b846b2426051e05b8461028e37bc000863b19f202dc23081471c220c9419c8e02828f33e405b846f029e051c3928de0828f02dc237814f19f2385c0a3827708ce11ac223808700be17f42fa85891bd608c405f814d07fb172c8ed42318d3a1d5c38c8b790295053e67c80b708ce0ff40a78e0f22ba38020a7c14f19f202dc2378e17028e09dc06380870c7616b411885cb174908c62b7814b0e2e0a143b2823f0da608c20a7c3fd016e119c67c80010c76))))) (q (q (q (ReplayFast.packedGroup 6 0x21c02f80bf0d361d9439086b5018e000c004806b016e18e468e82d723da055c0aa86511c42003471d851d075a44ea204c08708d2118c7178e111ba60d5413a82d7017e1a6c3b286b50e421022001c0090002000c67cc199233d01c629788be800701c400480010c760ca415e82a522ba0c04001926d1bfe481a038c0030012000470580710bb61b4470a91e31c191b4693680b7000218e429185d58c7218ec7158dd71c7e43fc16b85d51c6501c6043805f00060024705916b017e1a6c3b2872124da02dc31c8cf900e21b42705c003001249b405b80870002017c70585db1a5e02fc34d87650e42463c6e58e17228a47e4707518f8d361d94390800924da000431c8523017702dc0438e3f1bae02ec8a28e329c17000c004926d00d602dc043805f0c7233e469780bf0d361d9439080711b96385c8a28e0f0126382a038c50b0ca201c267cc0030bb5102e21188848007002493680010c76000c180832922ba467c15282bd081633e46ff866a9c6f2dbc6a54dff810e017c6e48277017e1a743ab86ab16de350a67cc46d1bfd102e0018009000218ec19482bd064a0cac180919f22ba49b405b808700be18e467c866b0816387c2338e3704ee02fc34c869b0ec61d9435e87210a3614948a281b91b1145161aa918ea2830e5c0068355023a353271bc00922ba4662205c3bf016e021c02f850b081609dc05f869d0eae1c648d98da38c72368a67cc003001245742378e0700060024000863b06520af423784730c7a1514180919f24da02dc043805f0c72102c67c80bf1c3608ac714cc970a2231f270dc6390c762e4c2888b8a99f311a40018009000218ec19482bd0602467c02f869d0eae1aac20f8d4d01ea1c0625c8118883f1a743ab871919f1102e239863d0a8a18e46bc8d3d0a5e12e463c40038006102c0cc8d0308d63832205c003001249b42058d2f016e021c02f8639017e1a6c3b28721083e1b466e58e0d1c2e43fc95a8e0e883f0024936840b1a5e021c02f80bf000602dc31c863b083e194400582d707f717145cb400b9bae11ac6e74003801200040018199032e1b446a24003801249b42058d2f016e021c02f80bf00061a6c3b287210016385470b84671c1e0d54957400b801249b42058d2f010e017c05f869f0e8a1c0434e87570e321a6c3b286d30d6a000c063806b016e380c16b8157001a002c1fd822d0ade08fc8fe4e03a4da375c233869d0eae1c649369273251a3742001c3bf0816002405b80870002017c05f869d0eae1c640018e171c061b463688dfc9c0718e46a284b91b4731f42e6839c8007021c02f80bf0d361d9435a86990ec61a0c1df80b70006347632892728da301ac15b821300560482205c00924da02dc043805f08de11a42368d030da238346e78e2305ae09d405f869b0eca1ad436987210815340e0cc819b1c29051e239863d0a5e15140a346d188d211bc004926d010e017c368800f017e2bee6c082751af11b46239800924da02dc043805f0c7a151400780bf028e14bc70a82751bad051e31c863b1726325c11583111b95003e10d869d0eae1c6434d87650d6a052c1fd81471c1d00260008009001e111c36885db0cd64ac422c845523d6471c2e791e31c651b46223844b238a0eaa007c0090c760004192833922e202dc31c800f0da22bec6de80ed238e176c0698dbb0cd6024446585ad1b592bee00480b7001e1b442ed866b0c760004192833922e218e457d8dff1c0643fc0768e0101a6024446585ad1b912bee368800f001218ec0008325067245c405b86390bfa17d41c785db0cd616242bc8e03118a03b406946d1801e002400091c506021b44903400f801e2bec0c7804708c2362a57dc00f001218ec000832506722bec6ff845f1c05003e6818009001e19ac31d8001064a0ce436891e31bfd1b466cd84730c7a151468e86d09b37000431d8325067235fa68ec0b70c7214bc9524d038012000431d832506722bec0c78d7e95f7003c004866b0c760004192833915f636ca64acd7708e618e431e85451b8214bc64b85cd19292bee00080090c760ca4152832506720cac043805f04f615e405f84170d3208743b18d7f1b361af493281b2801f0004004863b064a0ce4231800f1c05105e8d780be801f0024237804708da18ec00083250672003c6ff40478336063c6c7400f801218ec0008325067236cc00484690c7600041928339010e003c139821b1c020d540a5863b00020c9419c80b7010e1c5c3b28721080e108c6e492891a05003e000863b06520a9402f80bf0d3a1d5c38c86cd04360fec007820e801300240238e1101da02dc0008639082e176c70b87511c1a01b487f894b9c1e034c31c80911a3a232a3a8ce171b6a18e42fe85f5071e484a20bc009008e38446da80b70c7217f42fa845f08c648cc7064047800218e402384470a461d42185c639088e000428f80b7028619042e78e250126105c38e851d0a6e12140c38e1b061638a41e6894a8ea318e405a92b11c7e116422a8751254502d622385da808f011c0049291016e18e42fe85f508c211ac2378e092532484c6de4047808e176c9538199010e017c00480470bb6045405f80b70c7218ec6d1838f21fe02d457d82d721b62e5a57dc06d0002194471c8dd701da0d3a05ac199010e017c05f869b0eca1c8436986b5016e18e431d8e3b24e6) (ReplayFast.packedGroup 6 0x35c06f928a8ba7022c223800300be02fc34e87570e3201cc6b583ad043645248e48d4e8a7f000c00086390c76359c05d8dce889f000c00086390c76356405d8dac81ab000c00086390c7635a46e880bba37e05aa05bc19d034235448a48d6e80e7086c019c05f011619dc0a54003800603746be8033000603746cd4033800603746be8003006603746c04033800202dc00180d701be00cc05d853f238e113c06a86390c760b5c5cb8837253a118486d8001016e000c06b80df006602ec06a853f0c7618e441b929d08c238fc4df8003016e18e431d807316d2120c70d453f889e000405b800301ae037c01980bb0c7214fc6828e171b6a1c742e98e0e8ce736d470b86390bfa17d42c48e0d0af2327a29fc44f016e000c06e86390c760b5c5cb853f21fe19cc33ac5ad1b1119ce31c863b016e113c16b80331b8608844df453f8c7618e405b844f05ae00cc2fe85f50b122e540198639016e18ec5cb85cd000603746c8444f800603746be800301ae037494a40bb8c7218ec6f78e111c764a2c16b8651172e38e42d68e2f08ce02ea019d23d0006037c06b80d5016e000431c863b1bde3844687928b05ae023441a80d308de0eb44df8003016e18e431e863b00e62da470d84d30a7d00160198004883f18e434343aba37637ea004d20b1b85000e0048003016e000431c8def083e0eac6fd87251b62113c6f3800f08be19cc2e98dc6889f1c946d88dfb0c8218e42fe85f50c7e18ec1c785790b12327c5ca8a11043a366411285ad045237ac536871d04d9107e00183ab001237bc20f846125210eae0018009247a37ba004c0090896113c22483ab24b21c4a185c2d705522baa007c639237100260048003001e0c2c392914f1bce1a3c043800100be36c433a80bf0336478c6fb46758002017c31d869d0eae1b3433a8dc7012208f41948d9903760a9410e82068ceb18e487f8deb016e174e2d6822114250c2e001800f001237846f38dfb0ba64a4418545d3800611ac185400f8012000c9298de68013000c05b86390bfa17d41c7800f00121c948a7858923b636c2004c003001e002400086390a46107e6f083fb9bf60c2e3288df6801f176c004c003016e003c93680090e4a18e431d926f07f637ea004c00f000218ec23780091a0638f48d3400988d211bc007926d077e000c05b800100be18e431d800906520a9415982bd0616107c2e88c7d04562e2a20fc3bf010e017c05f869d0eae1c6435591411c0e107c8e545d19bee12e46a0430b871e375c6e88d3d06aa377425c86b10e3e0e5a004c4690006021c02f830b001e49b4004400f877e0e3c00180b70c7217f42fa800f0b121a3c2e981990336385c6f08db11bee17442bc8467193e16b46f545d180be36c46cc85d10af2087433a45d38006003c34780870002017c31d80bf0ba61a743ab86cd0da20ca48a782a5242a36c2368c003001e1a3c2e98225016e0e3c2fa85fd0b1218e431d8db124de37ec2bc8b948d1f0454347914e8ba7000c00780871b6236646fd81bd250d003e001846f001e066c6fb400f88de000c6fb80030ba6003c332c2731b61003e000863b001e0c942348d6d083f021c02f841f017d174e31d846901960efc0018dc7047a06ec001808700be36c46f58d9906aa00e410e80790d061d8c38a8665072e004425c84b101e635046f981271a451746000863b06520a940658db11b3208748de400f88d2000c6f08003010e017c92d800e86174984007c00f017d00266e38003816e000431c800900d649b40018447001a174c2ed830b1c2e115405d80ed01a61744465430ba56202dc00085d523c60c2a2e9c00d088e0e3c22880bb238e176c2e740bba3f238ba006c4470896113c2248713257a47e471140038012000467c8003001249b403580b7010e050c000805f0c8218e431d800d01760c94194832b054a0af436885db0cd6252c13b80bf0d3a1d5c35585d301da471c069808d1196061c2d6878d1b1205c4686494b8002374c6bc8d3d01da03d40698b37011a05c467e46d1810e017c1d3840904ee02fc34e87570d56174c22f8e368ba7017c5b78d4e81770034001800924da01ac05b800102ae176c4a586d10176174a4a5ce111c2e03b48e3894a817718e431d80ba8ba7100c6ec4157a532055c204851d0ca2175228ece1108be3832204c1571c76117c71643a79ba6117c6e7415788c611b4712400d816e000431c863b001a0ca415281570bb619ac28e84090a46387a0abc00d0012000431d8329057a0a94001926d016e021c02f81570cd614742048e1f08c2119c6e98e2f04ee0e9a28ec00d0012000431d8329057a000c93680b7010e017c6a78d3d238e09dc6a683a7817e45141d3869a8813021c31c80f5097231f42e9920482af021c31c863d08de118c1d685451ba6353c70d80f5097231f41159204801b000c004926d016e021c000805f001a176c69780bf0d361d943908157231e021c02f800924da000c00685db1a5e02fc03580b7000218e431d8d1d01770b5c41b865101a603b471d400d80060024936808700be00341d68d2f017e02ec70884611c2902ee34d87650e42000c1d6800924da02dc0438e03017611842338e09228a38ba1d6c46f08c638e2006c003001249b405b80870002017c2048d2f017e1a6c3b28721001a055e6e58e111c2e471c8a28e0e801b)) (q (ReplayFast.packedGroup 6 0x18e431d80cb000205ac01580ef22ea05b429f844704260a9435091c7080a38e46a78dd30972022490246a1818e000c2d58289065619d435085ad16f51a866a98b371b2119d669e8b371af119c600185ab000235ac6b891c7247509f600181450a7e02dc065800d0b56000431c863b022a09f42048671229205ac01580ef047a0e9c2d686750d0f43fc8e38e248ceb0354202845f1c4519c66b5845f1acd14fe06580030b56000431c863b08c238242338d6b1c5e05ac2d6802b047a374a13ec00d028a000413e91c71a0d09f600180b7001a045406585ab000218e431d827d229205ac01580ef047a035406e91810cea364213ec4470196000c2d5863b1ae235646b4923b0116498c944823d1aae33cc0dd80d7250d0516065800d0006000431c863b028a14fc05b867124da456c13e816b01f61a1a337c2130d3a0a943374687a4da456c00180b701be111c02f8687011202fc34c87630d06178406f805f1a6200dc1ea80768d0f17846ec46718006051429f80b7001a0454338453f8196000c2d580011a4a478c233853f0b5a388a338c0df088e032c000805f0c7218ec13e914902d600ac077823d01aa0fe487f921b1b72352c04482a92359035622380030b56017c06a8089017e1a743ab86ab0ce216b46dd850d1a9919c602f8d530a1a370a06ac4470196017c06a8dad1a7a022c15480bf2362484213ec0df088e032c00185ab00be18e431d8d671ae243fc91d8d6924c64a2411c808b1aae33cc11f80bf0072108c8ef809c828b033c065800d000616ac00086390c7609f48a4816b005603ec11e915b001208542b7814508ce19c4019c3bf01be111c065805f006603546958089006e451a0a2c00d04fa002406786390c76032c000816b005608542b7823d22b60efc06f84470006017c05b9191011202fc34c869d0ec61d5c34187190d41002631d80cb0c7200040b5802b047a03bc8a480030b56051423380090ce306746a98d4d029716b469e4009a2b6037c22380030b56017c0a58667011202fc34e87570d56002402f85791aa6143615481168297037c22380cb00be00cc71a8dbb01aa052c6a64145a29217d41c785fd0b1218ec0658639000205ac015823d22b603bc01683bf01be11cc22380030b56017c05b84710832107428681452322022405f86990ec61ca423e852f0ce2170c6c846718c72144463d450d800602dc8ad805f1c7e375c6e08d51029702240e082a90ce105168ad83bf01be000c2d5805f0296199c04480bf0d321a743b187570e521c6423e921d0a1a354c0a28dc28ccf37642bc8dac8297456c06f805f255202240a5427d800616ac6b8827d24da1a1a13ec0031ae209f41df80df088e16ac6ac85790cce1a1e91d84670621199e001805f24c64a246ab8cf3043a199a2e9c0031ae20c463288d6e829702fc34c869d0ec61d5c3948719242d003600180010c8218e431d923d080a00346b08e11011e45d40b5801f01f6174c00189c51ac2491402f844708d211bc2368e0f1c2a38341aa86d0801b00342ed40738c7218fc047808d012633cc220840b1ad10036006923d080a000c00086390c76032c223846908de02dc34380731ad60eb4717914902d6022c6a780ef09722e2c188814a8d0f000c23780b708da111c06780cb247a1014000805f0c7218ec29f8d67011209d48a4816b017e352c077869d0eae1aac08b8715055236e2039c00308de02dc23484470196003491e8405000218e431d807301aa35a4719808904ea45240b58d4d01de12e45c5814b861e4812039c68724da000c23780b7088e033c065923d080a000402f86390c7601cc8a4816b005603bc10a856f029600cc38d82750e8a375c69e86ad0e0101ce343926d000611bc05b8447247a10146ad827500e51a1e001846f016e11a422380cb247a101400086390c761c4c6dd80d51ad238cc13c80890d0d1c4e001846f016e111c06580010c7218ec389816b005608f441a8275129709e46d64835a47a1c7620280728e27000c23780b7088e48f42028d5904f201ca006d23d080a000c00086410c7218ec0068d611c22023c8ba816b003e03ec2e98003138a358492285ab00be111c234846f08da383c70a87131c191b26047917502d6007c07d85d38e3a034a006d23d080a00342ed440581ba037c6c5400d800611bc05b846d08d2111c06780cb001a09d4044923d0002017c31c863b017e1a743ab86ab080a1c543648d6b075a45240b585d31a9d1c56001800100be18e431d8d67229205ac6a5802b01de44bc08b46c98006000402f86390c7601cc6b48e33229205ac6a685d381de1c02202c00d011209d4001846f016e111c02f80bf0d361d94334846d08d2032c91e84050d92174c71744058112000c2d5800100be18e431d8d671b72388c0b581c1080a03bc07d8011006e34a2364c00308de02dc23484470196000431c863b00e635a47198dbb0d0f45240b58d4d01de113e15486c8801b48f400180010c8218e431d8687089e49b46e98d5b001a023c8ba816b01f61c5494e871d81ca062a38ac0031ab6452469e86390c76023c000816b01f6347c01b85ab00be11a4237846d01aa375c29f8713880a1b461df84b900ee0e5c347d1830d0502ee00180010c7218ec6b08dcb011e02ea227c5db0d0e000c065846908de11b4227853f01aa02dc13c85d28d0f) (q (ReplayFast.packedGroup 6 0x9f220dc545083638ea29fd1c110350fee005800303be0fec202c1291c010fee2fa80030bfa468400581df02ae478c2c484610a16002431d83fb1b6a383470b85790b5a19cc5d2814923b226021fdd1cf088e031c31c863b05ae0fec2718b970b5a364407080bf0d361d9435a86d3120d0fee8c291ea82af0fec1c7845f080a18f42a281571c2a138c2ea41578c7213940ab841b1b02385c29785ad192d106e31c863b05ae19445c9852f1b210fee238847307f610167078403a27638ca1fdc3fb1c2a38fc16b85ad246d0fee2fa85fd0b1213940ab827d0ce616b470b427d8c7218ec16b8651172a15d46e141df800218e42fe85f50c76332466b8ce319da0b5c2d68b9721ae478c2c48d4919bd000e91e800903be35ac6aa80e10006176a0efc5db247a002c004846f000601c413b81df1b1e03841d642779c5e03846c441df85ae18f42a2814b89ca386a038ce1101c23602019c001198a0384672400b806646840058070817701240748069010101c631c85232321002e6bc8dd11bb211546d680630012002c05f80e11ba611842018dd68017376422a8dad00c60004665869d0eae1c642018dd7001611841aa86671ba60e641dd812b1ba900ce91e8dd30002332c0748d5b1ba201a400486390c7a35e407080031a4e034c2a28dd709ca01c2004c00904ea09cc6da40099296372a001c46d239e11bc223923d234202fc00180091b9900362728e06801348f431e846f0a8a00043208347122e0004004812919d5002600080090252335a004c00105ae04a486b8e1a80071a7c3a2872f0d361d9435a84471b9637446ad8dcf1ba6375c6bc84e50a5e145425881df1ba9000631d8001001200cc001832506520cac15282bd001a02ec8fb814b08ce0e9a05dc00d000609dc004400d800600240068001230d003600680090006000431d8329057a0a94192832b24da0e9c202814b08de19aa006c0090006000431d8329057a49b401991a9247209f2001c009000218e431d8003012602ec0b5802d0836119c192832906560a940a54003800218e431d80bb011e05ac015823d0176003400185ab07f60352202c033000616ac91185ad24490fee00480010c7218ec192832906560a94270814b8c7218ec047800102d603bc8ba816d229200cc0a58b37033e363a0a5cd35032a3542019c00907f610140a5803304ef22bc392403380120fec202814b000218ec19482bd054a0c94195926d012618e42e3917502d600cc1d3816d01de11a433a82770cd5101600080dd01be486464543fb8012000c2d580010c7218ec29f926d064a0ca419582a5057a1994202914307f6023c8ba816b02da03bc91e86750b5a19aa332c0090a7e000431d8329057a0acc93686650c7619bc0008009065201bc88e466f800616ac13e8d5b045648f42ed8d6b1aaa34cc31e863b08de11b46b78545232e359a332c0090a7e000431d832905660c94320863d0b8e0d34019c6390c76023c000816b01de00ac8ba816d00120ca415e82a5064a0cac936806b00be0e9c33a80c7088e02248bc80bf006634d22e3c0090a7e000431d83290566000c6af453f801218042fa814b07f64524645850d936a4a6c19c82c487f703740018d548297002400086390c0217d431d814b064a0ca419582a507f6023c8a4917502d60b140b6802b01de0ce411e86650ce90fee31d800900020c9400192551ab9052e0a58009000616ac1fd85c70cd50fee05a814b817618e431d808f000205ac077802b22ea05b48a4800900be0c94194823d06560a9433a8089017e1a6434e87630eae1af435581b3022e34d205dc0bb001b002400180010c0217d431d832506520ce491f82c4801300340048de08067017c3374009801a002445786390126000431d80bb02d600b420d846707f5003e2918e32801300cc004926d001a000c06a85aa801300240068003000218e405d9149001e067405b86811a95003e0068009001e00cc08a800d01760eac04586390c76023c000816b01de322c8a4805f017e1a743ab86ab00be35042868db0801300cc00680030b56002493680d4828b052c6a940d59bd6371c2d68dfa801300cc00680030176035405b8671001214fa06ac00d0066045405d86390c76023c000816b01de00ac8a48c8b01aa148c0198115001a02ec0479149191618e431d800102d600ac07780d5071e173c02f86a1017e1a743ab86ab028a00cc00681150176452431c863b011e00040b580ef19160e3c2e786868d4317d41c785fd0b12022c71a8d4d1c6647c425c88b68d0f37ac8b38d410ba2022c90240d58c7608f406a40338066176a338c003000218e429180b6828b34ec9018118806700342368de7001a18ec0658639000202ec0b5802b047a102407d800308de02dc23180cf028a08542b78032881349846e34033806637ba0a2c00d08c637bc6f58447001a496c001846f016e118c38e40bb80063572006c0030b56000402f86390c7600340a28d61138a385c047816b248a00b405d808904ee16b470790ff08363834223845d08ce10147088e15077e067c8a340bb817605160a280010c72148c20445d38b5a374a204c00d028a00042e983a78c8218e431d86c884fb000c8e14145801a000c2d580010c72051429f80b704fa49b48ad867108120e9c2d686871c46117c7174671819e003493686712292) (ReplayFast.packedGroup 6 0x89e2fa85fd0b12190431c863b1b86354c71682a90aea2bc459e929302924a240c38928841717d400180d10bb61904300863d0356171c09482c1068e003400241df9b7638d48f881df0592353415485c5169d077e0d592aa82af0b5c5c8414d85520eb416b8d3c801f18ec00782d7253d02ee0008ccb05ae077a04ec1af0007107c04e8d611ae2000c8f183108007000c048863b047a0084000809d198203a4069841f1ae235646b48d61251218042fe85f50c7e16246b3857901760b2469982a90416110432884611add02ee04e8001198204a46af409d883e18ec0018091047a0084000809d19ae385c07480d301760e3c2f0851c8177000c112809d029e498c6ce803f1b6a018c20f924b1c1e021c08a863b012208f40dd8e0d06aa02ec6a280f5032e004433487650d3602fc06c8d808177000405d8cd6813b021c20f863b0006024411e8021003208e411f928924c6089430085f5033202741c791e3029a055c07480bb01a60b2418582271c6a09f62f08e2e844f18fc220827d044e0ffc15485e11b790ffe10585c323e9089e6e182a9044d0c2e07483a50101089e31c8e3b24f62a342118b1882af000405b8ce2829b03b422f80d28177000c048863b029a08f205bc00119da11546648063016d02760cc8087083e045431d8003012208f401092890c7218042fe85f50c7e162405d82c902ae175c220809d1b76353471a91f105522cf427d8b1c813b18fc94484410122498c31d8239047e08f404385f50bfa16242e791cf0376089404e82270616468c6de8d930846036c01f91e11aed0c2e1548d4f19e20c3c3954227a5120894105830b2346089c6de420b8c72082c59e430b8af2389468582278846173458f420b969e100458e409d810e354c71d927b044e38b407a809c82af107c201863b0006024411e802124c64a2411c823f083e021c0cc815701d217d4069847101761804164801904160ffc04090cd061e0c2a105c5f50bfa162431c820b1b8636e46e084e50ae22cf2105c63909c62cf45978573041638b20abc5cf239e000467180b70bae171a05dc5f5083e173c8e7863b0006024411e802b004208e411f928924c618042ea85d70176055a2ebc0ed08c2034a2eac41f0c76000c048823d029a171e0008ced089f1944675441f8bb611b42fa85fd0b0a175a04ec355007e108c06d809d00220dde89f869084fb18fc22086390c7638146a78cf108462dd41878b1882af000405b8ce2829b00ac01086010bea02ee09482c1024102de0008cc919ca331c65c8279007e108c06d800ba5060272001c5fd0bea18ec001800b0a7e06646818e0f1b6a372c70b91e30b5a162470686730af205345d2400b8016358491c80b6801748e46814003800218e4001800b0a7e02ec13e837719ae383c70b80e90b5a055c291840b8002335c1c7806d0c721a542d583e10102012c0249155245a25ca1bbc63906ee38d432886811c650dde16b838f0c0217d416486390c760ddc0ab840b172e05142d682a91b85102e1c783770c72148c1ff415788d6055a1ffc4e51c0a0aa46e0437785ae18e431d8aeb15e613942d691d51c7d09f605d800b0a7e17d400085fd0c76162413e8cd71c1e36d47068e1700ce03a42bc85ad0ce62e9427281491c2a37f44c09155010204d4504427d8bea002c2fe8589017614fc3008003059218ec16b827d1b76353471a91f105522bc213ec0bb001614fc30085f500060b2400491a104fa4714230837687f7246c186892c875b18ec1548d4b1aa605146a4437785ae18e431d84e3172e2bac2d68dc3239e07041548d4b1a6a353c6a981450af203841ff41df800218ec6648cbd254233b205dc00b0a7e18042fa8003059218e46e58dd11b5a34f46ec82a9001e1a041bb407380920202007c6390bfa17d46e785890cce138c59e400b8c0217d400182c9000218fc91e800b103635846b48cc11ab234cc6b5806701d20aa405d846d01a6023400780728177356469982a90c7248e46b38d6f0972137c597400b8006002c0ef806d071e11b48f1923d0c0217d416486390c7e02ec07480d3011a11041d68e0f0d2a38442058d04875b18e431d82d7100620dc424882b1c0a10041548dba83bf48f430085f5059200248d08639239e176c91c844703be383c6da8e0d1c2a35147088355097213945978a0104060e7c0388cee83bf48e42ed923d05ae111c8e7863d0a8a0c2c70281df01ea36ec7118e3304ee113a185c6390c762bac70d8dc1055235420efc44709ca38146e08d8f075a03d415480e1235902ee30085f50592000431c863b199232f466b90d70615002e91e86010bea0b2400086390c7e332c6e58dd11b5a34f403380e90552002c23680d3011a2084408800f88821004404400b9a7a18e491c8dcf1bae12e42728b2e8007002c001853f07f6003c8f1838f03be18e420f8e0f1b021a5470b85ad0b560f848ec80bb12e605c468245ab9c2a360431c863d0a8a38442978c96883f478c1c7853f0b56171c328841e8b8f0b5c31c863b172116ae16b91e3071e18e431d8d91151a106c1f091d9017624cc0b88d12883738fc31e841a801f17d42fe858903be190431d800f1c1e36d47068e170ea215e42d68ba5029246944c0400f8c7216ac71a8651001d16ae31c852304fb0b5c13e85ad0ca248da13ec5f50bfa16247168e3f09ca)))) (q (q (ReplayFast.packedGroup 6 0x38fc6eb82d70b5a06fc422917b046502d620d92a8801f000c936923d001e03a4144926d247a08e405a8227045e05240ef423984ea2bec6eb8dd309ca051a0a4c63d0a8a49b411c8e390292374a11cd26d01c235e40a48d8e845f18f42a2863b00ca373c7158e251b0e0b5c2978838844f11b495e41df9a0649b48d081df017d053631c863b1b2a36a46ba82d709ca05320efc69b0eca1b4c34c87630e52190431e834702aa03a491e926d234201ac31f85db050a032c11f826f012a0124040926b05960ec40c28213016206ec20e8aa1251635e46eb852f08f9055603582cb0e95003e0008ccb05ae077a001c00f00063572007c00f000637820a5c067009a020204ec3090295003e0018deb001e000c0aa81ab0c0217d4164863d0c820d24271800480e716b471f400f800637ac001800f044e18f4320834924b6066404380010c72333c6d883ab1bf601cc6fb822d0092038c29180630002333c033846108d637bc6f3809d06aa15e434e87570e3202041d88398845b0244320863f0c76462c11c40738c0217d403942278006003c31c863b01aa49bc37f400f800637ac001800f245218fc32080910c7608e411e81c904e20084000822708de034c0718cce844f18f432083490417000431c863d0c76333c6be8df701c6139406984630a8a37bc2978bd306122e4a007d229001d06be1f08080801f000c6f5800f08c618e429181558c7a19040018349001618042fa8df700e713940398005029f04a416440bb8c82061c6e382d70c7218ec6be8d011bee05c42728932801f003c0018db080e7190430085f50c7a0b041a28004801f000c005925b0c72003c27080e300c606640438dc705ae070405b869b0eca1ad4369822d047e4774039816d02aa054407a8e04816f37bc04ec449017e03846be407381c6190401fd1a523b9003e31e864100060d2431c863f0882061c27086410c7e09b431c863d0c7615146e382d7044e13944998b7517262d5c51d8097036233d2005c001199d000e31d8003019206340078d611ad23564045806304f248a429f8d7124c64a2411c823d08aa355c679823f003200fc039800b01b23552039c001198210942118d6321ba35aa007c003031a032400085fd0bea18ec043800f013a335c6da80631c3a147408a8e17249601cc6e5814f24c608f46ce802f0b0243642b9821f1c22036c2e44073813a14749258e17022a000c6da8e1d1c1e000466b800f031a031406685ad016e06bc4d180bb07c201cc031800119ae021c68280d9017e1a6c3b286d3010208bc02682411b3902ee001809d001e36d4707851d1c2e16b405b85f5035e268c92581151c3a018c0008cd7010e063406880c5019a03242fe863f00e202fc34d87650da608bc11f80bb009202cc21e858106ae0f741d440bb9c22383c320863f1a0a11040c3842302e2255a05bc0c50356102a04ec00f0006032400086010bfa17d431d851d013a338c6dd8e35016e0b246a682a90176374411e802f0b02436413e40bb9c6a18ec16b85c515e502de04e8001080a338a04ec51d022a003c00180c90c8218042fe85f50c76173c164809d24c64a2411e8187005e02dc2ea8087000218e46648cbd19da33146638cb900c60aa422a803f02e2036449591e10802249205bc63b0006032404e823d005e08e411f86412512061c93182250c0217d42e782c90a3a003c043818d01a203342f685fd0c7a18fc05b84410b02159c1d483e30c5e02ec1ff830f06ee0aa46de872b234502ee71d8d130846311204ec003013a18042fa85cf0592147400780c5019a02ec10583e100e618042fa82c90176190431d8187075a0b5c33285ad160624dc5af926b2459199631d8dc31b22344c6a982a902e2246a1d6c6391b5a33f469e8d79055205c42718924841702ec2fe85f5041616041d682d707fa17f42fa85810c7e18ec6e18d5305522bc40a5843d0b2a0f74572409d8b9e02722eac58121b1173e00181ab0a3a0314320863d0b8e04a41a3828888371394328841a8a3b48a40014471826a116e2a3851a875b031406680010c7218f466580490a360204188c4d30a8d082e320863f0c7611040c3831105ae052c1bb82a91b7a35dc1058cfa86ef18ec69a8d4f041633c2188cdd31af236b467e8d3d084605c41548920844f18ec6888d8f1c72082e0b88423125d077e31e8545000218e431d90d719d63394662814d8a5e2e4a0a5c6390c762bcc575840115cd052616b814a801f021c001818d01a2473c2ed85cf022a003c7078db51c2e383470e83550af205346a280f5029216b46e5814f24c6367401f80110cd21d9434d8717017e472406c8d16829317d46da80d10bb6385c70685790002335c2fe85890c8218ec3398ba5029226046fe812f030905366da80d10bb6385c70685790bea17f42c486410c72044c22d8d8109ca19cc2d68dcb029e4a240b8818712e1003e2fa800301a2176c2fe85890c02077c00180d10bb604542fa85fd0b12173c8e78087031a032432086010c76082c1648227001e08949319289047208f40c3823f037605341888db91a7635dc8d18d9306aa03d40b8803f01b200441bb809886230aa46a58d351a7233c42bc80d90617087c2e4414d829a0c2c2b88db8861715cc0a6c6390c762bc459e81491251003e2fa85fd0b1218ec007814d1b7236b416b85ad24a1) (ReplayFast.packedGroup 6 0x2c0a6812f026a0274030819d01aa03140d380810762051408a8d191b1a363c07884b30169045631e85430229051622992be822b18ec6f98df7096614b45e783091719035600180090c8249b4204800b013a0674030814d00d6023c31c863b22ea05ac0c580ef01c602041d8811501aa051405ac1190d5a1d1434f871b016a43741f08d831b0e0d4c1cb41459b1a12cc5048d8e822b01ac22380d281ab0024005809d033a01ac001814d0c8245d40c580e3010218e431d808f02d603bc015808b001249b420491491be6045406a8943141237da08ac06b044e034c1098de708c611bc15285d11bde0384902409d8012027400140b7800600248a486010bea0b2431e86410692002c09a85ed0c5e0b4a05ac08b016d02768a48d40806703c408b40098012000c0198e0f1bfa050c0008cd700d603a49368dcb016a06dc10985ad0056385c91486f280670024936806b0006452432086010bea18f431f8033068e0b0c0b3874b23d100ce004806b0006050c2fe85f5006606dc1098219005e027408a90d5247a15fa08ac003001201ac019821300561bcc0d39149028606dc04e80c5026a0634068863b011e18e40b4863d0a8a04546c48d4d1c6238cc29684b316620c3c5c6411582da49b48a485db1a5e05140308289065605240ab808b022a45da04ec00924da000c0008ce3199602742d68cec806700cc07480b4829335e42d68d9080e701cc6eb4115845e03842e940bb805a0e32019c00900060004671809d19da00cc07680b585960a22021c08f034e175a019c00124da332c22a8275229232f40308cc50326022c01980bf0d361d943348001229232f4030808b011e18e431d865119d6069c8f1816b24ce337c07780fb198e0d5465d81bf0086004204ec001198a064c045926d00d6023c31c863b044e48f405a856f0bbe0854068802b02d501c631d823c801f000466940098006003c707800119ae023c32086390c760024944823d005605a40c5812f1bf900260008cd7029a019c07480810762022c6c08143138a06448a480bb0c0217d416481b70012372c2d68e17247a38440388449017e1a643b187291bfa11240008cd7026a384c29a842108f9001604e8004801f000c8a486010bea0b2400780e9011e190431c863b022a4a2411e802b02d2062c9358288822b000c8a486010bea0b2420f81150c8218f40a48347001e05560748288829b012c04786410c7218ec9384149801e17f43008155035e07640748067229202ec0a181b7011e17fc0a48049010243741f08369006203bc0a68dbb1a9a0aa40dd414d817605140a681bb833a045c35687450d9e17146e18dd91b56087c8a541af801e04bc2f685fd0c7e013486e8565011e190431c863b03ee07ec015825b16250556007812f028606dc0dd81af025e45240aa41af8c82062c0d7917482ab02ec04a81551b7648946e882771c6a36940e08089225615cc18541558176022c0a28157033a077c2d68d31045e03c40aa41df833a36b46bc8dd91ba6365415480e10ae6087c20b41bb801e04bc074926724ee06be0d3818d028606dc8a4808f0c8218e431d8147031605a4077840302ab02ec045814502ae02fc34e87570d56045c0a6c2a91b5a16b46e1409d8802350c04e82a91b65027604e8af68293190431f814c817701840318d3a801f050c0db9149011e000431d8cc919c6331465e827903260aa40078ced0b5a332c11e802b0de6069c227400f8116018c000863b247a33940198449017e1a743ab86cd0436083c0dd81c1047a332a001c00f1ad2000c936853f044e359c1aa84511ac2356c13a91a1247a35ac1de8d5500ca064c070881e801f003c6f0800f1bd6003c001806b0016055407581df05ae05240d78003001e02ec10581de8467071c0fb420b85ae17f42fa857f07fa37ea0ffc1c703e9077e9368dc682af112422a8e3a82ab000c007800b24da02ec6e382d7029205540ab8639018a031c2914157a4da18f40aa806b0c72020422d863909a6146a0aacdc7083637da0a4c6390c7e18ec025804922aa013c9168443126624dc200892e8177000c007863d0c820d24936806b0bb6032c068846f041602ea007c0030002077c0aa8cd7029205540008cd703fe003a0aac1df000600040aa8ce30292003c0aa800103fe338a0aac1df001e000c0ab81ff029303a493686410c7a18fc1448285068e05540a4826e845f455c6c841ff81d2190431c863d051211c41a34157a4da000431c863b19da055c66541dfa472003a0a3c1471b16036c67a414781c2036468740b58002332c0198ce519be09d4224806506aa0ef48e9400f800649b48d0806b000218e4681800f19ae383c6e58d811c2a03a422984e5016a385c69785ad118e16ac20584731c1a451439187210eae1d9438c869b017e036468281ff0092020409583b11c2612c46d140b59c2a114c0008cd71b0249b491e82271c2201c470681470a5e019405f869f0e8a1cbc28a84b9096235140958e12801f000c936800f1c66374416b913b1c66362431c863d0c7648f42a28e2f0a5e2e4c2898b8c801f000c00785c701d20a240748d0324da4684320863d0c7e0d1c0aa80b5029205361378284829303a403585fd0bea012404082cb07c215fc10c40b5829a02d46c780e1089205220a6ce390836374a0a4c63d0a8a456c31d814d016a)) (q (ReplayFast.packedGroup 6 0x1a3231bc179013118d630681f68c670124058454189a61502318c19d0552045a1b1c16322e6041c161436186c60d84304462f811209d48be4601858e0e1a13ec45f04f909ae130826a866f0cdc1434063837a367c8af80628bdb03b414444ed80ae13b422445e9867e193a2eac325064e0be42ea45d785ae06640a845d5852643ea2e9c31b01a517460d685d68b9f06b47b840f981f204822e4c1b5013647bc35f4417882e1a422e3c28f05b516ae22f90f68adb0a742b5d1230e120cb22b4c5350369159e8b2820e84cb0994131864e8acb0d5c87b453fa20607c228ec357008d143601081f089eb483c03c44f3875e1b8a278c45f008d09ae21d80b284cf09ac326826689df0dfc2dc910904ed13b6015811086bb039c21c80b2858f0d741ad8608857f0afc2fd82c689c30224550447188a6472222dc0851a35115630590ec80670644019444f810a4542224c05703e1081e30590e880f3017c03c407580be01d203bc05f00ed01ee02f807a82a3021c0a8406380c6081a0a9c08702a50e6603283988133021404c439780ca0e5a1cfc065073d0e76032839c841f018c107420980c6082208ec0610239046603081188237018408d411780c2045a203c08b080d026e042809a883f1d7c3a9441b8ebe1bc220cc7670db900463ab8010882f1d5c352439b8ec60e6a20ac7110e1d104e38886fc88171c4437544098e221b82202c74d0e81100e3a68738875f1dac1d744018ed61cea1ffc7050e650ff639886c687d71d1436143ad8eca0eb21f1c7650d890f863aa85e8875f1d3c2f440118cda00421d6c66900210eae07a806122fd02de0c780b68753024488643a18c1618da1bcc60b21d50dde04984128167023405943698c1a159a109c06b04250d2e04984148687024c20c421780d6085a10ac06b042908f6048823c846f024411b423b812208ea176c63b05d90c2e305862e85e718e427742ef8c7213c2175c63909e50b0e31c84ec84fb01b41d4412180d20482058c08d016102be04680ae84ef18342b242398c1a15b2117c60d0ad108ae306856a8103019c04042278c1618c210dc60b0c6908663058632841718ec17941fb8c760bba0efc63b05d50596047816482c7023c0b14169811e05a20ecc63909e900261fc80088377000490641b786be43ba0d7c04d21c906360008cec82d700046744167800233920abc00119c505360008cde8293000466d41478002332a0a2c001197504c60008cb88257000466041158002335a05fc5b90c9d02de04380f302de054205ac43909210276331864e80e71ba4038c74d0dbd011e03683ae807f1cc4381400d8696191c1a14009800618042fa800922921432004c0030c8218ec01f832901a2002494481870bb619ac023800d016e206a006c003007e18ec19480d10bb61bd2004c03f00e600240068003169618ec19481a90c722cfc0078049035a44f489c8081142602743358047193e080c6df8c9507d636f2023c5fd0bea1602006c0731036000c31d803f008d0026039881b000618ec01f8329035a2d2c32086390c7a061c004800d12e648b403881310a8638a2006c0030c760ca40d6800c8013000486b8008813b000c31d923480e700fc0018b4b0c760ca40688dc90b5a176c8a740719b1e05c46884047865206b45a5800c807f000c32085ed0c0217d431e809d22e20b140d480b501d200fc048928900e2061c00c8123010248b409586331412011c0068d5e808f18e447d85a712e900fe05a80030bea180404e82c5035217f401f804700e6478c91c8589017e19aa05bc639233602da05fc81b0c82061c31c8123245a466c4b940b78b96327a039c81b0c82061c31c8123245a00344b9403f81d2000c2fa8601058a45c4320803f000606a4074808d01a6012432086010bfa17fc12d8123010207640c2811f006202c41d0837906d1011e00185f50c02027416281a922e2190431c85fd0c7e061c02391e324721624335853f0b5a36b46bc8cfd1b9e05c42bc879312e2175c200844112a9011e3208187016a17d4300809d058a18f431f80471aaa35bc29f8cf3247a11046b585450a5e108c05b8952808f02d42fa8601013a0b140238641030e18e403984e50f1a02de091922c80e7032c2ed8072808f000c02380b501d217d4300809d058a06a48b8808b01a6111c05b8d771b1e35e467a806304e613942d6914f247a11b40a38d8b1b0e02fc21183550d46101c06ac7050e4d02de0018047016a17d4300809d058a06a48b880b7000617d4300809d058a06a48b880b501d2034c3208187011618e431d8dc90b5a453c91e846d028e473c091922d126608ac8bc40b781d2011c04584e51b82375c688806304e605c406c9178816b003c04ec0030c760ce451a832480130004662881b0c8218e40c38cb902e225ca002c7630d65000e05a8e01016a37f40018009016a003c05b814d00ce050c30085f522920b0c0db863d0c820d1404786390c7e18ec002926d01aa1bcc0b480c5034e084c0e382690166062c098809d022a35fa06ac0670056084a05bc003029a019c05a91490c7e03540628081028a490c05b813a828b18fc22090dd08850356001814d00ce02d48a4808f0c8218e431f863b22ea05ac07d818b0276038c04080b787d60fa421e40b5801237840048deb001202dc936840900d618f432083490006) (q (ReplayFast.packedGroup 6 0x2d7c5ba82cf0f66203c3f8821d05520a9c2b64b75819a01ac16882cf10a60c9c407830d20892d7e1ca8ae700d201b4035909f213a42647cf903d096a2d7c30f862116df22d440782030f652d7e10c865f0bda419a573c0cf019a148242bc06900ce39ec1548ee8872b0e5416882cf1542204c5af885715ce1fd25afc4ff10a21fb4573c30d16bd0e565b7881317162dbc06680cf0a42135c5ba8ae7064e42245c68b91072a2bda5c8c30d10992e36186885a9717033c036806b0c3e2dee2ed858695cf0334067852116ea25c430f8af715e60e545734af389ae2bca5bac06d21312dbe066806b00d20afc31082c512e20a4c19246998c761a625b4c5cb0ca52d7e146861b22361db43b79123083644525abc30d22362d3e19684150ee51bae17f86ea969705840c24b2f81860a2258fc2f506912c6642b8b1389fe2142581ce5d04423d7a57dc21d202d2bde45684ff11252bce43984ff10cd204e4098aeb89fe202a573c8d309fe2282572c06d00d62a32550c7b909fe1eba546c54f0b0929b606780c30929206e325881a8e5b006410944f5847a08dc14982f705d911f623e84f50e5907460e88212947702bc509c2f90c9d083e139820e942301641c64a0981c60202200c4010dc51bc617a86f0940301a40338138938b18ec17a864e937f198487c44f187e613c41fb49b58c9a061c0c280510165268e2a782768d870da413b805b0d85266e2e2855f0a961cd420085b09303170c2a685b0925f0bfc2de80ad04d922461bd8383006102ee00b80ba8f5b23a42cb87c88f031e043d687bb8b4e164c3e147ad8f021d9406587ad0f921f0c32f85950f6a177c3d485cb040e24bc3dd47ad8eca16a42cb88e910f2135c1bc47818f021d9406580c90f5a187c1948981104a0c3c44888ec9303032c2d387a1061e1f14448c5db0b8a422a3d6c76b112216742d385a50f7e1ea42dd854f04ee0dfc3d885050f5922463b289710ed61f242d085a911ca21f42dd854f04ee0dfc4538505112125ce30f89718cbe089a3b5c76b0f0124be06580c90a2214848504781908e1e04283882e916f211c27e879a901b237427f88a68faf024c04782ee8fab009c109477d89aa08623b5c847101a1dac064877d06521f2e18780cb0122176c37a477d91461dac42385070ef91e5e24285468efb1e5c06580c901220ca42ed830f0de91dae3ea88470a0e1df23b2c8c7106a0b4445b876b125e1d943e68847052218543ea877d0f9613043eb47cb8f96042c4abc29f1297102c3b0862a8ecb1d94423880c8ecb252c01382130672255c42389710eca207a4b8c59d0f1d255e4a5834105f6255630685bb0c9d207e404875105ae207a4a5c2fb12870234048826d04ce16ec3a9493788061ba2497c2d1125e22da499c28d053d1dae16888b70ed624be2d387a2925b169c2ce87be903f0234047881f0ea124ae1208f2c922f032c0648093011e241e29082ee8ed70b4445b88470ed6169c3bd476b908e1d943b547f78fee07840f487be8fef1e7c0f187f68ed7202411480c906521dac3a8480981222024483817102ea3d62483c809011a0244786816f1e41231e06480930652000a406c77f0a0e203245bc84711131e6c28388a6908f0bf43b14845802a009c0f8481f903e0aa47a38f7302f23c4a41cc5a10f9120d606480250241207e046808f1f723d440bc8f16903718d413746fb880a1bea404c08d0122023c78c8fbb02f23d4a3b5c30f10411da606082888cd311443344753802a009c0fb4751811a023c33fc7510cfd0ab630a82ac8ea31d447ad81751e4519fe3a98fbc855b0ab4315867f0ec11d9e24a84408ecb009400a8110889f00d403b8bb5089d1d8e046808f030d1d7e0bc816f1e3d1d5e20f876e8eab030414247539eaa05e478d475182de05c4787474f8a1e20da3a6c055016507560ea81d70c111d2e30481d721f51d160e382148e831b1417f80b08e7f14b429a8f068e770144072824f01651ce60d282e702c51cce30b86548e63072411d42d985b21b5a397c7690eb1157e2a5855e8e570d3c069808f21f50dd61ba886506e622221bac37506de21d2394c06124011c9e0cb8151252e0462392c8470dc91c8602d80308e3b06fc12086e48e33155438ac6230c111c4e06385da8e2309fc17d85bd014a09b20d1c1a30202048208dc191236e046a387c5b30e0b0c0411281de8e071794329470184c21bfe07280b28dfb443c38546f58452171482e46f186320a4c0ef46eb815a062a370c6e11342168456e46e18b4e16744cd45d18ba20d3236fc4d5074117462e885468dbb13542a146d38cbe193a368c5c50ca91b3e3a1840904891b3632f86c985a20862363c7430812090a362c0e701651b0e1ac83868d6b0c2c2fb83688d67181411542df86120b7a356c28d061a0ab21adc60306d209dc02d835b070d1aae28591248b6b17142da46a586020bb2351c16105e51a862a980308d3f1844315469d8c1a02fa34dc5530aa200c234cc2f70c9d1a5609981848d1f0a3c170468793aa1cfa2dbc54b0b6d1a0617392468ceb005c0f84673a2520bf4069808d030d19c61ab83db21ed19be02b81f68cdb19bc0cb866c8cdf19bc7bb819f1fb919be0ce819903423df2336c19b03323e92334c355078a0e6434780788ccf018425c847121ea0472332c03d00c2036431b8033233a) (ReplayFast.packedGroup 6 0x3bb208dc06900ce046c09f433f80d2019c09f411b8002046c1a08b2e84b30f3c1eb90b48237142c2a18b2f076229b419c825902360f0403480671d2e3c1473c852f097222b208dc45700d601a402e83bf0786402c8288fb3215a037425c8779023509661d88a6d00da336c285806d00d2019c7498efb0e7e39cc25988ac80030ed41e28000849b09cc38e42018762327a000ccdf04020ed41dd85471542337c10083b5077600041d8806d15e6425c8038e2701ba0f3c85a83370c9e41cc0368021067e0964813803900da01ac8258221018601d43418685229a0f8c14381bd047e09340f590610b1e112613991e484b309642244af387ae0ed219bc0cf01860cda031c21d00c514ee00f801302210eee036866107762bcc29d8b7495e701b4597907107a641ca1ddc661077e0f0c5c6853b165e41ea1dac20119be01b403383b50776151c3308b2f1d990eee1dd854700ce19845978ed28777019c1dd85470cc22cbc76843b5840201a4033813f0762033c06183b5092110de74283b985ee058a1daccdf04020ee421b83b515e52ed61908ee4876b01b40338ce719ba0ed466c4af38a762ed4061806715e633d432785bd050a3b4a67ac06719e63b4a579cbb500da019c1e08af321be3b34679c33f0bd92bce033806d018616f41428ecc886f337c10083b9086e0ec42258af301860a2443fc06d00ce21fa5dac0cf019a4712579c06d00ce161c86f833f10ff3b341e08ed28b0f019c676800a8897008c009860d07150ee603680671e123bf41dd8f070a8619842f68ed4866f10dc248420199be2a840338201066e14dc1dc433784022a840338337077304cc77043379542337c10083b90b0e0ec4061806b00ce14e443f83b30266003c7548cd11db23a3c677864f089609cc13c8ebb1dae3b1c126833688970ecc0338ed90762008c0098387083a2ed407080691cde064422580c300ba0e6c35e81b906562bca678c0c3050933b6067806b00ce008c5bc8cbd8012055a43fc20100ce32f4550437582c20a4c176437186ea21fc1b8889e997b04cc76f43b984022a84036806702663b6a100ccdf15420ee4100442d819e030c216849087730ee41e4836b00da32f429b8cec997b01b40998cbc8403337c550806d040214dc09983d5078a42524a5c94b24b933be0118013071616e41c34201840204cc7fe420180da0804676c133213108061d883bf19da14f410081332121080606e800100d601a402e802300260e2c1c3860d0b72107421584390c9e04cc0be8fdb207a3e7c84d8f3701ea065c1004ced8266427266fcc8b19bd33961d884d899bf019c66f83b100da29b487e4cdf878a161c5508ce508e60a9c46d806d00ce226c2668cdf00da019c0998ceb87aa3b6a672caa1019e030c1d8849519c933a63ad9123126533960368067212a3be40998cda99c70aa48514cdf9df6336e1ea83d7217d334e7b6806d00ce0f547314aa1954201b40338e6319a60f547b64cd78046004c1c34cd380ce01b45508f6f00d2332e6658ccf876229b2550c3c51541332e29b8138993f033c0618490840311440e2c1710401070e0e281c3075d2a860338e6900d204e464585371542399a2c3c3b1019e030c033852508f6161c64f8cc7892a399a64fc525054e327c6634cc9876e3bc2663c47b0b0e0ec406780c300ce331c24a8ede998f04cc2c38067019e030c1d8847b092a3c12662c54f06d1330613c820c8b0f161c660847b0762033c061806d078a0f5c0998495217d161e1e2847b0762033c061806d1989160e2c385f70b05331624a8f6c998301a40338c8b027d32f684a83b9211d05f600f801302fa0442100c085006a026c348868d241e46d41cd80750402045a086c179021905d665e8fbf02ea3c9265ec17902de3c7265dc6110ca532e612f828082370aa413c811a993f133c26188b8992b16f4056844499170ec463ec2a709b131168f9875a882f105c72381751cf9105e0bc816f1c89043604d841702192ed6033808501161dd472684331db92bce1448ec6954301b403383bd1cc5166e036806900ce0ef473945358f72166c46942a7854e14d45738aa08a6b2bcc29a4b4b85f22d2a5d2c06700d204da5c8c06d17220efc1e48f68972301b40338e63076639825b7c4ff0fd90e561ca87ae96bf18841668970954301b403383bd07aa3bf229acae70a6a01ac0338f0920a60884550453596be01b403580690a6a197c88f82d115ce40f410c90991f3e187c5b745358a6a01a403382cf027d14d6153847300da019c1fa853496df12d45b7456d851a15b229acb91054e030c03680670a6a0eec1e982891d9914d65d2884d0fd221cc40388750a6a0a340f3829d0667448c3848332974b0f44403820310ee2e5e30f8ae497230a9c5cb847300da019c1fa8b90972f0a9c239806d00ce0fd4153886700da01ac03383bb07a63aba153cae7054d2e560f3900e97232e4443984bf11592e4625e84c910d52d7e3dc87af097a1eca49bc93705390e56450820310150a9e5af82d1072a0a9c5c6d0c70bda41fa153c069054e3ed45c680690bda3e625c6c2d116bd0a9e5af82d100da0a9c25a90c100da2dd62f6907490af01b403480671e1239ec25a8efc854f2d7c0668b75054e0b44167832710ae203a153cb5f05a201a45af80cd10a60a9c1678327101e0c347d242a790a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fe401f8cf104c201b46c28067029a17a201fc06d00d23e0c078806b1fde00dc1d8805d0046004c792808501ae00fc03a86910132026c11f841d02363fb46cf81bd0d0a0eb41b68387200501d60368f2501ae01ac7f7803700e900fe0368f2501ae01a47c180f100d63fbc01b80cd0186007c0b6817502c60b540dc8fff033a09e41548631041a1abc10e803f1fda0c5c1958281047e092c0588ff28373007c066816305aa030c03683390e723fcc68a80b180d601b47f781c104e6035c37286d500eb483c1108074815f02c4057806d037241c2057c1b9015e02c405b800100da01ac034909520923ea40788b2f06560ce46718b36815f02c405b800101ba0334061806d00d6007c009816d02f205bc0dc90491e7e3f940578163047e0b5413d8679049e409482f8d9f037a09cc392427b80da41c20dcc3d5016d05961a08164832b00040848ba482ff0334061801f002605fc1dc80ae816302c40c8806900da06547d5800100ce042466540b18762033c06180b1092905960618cb8816302dc00080dd006e02c4360920f0b5201d208dc0130a1902c629280b70002037406680c300da007c0da81b902da05e419580b102ea058c08d82f705023cba08dc06d000202dc058817902120ec408d8337079e3cf208dc06900da3424033814d0c9e14f409c40b182de05b40368067029a04241d880cd018601a400f8013016210e4217811b04f605941ff8e1906a50ffe0618013016210bc0368067029a0f341ff85f11c4e14dc16143ff82120ec4034806706a71c7409c427b80da019c0a683b11aca3f8438e83cd1fcd046e061816d002602bc0b780dd006e0334036806b00d2017400f825504c60bdc0b18fe31f8a3f447f08fcb1ef20d4c6cf80f107861a1205bc06d00ce053400083b1018601a466e8edb1ce603c408d827b1df63a4c0c88119236a1b0421b83ff1df202dc06c8e511d9a1c742c78341197102de292806700da01a4739819119ba05340da80b702f21c7472843ff8a4a019c03680691ce606440788119236a1b0435883ff19ba053406680c3003e004c07081b5016e05b40bc816f1ca23a1405880af02ca16f426d864f0a723bf42268514886f019c03680691ce6000408d8e93032203c408c91b50d820ec45368ef901c211ec0da816d02f23944033806d0186004c057823f086e3b041278ecc886f0384033806d00d239cc0c880f1023246d436086a923ce01ac75780cd003e022413981c10e521b9423a82d5036a058c0b78e84878305e41e043c3811207041d643c181b2026a13dc89300da019c2558eed076233bc036806719ba05342f48ecc816f019c03680691ce60644078806b1d5e033402e827b036a1b0435f91b5232600cc31882a51dca0cd419082d505c602dc742427b80da019c0bc8e51019a030c0368067003e004c0b6816f086e02ba0e2c1790b9105f6009802104ca07c208dc11b00020424500814589aa16942d487c682370ec406780c3092a019c0368edb00d239cc08d8efb1d260ec401180131df20514297817d0c5a06041c58ae50a6905f6033806d00d239cc08d8ce51df50516036806700d239cc08d8c8b1df5046e25984c3098e0a9c46d40018762033c0618001092a05f40a2806d00ce046c76d8ed907663b7a08dc14502fa046a0c0c06d00ce0f8c77683c71df1046e1e083c280833b2c1d98ed0800305f408d80010082019c0998e58808300040be80671d1d00060e2817d028a046c00083b100da019c0ca827b001e334472f8edb1db2115c1d983511dbe1cfc0208e4d0e3a060429d40418d2e033c061806700ba007c04280d9008245b413c827309223b5c75d841d013605b40b887391d051cfe033806d1db601a473784b908ae033c38f839f0ade15e42ee8ee284f705f408d806d00ce09ec0998e628e3b14f4327858f819e030c21d849087c70ef4664437187620dc213dc14502fa09ec08d43c380ce2e44733427b80ce0edc0998e60838b05f408d806b00ce3aa40998e5a82fb0f3c0368145078a423408d81331ed105161d8802300260e1c0be811b026600040e2817d02360f8c2c78145078a067c22b80cf00d6019c02e8e671cb60f0c21584390aea39947208e5908e203648e891d704f6176c735414580ce05141d8844b00d23d3419b853d0c9e33cc7a4458f87c607141d883c50b1d17a65978341868217a22c7c067019e030c66343e3877a07121e1c085011639042198e64838b01b40e28cd302fa0f06099811a838b05f408d80010762333c099806d00ce053422583370a7a193c01180131eba07141c34363819a007c37782f902c90716033806d1cc601a47a580dd033e01ac7b085250a16033402e841d085610e47b58f1108a600d40e28f5707820d8c0b685c8878301b406182f505ee0a1c7b241c581ba07120bec3b10896046c00080cf018601b4034802300260f0419b8387083a10ac21c83c31ece3e748498f35033e114c24a806700da3b6c06b806b207601a47ce800f00ba14f47fd864f02fa07147ec43c387820ec40118013070e10ac19b8067001e112c08d80010a1601a41e28e5f1cde3b7425c8a6d0a7a193c0be8e8305de139445443c180ce0f041e183c51dbd0f0e1de83c180da4254033806d19d50eee309862a838b03d40e2411b87760f1408d83bb00da0f5c83943bb823621fa1dac3c10796) (ReplayFast.packedGroup 6 0x100c1d784a70abd1cfe39f90b092a307a4495c28d05390d0617c8340866f191c19b48c78982132c64048ad866a0be40b0818690ff0bd4149831905d921ce2fc82f2909b213443989510a02257a439c5030a1230aa426c50509fe141c4a9481b92ce142461947e99772142449d4799898a256a3bcc28d0ef11e162e68cac8f071304563455986ce15623bcc1db053911961af846506951dde1868b228eeb13044b44741800221ca39fc28d18891ce630f85888e5f031c118472984621174222472785f61432392c00110f51c76000884c8dcb03ac040468f82861a3a36ac5a713ed1b4e5e68bc30d5e13dc5e24487890e034a31bc0230c6d1abe305865d0c9d07960f2862a8d2f131462946878c360c3432a46718212050c0c4466782b2061a31bc0cf046118ce0eb81c906d118c626584cd183118be88b86548c5b0dfc4d145c98a9e17222f4c61716d1172630f857e8b37172c5f2458f8b9631ca2abc50f0a22313a29ec4c5099e2fe229cc51316ad14d6864924e8a3f143c8534515803607da07cc0f9027d143630586d283a71a3c0e9924c89c31cbc31544c986122e8a247c1c904550e061c0844488fb33a4858447b880a1dc432a44758b961cca238c2cb057d116e00087e8889704ec1f48136886f00043c144318002219a216c4c9099612f46074417955e2b7c565847b21850ffe26584bd15990f8e06f847c8787066431743c18c92206a1dcc92b20310eb60cf866684e7181413943a9878a0f8a12cc3c504b10e7e07a8726873700f431b439384ea13821c8c06508e100d601a845a808b069c0224371807a0f021b6c30d223509ae073874080c3039c135403380c200ca103c65d040d05a631c863b02d200b48b980d1046206940014363809228221a9c63b118d0cd619a80b3003208da1a8c16105dd0d060b0833785e6181c87d4335818e08dc017834a862f11ac338424783d2091a172c29305810b8e30c865284f700ac00b81f684e70bb410582f70751097e0e3821684ab1a1c315420f8c0a1612106c607058908168b080768403013491740f981f205020e2c4690bb106fe0e0820e8237167c08d41958b3e16542d28cb082ff172c2e28c2282fb188c2a7857e82cb164c2d389e2828b046c61081318b4e278208dc5a90b4a2882086c58b0b3e167461240b79842164c60e40b581c618ca045c609058e02262ab8030810f0ca4193808585ea43ea02ec1cf046d011623384e90a3d00fe01f889b098a224a01fc4cb098222b2000c11b007e0f14033800100d20514667859b1ced010689086528023008c009838719de1102000c03f0002065408d8205008201141de83b100d6019c02e80230026021c0428eb31d2a004420e8386810b021c1d8844b19ae1074106803d01e201ac03380851d16064406c81c509fe0432042c06700ba3a34008c03d010a03c40c880d900220f02043c3b100ce021c05a8e4b0762112c1064087876203c403580671e023acc74a8e5508a20d540c88ed1010e0464358871f0aea0e7a043c067011212e47838c7d089614e467781650c9d011602083b10046004c1c383b10082008c0678b790896065421885e90089004634891ef236a09cc08c80bd07220042022c20500ce3a340208433083a0ec405b820500ce392c0c882050002019c01e80d9038a11ec7684041840a046c000803f04be01040438ccf0116149429b827b06a20114100819100ce107421781310172115c0e28e56826301ac033805d1d4e0044725408b80ce3a32043c03f02360814020808704be0004033808b026211441aa8ecb00ce3a3402280f100d6019c02e81911d923a9c31882a904f21aa48d683ad078603640de8eb91c964a0474e413180ce3b3a045c20504be019c7678195011200fc08d82050082021c12f800101e20334033805d06aa022c323864b066a04c40bf827b008a0b8c19082a502fa06fc3548033075639f20dfc06b00ce01741d6825505ca07040df8e9885cb01ac0338ea5037a3a6a12ac02104aa08da171c64b0c8e1934061801305ee28ea13dc0671d9504c632683b1019e030c0338443091e14dc765864d0886033400f801300420dc4098836305c60b0c0b1860305fe08ee0f8822a82630424033841703061e1c1b78784811700fc0ca808902360814020825f0002022c1aa8451040210741db806b00ce01747568e910022393a045c3b100ce333c666871c811303349138002810f033c03380230116021c5bc8156810f0224043808b0762033c0618067026210bc670871d092904c604383b1019e030c033848f0eea1c743bb836f19b10226043808b010a0ec406780c300ce32dc0988e53085a125429e864e810f021c0428089019a019c00f802104f6391472482e504760bfc0b1427b810e022c0618067002605fc3a0842f1d0d09ce354827324f9010601f820500ce097c02042738726046212fc2050236065401f80010302019c12f820d8762033c0618491092a33c429e84d50b7a083212fc3b719b1083667680cd0186019c00f83410c9e0a1c17f825f05ee058c20b85a50f3108161e2803e837319742a341758216224a08dc00102122802008c03d010a03c40c883c101b21a4434691b500220e6c1028116816b033c06180b4816f008c009842b070d02c61e783d5216502be0ce8cc080eb0f3c70c403f816e000403680af1ff6)) (q (ReplayFast.packedGroup 6 0x16d43828cec8023335c008853119d313fc6744d1b85f2346626189b5018e1482674c5011565335e0088531156b2af42828ab48a6300442988cbb9a3a34624eac5c50c36194a298cce90a62334c285801113aa0be40b0887f09fe14046188b171a0a0a3466b49d59a3633a40b0853110fe00442828c4116360a3430a8cd30a16171465d876d0ede448c4ea829f095218aa68dcce902c214c443f82f918d22c941468cd30a16171465d8cd78eda448c66b829e8a6314c468d80111a3b13fc68e4d1f864e444268ec5011865346e29880111a3331ac2828c429a2b119c1a5453199d20044669850b1a2a13fc2808c310c22171465d876f0ee2275433e862b0a62178a68ac2f902c234642828c41177a171465d8b570ee6345458d4d1985f231a45e285c519762d5c3b98b251a2b105414986a50659334e0b08cd305dd3436361835b05d533a60088aca9933256c4a9829905362242615c645047130a62a7822e95972b2c615850109ee30a24adc63322020da238ac60d0a9e1c523b3cbeb0a022ff23a0c5530aa23432397c2f90c6616e413b836906fa440c68646b384ee08e42a981f08ce7186c32a46378b72006c05483850e51095693f81f10532077a022c04504a918ce3028553196d14f627f8c9880230be400881610676130c2dc85210196033c206848f05d60df41c28607094600c431990fa89870324369448f88c2103421e433b8b72256c1a8417b811a024c06080cb0ecd028e21884ff0e810046051837f09b21b543598ce900220c6419d848e80230e141bf837d0b720be42168c5103be07ec14c829b1a1605ec87880c30c6e1254008448f867e123c04780c9019619ca247c38506fe0df42dc82f918a2342c68690fb0056068c350813f091e1cbc0a5442d811e0074688423b847610b429e84c2993313e464c4ce98b72028c1c282f918a233a435986d51a2a0cec0ef8605053207c41b44d1585f20dfc26c8d148117341c686801f094a022a683c02b094a341a60dcd0b03bd129e01080d281171834683808b21e201ac03685db0b1108ee60d84a70475345e27b8c629a2b06140d1813a99d316e435986f118a318cc11b4c1b98a231ac2638bfc8d67198c36a4625811e009c65b448f8b720be4880817b225a110211dcc1b097e321a051c6d50146198c2dc823b0e5202a42478d150c5a1b5417c8ce90c4a345c683806700d2346419d81df03e21aca68cc2f9026e05ec13b8605196d345e2dc87291a2a02340548d071a19130e62c84c31805345617c86030c0e1294115815d2201028e2dc80a3047700bc00d85510475028e36a866309b216e4394808d0152028c68a843d092a033c686855304ed34562dc872919d202a404686d505f218dc1188d0d1a160344015848f0242077c87d833b02f60d8c09e45c38a9a170c2d94d1388ce14824c9c5a50b4e264a555c5a51555344617681fb0122342a687c08f012207ea686c2f91a1600c40ae8cb69a170a6414d80308e531ca42214d09865a2f72683c60d0c760a642a986089a0b171465d4d0385ca0c0467ecb4f0ca933d60f0829c85c7144c171495384ee254c11c4ce9891e1bc24bdc5850b0211b487b46d3835a444212accd319d21b4c12a84f712f51dde591877712d125ee87f83f919ea317c2ab8b7484ab33a436983f909ee318c12a854f0b4a2fec316897b005e006c1ac81f1045d18b62dc862c8dab18342dc8a128da70be431d85c5185616e436a850d0c4e1b4c67e8b251a031a1c1868b4e99fb43fc67e8cf518cd33f61fc873306020b92615cc5b09f630aa36ac6d518d533ee0e681f099f347cc3b64cf5915e1722172c62105260be41724cf38b8a186432a4ced8b8a16c4675c5e50ca933a6665896499cb090c671c0710e1a0cb266bc1090309332e6658cd709fe0d0652f8c6f03d2318452f82f902c20d041798c57044a181c1768301249e1db420c82429997335c6348ca7199632bc66d8b3719c2162c6554ce18c3e05841a0840d05e601742ed86030b01337e0f0892a99b71414620497b868622b41a0496592ca25ea66bccd719b6259627f850312c9336e66b897b98d2141c4bd4cd799a2334e1a088ad0b72256a172c1df00ba0b92668cccf18c313fc27b8c60999f2cdc634408b8c7600c414c808a999716746534c9b86b20d0a537cbd914de326c59f8cc983d215b2172c2cf05c9331e0f481e7131133065388951168132e60f481e71319322e30185f9191532de11b90fa993f0a344ab4c8b8422162263ec109126526060f08a168e6717344c091530e653116305863b05261884304448f891e08da61cc5fb0b09308e59184f71649307652b84f714b1257624f8a548a4f149c27b84fd12bd149e62d850312b909563088c5b18be2dd44c0852704a93066149820a97cb07a45c8c30d0ad92e3624f8c5896eb26048a98af292df141c4b74b698bf6084c2c4448f8aa6123a59bc4f909fe325a4b7c4f909fe25ba597c2130b09284e31d8a1295e7173430b8652959713e428284ff18712a8610190128803100414e4a3b83c227e2504c2250de1278e14986f106321884166805d0581249e27f89268a6b0bb431583010a6a1d62350c23906d20e1435049e18d2e31924b4cb4f0d0d256e17c816105e6180c3039101045610cc0c349538c0a4402253c4c1099a301a201c54b051a186c49586e90dc6) (q (ReplayFast.packedGroup 6 0x171424f868716661dba171c6d30b8a221c0f4843f0d0e0b8c598443f8a961db43b8873708321cf433e855f049216c421f85e2910f2a2429c8ac68da72b3c59d86d319911c0e5e98bcf15362bf430c849f0a261c0a3a1ccf318f11b4e1868b3a8c6707a4146849f09e71874279892a8a9313e4535440f8c3a0a3427944098152062a19dc16105f2103c4438d0a848f058417c842f024e181c31282ed21f632dc18082252216308c0b082f9085e181c87d805d044a0bb418086250676180c2fc804501a21b4c0e2818705de02541fc85b70e861024123873314e90cee0b0804505f210bc30382ed21f60c041128ac70c320fba022c0110a9231742a4804513c6197c305801105f2058421789c50c06181c2df862505da43ec65b912906020c6c02e84a7081a0d44285846f08d61ce454384ff0cae2afc6378b2718da1dbc146833a8a93152427b84ff0b4227d22a4c633008a278c32f860b00220be40b0842f138a126430186070c4a0bb487d8cb706020c6c02e84ff0b7e313c8948c571656129c30c924f051a10343b7841f06a21524237846b0e7231ca627c16105f243ec11282ed06360c0465b86250c16197c4e285bf2252308e253840d06a2295e2858a5696670a3430e841e8c6718cc022801105f20584217860705da43ec65b8021044a0c6c180860b0cbe27140b085bf22520d3c20683510a1613fc5618a578b8a14ca4a9c14303091c0e146875713a9155e2a486d68a6708648a9865886631c0c2d94045808a254c27b84ff0aae31841988619189d10fe04a836b07f210fa198c5c50ca61dc43b9867d082a178c299833106020c341728a56950f186430d8b3294af13fc611474b89ee13fc52b472f86da123e88b892a88f7186430d8a86882f171484143ef8b8a0d0623d82198a9616ca0e2c5db0b010116022812782c20be42178607196e43ec00c88ad0986148406380b3030d048e31d874b196d0116022816100220be466985f90c0e128465b90fb003201741c58123098614843a0848f059e086416281270309048e17c816119a6181c88582ed060243ec112804500220bbc1fc8ce1081a071424a834107de00440b0812305dd0fbe27f873318d9048e27f8122868306dc665841682470fe466b83410b6e10143b8924f0e663152022c04502c2004417c842f0bf2181c2508cb721f6006402e84d7030a0e3445684c30e5e1d0429082cf08d60b1409183ee915b058445682ee885f058417c86a305d6130c68942198c0e17e43228c99059e0862022c2f902c2334c30384d70bf201143828740808b058417c8cd30c0e43ec02e862509ae17e4301860b0c76034436985db030e0bbc2c08433085e01141f6498789fe261a66bcac30e662b0264cc16105f218943a086d31931334e0b082f905d61a8c20684c30a4132661778c5f886a061a62ec4ff09ee31724a9c4ff12a531462cf85a113b510fe239843e92a713dc5e147f58dfa0a7a387c4ff1585121e092818488ff1034177408b88fe121a022c361008d0046045870f02c201143f680108e5f1b140c3408b8e1e058402284ff0fea004639782f902c2334c26180110116254a008ccd3002218ec17c850d02c234625fdd0cb0c55256e2d389a69137119c189445d88ba0c4a387c0450a6314c4319c4ff09ee2aea298cabd09f22b3a022c2f90a62011432f86d50e1e05843bb83790c651dde2fd874785a225c2387c5310e1e01121bcc4d705a20de212ac0550311011600882f9008a0584669850b09860a9c397808b0e82181c17580930e8d022e0b082f90022334c28582a70e5e0a4c68d895a808b0114045825515951ace5e185c50eed01160228aca8c6718cc65b9101003200bc1c3822e8b6b224413b435b8b8a1a1a022c6370b7201141ad837f0d650d6e27b84ff17f6165462f42558022187c572854f05f216e431b872f06d2056419382548117004430f854f05f2183431d8293188a022c44d815d06b616d4322822705ca129415983610b090d6e2a78c450c3e0d6c3228bfd859e089a045c2f9052618942a785b90c6e09dc1be808a92a71d0430388bf9a260baa443c0a9030d1d0619382ec867715345ba841f07f222fa022c011008a0cec32f86d50e82278c5658cd30a16221c30f82d1044d221e56588870a0a319c59286170a9a2bcc5ba828d0eda0fe436b88bf89320baa45ec5f905d5221e5288c3f163627ac579828d03c233e219dc33b008a221a44dc2930c4232dc0178d06910f0be40088acb19a6142c153889b0a0a221c3a3489b8a160a9c17c8acb113a1d1e68d8633193234323a0ccdb18d10cee00880450e821d1c19d850b054e1cbe2dc82f912a60dfc1c2817b0e5d1d1e27c88bf0c6e22f4397474185f216e4022889b113a2f143a0833b0a16256c1498b5716491d0631b872e808b00440b080450e1f197c36a8aca808b05840228aca8b6b268c1bd84a4808b004417c85b902c218dc047804509f222f45e9874104ee0da41be81db18a216d468581df16760c042b64705859e086a2dac08f02c218dc45e874102c216e40ae8c4504ee0df4252404585f205846348bc5008a1714382874721921a1c61182930b6a1c3a382c5b90e091c3e3a487470e7a432432986590bca1c3a2dac29318d20be42dc85c502c2316c26f85b50e0b178c239843d06fe2ff42d489f68b6b1d243a3873d2192) (ReplayFast.packedGroup 6 0x29ba1b9c6070ffa1fec1b9809d82c202721f7cbcb14be2b0c5f28b2a86e713e456842e3802217ec312801105260a2c171843f09f2152c279865906e6298c51883ef093616da1b9c1e906e607a42018b0c89e719642cf8aa885c7152c00882930bf60a2c26186b30abe13cc1718a3f14aa28bc2dbcb330b8a1dbc34344f38a961acc2af865d061613442cf84f28abf2ae454c8a8508f6171424f85358eae1a1a279c54b17f218cc58444c3802210fe17c863b0d5e181c205c16118be0baa1f0c1e90c362544397828d081613741f043ef89f229021b9c3730a990c7e18f842f09120fbc21f8505189910fe17c816121f60894176830114ae22b21f7c48918ee316430c82f902c20bb487d8301044a0fba18fc697063d0d4617c815909850c7e1a88535063e31dc202c4f91945086630c854b158a1714329876d0ede1cf4599821914122cb21a8c31f18ee2fa427c8ca314fe0be40b082ed21f60c041128187012a338c122431f8abe0c7c27c82f914e231fc30c85c515a607a421f86550602077c11286c704310c7e00882f902c20bb487d8301044a13cc28c831f06a20fe42db84050ee21b44355c6190c362ce22afcc5914c218643558c630a26157c0f189fe8d57004417c816121f60894279851906a2061c1fc80950d9e16da34bc0110da614d434b81590d551b4e369801109f2196462846d380220be431d86af0da61b6c32c859f18251b6e00882f90c761abc36980110cb217142cf8baf180a18646808d0316191b5e30f865a8da70be40b08c9905da1b2618f84f28d57197436e84d50a4612042a346978022197417c863b0d5e061c21d84d50a8d196e32e84d10615196632e84d10f2d189632e84d50d9114d617c816105da0c6c279c2f90c4a00440b08cb722160084069840d0a2e0d42244c48909f2129e27d8c328913318c2828c3a88ff152c279440f9682103c660442f85f2004431d85bf0d5d0cee242831085c712744ae405d893a2e32022c4890902034a008c535085e004402e88cf11a2319428284f9187a324c0b080450c0e027619d82ea808b10bc02e801118ca13e464981610a0a30f40228ca905f232dc885809d02c20be417683010c22234418f82e3094d0276217805d0022319427c8c9315aa141461e8045195218446538b4308fe027229ac42f002201740228ca9118e31920ebc4ff18dd0176217801100ba075c62e405d80ba13fc217801105f2196462e8c5302c2184429a4659918e1a5a044c5550111157e2e2843f0ca5138630884e08aaf13fc4fa442f8b3a017204ec04505f218ec0b0842f21f61d042f884c305de22b40c384350139153649b855e89e707a414684f28a67168450a42e38c5610343ac835121921aaa02ec04500220b94022805d05c632bc53c8ad90a6607a4149854c8a6714cc02282e315b2017429e804514f207a4657816110fe15365a3828d0c3612b46434533808a017429e82e3008a2f7c657854b15b229e446e805d05f2058426f82ed21f632dc5a38301063e08942828c432216129c20682eb06a2142c235846f0a66322c3c2441f851a186c20f42e389fe01720ebc607085d01760228c6b00ba2b140eb8b2d05c621fa0ebcc771a2e152c17c81610a9a0bb40fd8607044a1a8c28581d68a9b058445288a706020c6c2808c332252034c20682eb18b21264599876f249d075e2e289d522a616ca02ec04518d6345c0228c6b158a2f3463b854b114a298445382f902c2140461984df165a0a4c17690fb196e0c0418f822500ba075c885834f081a0bac1a885f90a16173c23585330b12173463a44df83d22544146861b0e5e1b8c1d7850b09321a8a172cca909fe31c2171c1611a2d049e1128242808b049c022801118ca0b942a684df05c5153609380450022100226fc0450022049c17289e31686329c56a861b08ff1714146801105f205848948ca7119e3204669849b0bf2180c30382ed21f60c0418d805d069e1954206876d06a21b5c235846f0a9a1624652440189f2324a172c0450022049c5ed847f192610045a18127008a004465385c519020b94289861906022d3c32d4401824e0114008840088ff0114008812714e60be46538161190211fc14982e521f60c042e28619044a19543b68419048a02540c3447f824e01140088b4308032f6c6538247861a17144b44127824e091c171c65f0c1600442df89c4848f01141238ccf008a091c6348247008a049c4f18b4505f2058430d912915ae0a3446b88d9190a334c24d86030c0e0bb487d8301063601741a7840d06a2142c2e7846b22361ce43b685571955049e022824714ee2b5c5ee8127192e07a464286190a261cbc5a282e50602195c3b984151a11049e0938045048e32140b08bdd14ee2b5c0f488d705f2334c30c860721f60bb411283012216090c2b686db168a432418f86570e56142c23f4247808a091c2d08a02848f011412382e313c6152c26f8619093e144c20085c50ca61dbc59985a1135d1006022840089bf2b3c5358c79167607a430c828d18b612b62a5849b075e1cd4371855f095a0a82200c5a113310b8e1238acb008a091c17182e506021cdc3698703080216844c4440183d2171421f86590caa137c2f3840119d91c0e5a787028e6f16844e7470399e62b1a369cacf14d61d0c0f485c5087d0b8e2a5870305c628ac5358a651466)))) (q (q (ReplayFast.packedGroup 6 0xea605883a91172033406186cd059e0a2419382ad20d911c636682cf10a60ab419743a98f721444153818080c73e5c25c9072806b033c06685210f7201ac00f8013004204440b68af70a22215c1538a5520a6000480680dd0752130c13c806320fe40a40f8823f04b600d47a243a98a2213840c04163875240f2058c695054e22a42fc8ae70f0e0bcc0a186a30f72188446d81630a5a02c431384710d2e490437b87090f2d1e1e0b184bb00d2019c29d81388d2b058c01f816314aa22e20f2c16105f21a520b1c787054e07940b147878162079423887b9019a01b403589331172188430f832711b622d4186800114ae135c8528575208511c63dc8861054e144442941e581622c640f288a908e107963dc84710f0e17e428582f3028607940d887b90a16183c315875b0dee14442fc8791033e1e223c8c5f906121e263c486a31061079630781e48f0f11c43dc85110fe111c63dc80b10c1e033c066862b0eb243243c386230a4211c42f4885a88e3183c31585030c461d6486484e1061213dc40584710f222bcc3ca44718bf21a8c238480b91862bcc46447878f722bac3c3860f0c561d64864836c8f0f1ee40588b12855b214c186880e82eb0be417640b181620ab43dc40b1816200fc0ba44c380d601a482982a91f6d11c62f4884082eb1e1c0a180cf019a14840ba8a650f7202c430784c308e20c0418c86570eda1bdc0cf84ff1059130e2fc84ff10161384187882d0d46130a3c3c0cf019a1484439447180d601a423844c38a061e1a16ec06d00ce3bf42bc8f0a855b13fc27b8896833f0a3c16e4175855a067c53280b1115224cc53684c3051e136c307806900ce00fc31589570eb60424078883b02ea1bdc354919302a604dc92082cb101d29b63dc89331152142c53280b10c1e17e4351878914da236c1468175007e255a536c06b00d20c6423842ad855a24ce28887b8855b02c453282ad101e188c45a82cb00da01ac0348f9d0aea3e2a156c8a90a16183c2fc828d007e18ac156875b061e448c26186a30f1205d44994a6b85220aaa532cb6f0f71297e2e08040875301a41548f9e830313fc45240b18162058e45284ff0f7102c61538ae70cbe297c26b88a90bd617e43dc806d00ce295c179816314da33bc0c083a9016122a63dc85110a1e22a2531c00114ad297e31080cd00ce0b4407c4a578a2221aa0b1c587019a007c4e2864f05fa058a46dc511101d233e03580690c0a17dc16247b9919e1ee2469c29106060aaa467c8cf0b4e236a467c8d3172e168446748d38b2e234a52ac03f114a12f446d496f8cc21512293c96f0a4d1b7632e86dc873703641cd49e38b76278a3fec63b0ff91df6310865d059e1df2525c6391c5a19ac87f80028feb064441d427f84fe034a318c7f50f2d133e3188c01099e31a2523c23d04dd290e1848cfc948302340498442947f023c04982ea8ee309643b88ef29467047c162442d85f2023c04880c90baa10b2518c0e3016526964d28bbb0a0a2f0a442c4f90a0a22121b9c61106e528be17e818a8ecf1d9c27f850517e12826311858493c7154c0f683688c5f0c24317924c85bf08a416f49b98452090a4d4c50b0a85269627c84fb17711e160f08784932b14144ca4969811e024487d43b987724152443c093110d25760d682ec926f416c7988241203d237651f84ff1485235e060828088ff057c23f48ad8c9e49a40c341d38452074a33ac02b0ce9229e2c381870316023c3fe80fb24620164001888786b200c23a0c74116d613345c0474189961d021a1c3430aa20d64115483b81e204623fec02f005618e4377916901a21fee5bc80028dcf1b9c14e43738c320dca356c61b0d591e5e184832e8f0b0cb437e924c8ee30edc77d47438946057c3a18d1505d51d0e16182f30696057c87846d38bf225ea355c6230db618222afc55f0d551a9e36986a713491d062678b648e7307849264737979a0c245c447359496132c52346db852a1b6a24fc06b093d0d7602a835c8e5706ac09f4703823e04e236dc29700611b4e186830f13711b1e00087a68d6718445fd40418c220102355cb61061e2c1234bc82d107612f44184633815a1102312d03315f63b1a2dbcb55061e2be22afc30d06122bd22a0c41b0edd03f607e80ff0c1114e626b830a8a6b184435544f3a066088476344df859e0b02261c83b0a2220c2247c48f0d0d12b61019106893f01a40668325057d126e050818688ff128c179443f860615b2217c9950a0a265a207c9cb0a0a2732205c9ab080b14144d4440383f606b42ea43ef890a15021b9c617191d0c7e2348db685c7004410cc66105f20c6492f405d8b3a017204ec30d0659017618f82e30be60be431d805d0b7e193c24480110cc20a4c303840e80bb0a4c2f9828b0c0e004417c863b06e6198432783ef00ba027420286ab09f229c463f81e90959027617c840a80bb211c62c88a518ee0274631805d0a26086204ec60701390fbe330859f06762ac21b9c2930516100c1b9842f07de152c6488ca316a614e45f4442f8526181c008840f85f2058435182eb0a32024c68f437394c231dc5968bcd06e6152c26f440395462b145718acd151e152c2e2849b0c3214d21f7c4f918fe126c207437398b2298463b8b2d18c6127c23f42e3885e00442fd862505c60a4c1f78373098613e45ec8b3f061a) (ReplayFast.packedGroup 6 0xc2410a8eaa855307d408c8085002a0244013808f05260bc40fc82a90aea0f843ee87f7042a3a621f0c0850aea005401381f90232164401382150f3e1e740f48e98855300540138091011e0a4c17881f90de2030446f87f90fbe07a41408e9c83eb046404280c905520af42ba88df11d22064473854b084a181c0fa83e10e8e0c9a1f0c7f90d961d943ef885d147e0f8446241f581920ca40fa4425819202440478087041607d215ec0cb0bba0af21d6c2d7104e0c3440142bd804e085c0498eb101220af475b857111cd0aa62fd8027042e0324048808f010e082c0fa882111ce21242ba830f1d5507d641a8027042e032c04885df03ea0aa415e857510320c3c42142bd9d4a16b475b42a99d7a16b477541f5804e085c0498ee71cea3ac42bb82a9103104660648091011e07d408c85fb0c46021a08cc42507260af40fa856f010a03240498091011e26042bf8605010e0a9432881191e0612e43da85a11165046604783ad0b5a3c2c08c8e88875b024404783ad1d0119463e285a111c1115e0658b7a884b024c04782eb0bf2180c4c0857e857b024c04782bd07260bac2fc8603071348e42bf42bd871207d406580c9004a048431182bd16f50e262b78085012600a400a808f1cda39ec73a84e508ae0d541c484070e4647441cc83b1076e0e2c73843899cf6024c73a808f1cda13940468e43084639dc1c487d711990e260498e75011a390c06580c10052005420e84251ce20e2436b849283eb07040fa861f01961f545bd4391819603242904119832e03d425c83910e3643cc08c41f58c3e032c06480c1011a00540488027011e2d7c60c82cf044e1914323865d0bb61484144826d03ea090475e8ec30ca23b123dfc015004e07dc048808f061221643f387a503ce39fc16b8e9a8ecb024404784748d97024404782f703f511d617a81fa875b03d41d68ec28483023404882670482168447087dd045220fa120c7c5008208a43d141c190722392042c7bf010a3b6c12081c1147e0e4e06580c90a45093616b8ee483830324048808f0bf2180c3038585049a023c74280911d823b9410581c0849b0acc0434241811e3a140498a6283830b5c4254085811e3a140488ec101263bdc06580c90c3e0214113865d0bb6148477f847505de295a042c08d018200540488027010a2d7c0fb81c10512099a0e0c8d71d99021630f856f0122009c04782130b0a18140e080850ec9070601382131d5e005450980911d82087c0e086cb089107060488ec10382023c742808d1ca20324120824d07260b545da47bf9462162c2cb87be94c70bbc23a88cc94af16b44654a559dfe15cc7574a318f86005401382151d5e087c509c1f71d45260606585da8d4316e435049358b7209da420c54f108124c64c0893509fe24c24c0c5030a0e2e024b0cbc50a0624ea4aec96709fe25f24a5c50309fe2582499c0df1bd9236e63881e713fd23264cc8ad503c628aa461ccc7130229ca454c60d009a07dc0e481f30c9619241b181af04d922863068c6513ee079c55e489782c221fa43ec433071921e6306860b15ba042c4bf4873835a150a42dc60d0c16216c50588618b3a281242dc60d0c16169c2d08c8c8917190c245854690af0a3c11482e090a70c0c1964841839e1622418c0fd006120b611a82f0903b16ec1b4480b834e25723fac20314d51e5e32681868f2b00bc013802100320be460d466f838e19ba3c8c04914611e2602986c48f0f1fec1ac80028eb30c3c14882da847316e411c4757a10a15d481c46cd96ba0c3c5804697896a1fd234ad017043e40ca2bbc577208e15c482745778aea15cc85e44f38aee13cc510858b144919fe51089a103d226322bcc1e103c62b722bbc5a70b3a164c50f4569861e19fa2b3c04d19f513ce2d085971961138643c859310f9130e3ea80d2896f0bf40c344759dfa139477b419383263dda238c35508a20e621d4c0c501a212421cbd12d0a8d0d9e02681f703e20b762dd8276857f03842b441cf839e084a156cb4f08e909e60e182eb05e608bc1ac8d14840b08440f841c38c060bcc17583671a2906063ab865682c70c74006406f80de13ca058c2f905da17cc0fd8091142616f4888404181220234133879c807f11441aa8396806f184c4a5403594ca02c401a803f15ee1ee401b84bb0a2201042e08180806f070c01a803f15ee058c25d80cf019a14843dc81330a22297c000806b00d2019c2888041040a3e3c7f88eb5006e3d8a102c06d00d215e416e90091f563dbc01bc0dd006600dc10241c3816200d401f8af709761ee41dd87592192184c06780cd0a4201b4034828d0a22493c02085c10302070c15485791f55070e036806b00d241347c78577096e0eba0c0c4ff00da01ac3d788a10b12153c2d1889e82c712ec3dc83bb0eb2432406780cd0a42058c25d87b907761d64864806b00d21444927804106020afc2e2881c82c701ac2888163249d00fe3dc8181006a1ee415384d714c500d60348067006a04f401a80cf019a14843dc806d00d601a41568611007e1a7c3ac90c915ee144492790c520a63edc7a784c304f212dc2ba80f1033a045c0e18566807f00fc156c7b907520ab428884bd054e2292156c3a90f7202c406680c300ce1fc445c82a70a5a1b34167847110a60a244078327055a1ecc385828d0dce106c883821d1d91)) (q (ReplayFast.packedGroup 6 0x28fc257860705b2082c4254083904a0324049808f10c60c9c18690ab09c63f7a037c041019600a4023405f851e18c2020c0850182052c043806f00820a244a140418082085c04380c10502088c02f8093011a020c00a8091004e023c0f88241202e40747e1901b1e4e405410a82b7056611441aa83c501ae15bc7c390190732065c13a867680df085c310864717f9010610b808700820b3c31080c9044e0c94323824c8083021c3d282170c42032c060808d002a0244013808f18321e8c16782270c8a191c03783090512176c10a804104da17240ff4217810e032410b87a50f4209cc3bd8291064e0c343a84273852209ca020c3b900810a4608487a10f4a007406480cb0182130c3cf828d053e1b8c86486ed0d0e441c2e085730b061f0a139c08d011e060a120c0c1002a009c1204217803a032406580c10986021c00a8027064e085c3658241850207c40ee4217810e032400e80cb0182130c10b850b07260e842cb845710322d5c42e42178126023c1778087003a032406580c10986088410b83270126024404782411f8e40bc81684e5106e215418188108483021c00e80c9019603042618221042e20d404783270cda017c049808d010609047e68fcb1e2e3dd47e48453078a035c25c82750cee00fa120c835010e03241938221003a032c06084c301260eb48208f8d207e139425c88aa842f03241938091011e40c482283ad1f9d01be06580c9003a0304049808d00520054048808f0c8a191c32e85db1a22148414482ef04da01bc0fac0c105121e943d1850f0f39021e5af878101922d7c048808f0eca1ddc04341dd8442088c807414b9112211c04287c903ba007406480cb0182052a0eec86311121f2447680850442017c0608093011a020c0488027011e07d460c884b03ba0a043f182292056416482b8f2920aa08541e2845106aa035c18383050ade474a0eec0c105120bfc0ee41f591120324048808f0ba90776046809104da07062dd81c08297130c169828900dd046630685bb137d02160a581dd023202143d6877d03ea032c2ec821702f716e40bd4217804e085406580c10926085c46a888d08f23b4210bc241042e3ada0bdc17b06fe2902126c29312d109062b985712069085e2ba8efe83bb052c0ee8118841f0244047829305e10776060828916be1eb20a5c119010a26040be4119855204643aa811902960244047820f0f021b2c178833903ba17ec4b888e8841f1da408c414b81820054040828906f21eb208cc0850232052c1078241049a0324060801501020c9c013801503e2085c06583790bbe209447688010fc623a43e481e10b9a2a82126c08d012216ec212424181921e04190420f829604640648091011e0c9c04381dd0bf61d1c474414b8232009c10980c90122023c1078086823302142b38119049a209443182410296212c1818ec88297024404781fb04e619340a5424190c620940488027011e23a410b82411096082c0fd860705f228fc3cd84fd1199090612083030aea3aaa126c0850232159c126829103ba2172148c0270a9e187c597424d810a0464126829103bb032c2ef8027042e077452a42918196177c40c88e70b8a0c34775424d8196176c2e442418122023c760824d1d0907762ba82bc829744d4662411986a60a440a584170a3e0c240ee824102310ee60468091077104660488119104107760a584170612023404883e10f9a16ec133826d0fca076c17f828f03ba1b9c3bf81711e590f86148851f0612090641a80cb01920074060808d002a023c04084c309ae0f8418590e713020e4c30f812f0306207c120878b0f1a144c853451f81960324049808d0122009c04786450c8e197413685210bb60bbc2e482170612143c3ed87df0a3e1f62287c30901221bd483788d90a1e232a20bc29101960324049808f109214e432e8521107a176c177874f082d14e614880c1002a02043d184d70b2e0c2c30f884282970a442b3814b104d0a46048808f03f61b2c32686470521052e2b3880502961f3c3e5885e8523030400a80270102135c0f886b48297201414880c1011a02442dd826704da1f9c0ed814b0c8e1e9414e85390dc6183c30f86ed061e1fd442e43538ace0d4c4314567811a02443b2876b0b760bec13643538f922094306832b06a6212c181856886a7007406480cb0182130c1a98091011e082c36582d30c0e17ec2b386948ad30cac00e80c90196030426182a911d20b4c3ab42a98182007406480cb0986176c2c1411984524152042c08505520462212c2f704d9046608c81c0841f17ec10742738122023c105827318710906046808f03061e4c421856910310766046808f030620543c7881f107d046606580c9003a030404680150122009c04780810986135c1bc832705120f841c981190bf6187c0ec820b025e060c0fb824110121e4c3c785910ef5046606080150102196c22b811887c3032c0648093011e0e8432d89068743024c04788bc83b3024c2fc808f03b2187c1d08118855302140e081f58c42030400a808109ae1c1208cc1190b16234427b88c08233235427b88c4810b07d408c80c905520214474884316be0c9442e8309002a009c10a87c303ee3aac10f8ea0810b0aa40fa8119010a15d41f085910f9203240138b5f064a08543d187bf1d550f86064802711ca20fc5af832510b2) (q (ReplayFast.packedGroup 6 0x44d41528101225a116411f8fa320d6199412d8f3888b345bc225419d9f2a41ec838907d0d2e12d422c4101803a071c0268067020206721bbc37708d22de20aad135009a071c0fb837b02aa0b2c225811f21e2176a22cc459044d0dde049846906ee136c2e645d586f6023c44881070d55174625a8226860f071c4438297038207dc09d856106fe0ae430484a3193508ce1bf81f681ff03fc38a81f6833b22440fb4199896a00fa0cbc04d0465064e18380028323014c0fb418f831e065c0c8819d1f79063e0c9818f03323e020c9c1931ee517360358031042a084c25187148b87031406884948b6b0bd40ef45b380ce012c41845af8a1214144a34591821e060a2c1c81b0a0e14144ac457781da12522bac6450a8d15ce0d384670de600b45bc45718bf618142c0456989f225d22b3c3610b110cbe1dc832e8a7b0b4c09d4539855a2b02291c1db1989147e4f185b48a3b189c169451380da0fd438e450f9502246c0858ae887f70fec184830f1239139627f891489c7141c48044e192c2141c27f893e89b7181414b85b489930c24156402b80561322261c603098512e631d84b880bb156c02e407987aa01e2245c6610a85086e167821a885b134c2454029805210b2264c0170e85130e25086d289731904453442d802a10b2257c1b7152a110203cc039044601e2106c5f9041910f62dc848506fe10f224bc0710491115e1fb851d07e9108e211870f15ad0e262a783888847267c2118ae308ae2b7c36b85a9155d06e626a81b888af165c4cf44558efa0482229c66105fa17441a9444f8212254a219c655092e178a212c5bd0d31108e2d3899e882f151c8968138880f17142e58cb487fb118c24a43e580b20e2a1f0d1230e1248821dcd11905550eb618682ac8757140c48243298a46058419443a1832206d211cc37f04710d861b090f684eb19844e2424b849609d2028c18700a206121ccc05700a606221c9c2290b8506562d986fb05b502de0ca80b68437135c310821a86f30bfc0c24355890a11121a9c66105fa0d1a190c5bd09210c1e91c866a83ff01ac0ff430580e60a7216cc5bb04550b1e4fb84f914190af611487588553043c3754291963614145924287835a14820a9c95d0a0e140c635410d8a7a345c63540d58b7a18ca04dc2fd0691001e22680db084613940a986bb0d7203543498407000e026a05bc10d016d093e072824f05090a06219874c83ff071c0ff41eb843a06f401c807903d60ff43454275809a49fa139c2b7028109360769194823b136c291403f823a43d401f42418c4608442c0407781ba01da0eac1d50479089e358871f0739085e0d4812082070aec30482c702061292107c3550731082e03380e901a507fe163872080f3037c03c41f9865a1bf467a41f589922f8a0eec1dd15fe0c3c5ad41dd861a0c2457741d98d9a0c341848af082ef369c69b81771b410706306823282ef12d442d417180b60e3206bc0d7089d052e02a860d0295054602c811082970d6443e40c98c16052c06484bd098a2b12064c14b0c160324450414b8c1a182c0a588a1098232a40f38a1c8297183430584bd098a236a07ac9f91442032e2608a048193130456c40c18182088410f8e9e818340441118ea8810b1354185408389fe140c47b404f809e077474e404f8446087c753404781ea1a443468693236a00141f583ab22c60542020c0e9009e0202012c3d904ed007600e892d0082009426d80850c5a011a037c5db02f9010600e81710b4e1ea2012c01d01960304049808d004a00540488027011e032408481110f2e01bc3eb850b030e12dc32382f905fe0a1c04184411482052c0e0817b092a07e402083e5126d052e047809305d6180c2fc801d0c4e032c014833b21ee176c2bf85a509c1020e00e8083029605dc41784c1106505de92e86e3219205dc26085051105052e0a587ee810707d40ec801d006e020c282889483eb20bc282882a83b31fbc28287ea8383070426084cb1161070644a84c5113905de68288a282e3169400e414b89821fca064c01d0b4e023404781830ef600742d385070f6102163dd801c810720ac01b888280df00742d387b6808f221444c84fb1101010600e859d0fb9007600e806f1019007602080cb0052011c0658029008243dc1bc80830c3e01bc06580c9003a0304049808d0122023c26b830b0436260419285210c8a191c167883505de0a24261826d0b0207d42a780850b420762042c08d004a005404781870221020e4c080410106032c014864709ae1152041c61f0122009c047824d21f61814042406f8082032c014806f21ee1b5c023406f80de1f8c476808305f602443308041071e032c0468015004e176c2e28a4b038209bc31a864e80df024403780830de2212c47688470f36032c0468091011e08a42e285db1fa63cac0b88ff6810701bc06580c901820234048808f11da020c2ed83250baa1714107879b050e3ccc0bb8fd6810701bc4318091011e3064041884a810f16f4868408391da032c0468091011e176c2e283091e761bd47ef87e302ee1e6c17f818680df01bc02080cb019200a401290f7117604840418087116e2332043c0cb004e28fc2ed85f90c06021610985808107209430e88ed019603240498091011e218c2ed83270b8a0c347d38687215641747ef876d0b5e020c26988cd215e) (ReplayFast.packedGroup 6 0x116c403850719be10dc3e882fd12aa033200fc0a3002700d4011801f0596007c01186610b0e01ac0338013004201a406182fb0c9e16ec06081068187030c03580670026008414281f10c4901a603580690be617ac16240c180d6019c12e80c0803f007c2d38822803f134c00f850b0916008a00fc01f0eda169c4ea88ea803f008c2698a010026007c08882fd021219842c391230b4e1ffc14682a119be079c3f0895511c5018e26a833e809f0be41ba4037830a09ac0c14023806e018c16781030046013c3e387bd0b1a1f02027c0210026008c0fb80c300d6019c027406d8b261f02011c023019e1ebc0368067006a134c1f9837f032d008e2d38023006e018c16780cf114a08e40824023819e040c0338023002600840f881170ac213c42698034822f16ec03185a7006e0b3c06788a504ee0dfc082c505111d040e031862315ca00dc03182cf0206238c2d387bc8207168401b8063059e16743e340cf806e018c167872500021e9c067859910ed033e000862315ca03362d1887480c7018c00080cd10f61e9c061806b00ce033c027c289009d033e000880708b60a343d38103002600840ed81f712562e5c37188770dda12b2031c10503b6018c067810317221fb2082c0370a3a018c082806900ce007c009811711490416031806b033233c40828b8b0fda1f4c3d7839503c2403a0ccc0cd00c6030c03587ed114a06645c582890f5e227c1ca8b948333161c0aa8034831f0bfc05685bd04e1055617f85bb0d5d018e0c78155006e030c14482d309ae018c32c81978a0a1eaa0c7c155019e00dc061806d00d601a414482d309ae018c36b8659031e065c1018f89096a40d20cbc5051115063e035806702d33b4c110903680c701b403487b9054e12f40314155819a033c08180c300d6019c45c82890f661fc40278b8b03b622d42e5848e822f135c0888138819f033c082c2d3006d033e40986d7102e203c26980c30512033c03680690b96177408240cd8a3a00de01a803709a60cfa01bcba502120334392800100d2019c00f80130042116c2188111027e12ec27c850510e221944358613006e255c414828b05f205840c390fb015a08da087c10f099a131c449410f90d6130443340cd80d601a4066820d119e311424f41059f3641dc25a9080819b0414066832702060004087806d00d6201c43a830d172e1d5c43b410f971600042c58876820f07dc3124105840e00d2081c0350e3a134c38e80670a261214427850510a1040602c825481e730ac078c30b0bee08ba077c553038e0da2074c8c31191011e023859d0289011e08d81450b42279201ec38b070e16e46624005809a071c0028081018e1d140238565007903862828bf681b314145f64047809a00140408713008d02e615d80990205011e0e3804d0426011c3a240b585ee077a002c0050e89026631c8609007f128c2508030800b00140e3803d809a07dc2a78366806716f41aa4005838e085401f801d07d20f741d881c7009a019c89a8047032e0dec2b1837f11220ddc0f8809904b6094c05a810f0066001422c85d8800b043c0b680ef009a011c152856f007a063c91c85db088e001407086b70d8203647bf80b91fea40042eb8fc081c347448da8471073a045c7d784b11f6100160c78ff901b21b0435e91b5022e3e847c88f79000a175a06cc0e1036a14bc15f907e8067071c033801d032e22441bf8099016a043c1f4803f006600f68b7813a8067071c033801d032e224489a804d06f60dfc04c80b5021e00fc080803d02da44b41ee804703e2094c077856306ee0a942b783b1031e045c35486b123261c7c06c8471200a00cc7b640d99fd242a42eb90628133026402681c700ce44b41f4801d007e44d431183dd008e065c1bd889103e2158c1bf857b038203642c880e90b66112c0aa916f09ea09b2074d0e1109903662ea84b902d102e62e881168133065c0e3912d07d201340f8837f0c8e0bfc2a3884c80cb13042658a02807b00fc896803d1e99011e0e3817d03ed00fe00e81c7009a019c10981f7023e224201ec03d225a3e5201ec01d07ba44b41d881c7009a019c0748745226a0a1412e92770ade07dc0be823f06f60dfc4488377023e3eb47d48f1508a2083c38b91ef07363e12019c067009a071c1ee8101046601fc2b783e9225a0ec40c7803d01321d7c03280330172011c0d9803f20d502e607883b1038e44d4142825d054a07dc11f837b02fa19941bb8f3f03323d02032d12d02021d7c1f483dd009a019c7ca8f7b1a9e3ea478a8fa3226a092c079806501b20c1c7c983c308a23eb204cc04d0202071c1198791016a098c0c24033831e1b0401991b50b9a20ea023c0b920e212d41138696807f03c489683e9020201fc01e818f0ade0f741d881051faa41c40ce839f115e0c0c01f9078806703c436086bf236a464c0198697054a3f940e785d720bd00f60c790ad1f663fac01e8f4324ee41ea01ec16f01b200f40238099047e0a1483d4105896a41c2080d12d02021d14696804d0382071c033913503ee15842ea4101838e019c00e804d03ee224408281070ac2080408083e9225a070415c45cd9f4612d485142b9838e362c09d86090572084a100c201020200741f4804d00ce44d42e683010bb307040e381f7027615842b1837f09b6224415c81070c1218e464d80028b9b))))) (q (q (q (ReplayFast.packedGroup 6 0x5961ca89f70a02279a02bc05300ae062a0a7c54f151a0d5c4bd414186aa24442818abc827b1984867411f807e0b0a07fc39d187e141463340018b4e0002037c37f090a10f487f83ec800303fc03780650002098c2698141027a17dc2a88561023e13c40028165029d04f6037826302d616e409e416b80de0194131827706fe04f20a0c06f00ca098c11c813d8b2627ec09bc50513dd047e2c989fb0982281a07fc06f00ca0004131801d0c0a0a5414b8203020a16ec11783672262134c278406f862e098c07f85bb00de153c08f831704c603fc2dd9131000201bc33a863f03b618b4269856302fa015c09b82cb02d6050438a84a50c5200641fb87890c9a19142a786230a86062c13984e70b0232dc217840f0b8204f431789bc82d70c5c13180ff0ac601bc0be800109a616ec32282630a9e188c000854304e6142c52f858082830ac409c4137862e015c13180ff0ac601bc0be800109a6050207fc01d00de098c4d1837b062e016c088854f000204dc4f1820709a6188c162805b0e0603fc31e83a521c104de18b806f026e098a09ec4c10a0e23e209bc9a300b6153c08fc21103e103f631c895480df098c153831704c6153c311860d003a09dc02d806f01fa1b0c882838706ae2a3415982af000607fa07ec263062e03f44f1806f0a9e09dc02d801d06fa044401882b904c6278c08f86eb0b4a0e7a08fc0ff025e04cc0b5406f862e098c2a7827701fa278c134805b04c600741be8111006201bc25d813c80df007402d826306fa04443118031023e0cfc002854f000218341d8813706fa016c31180ff0c7a090403784810a890c5e131862300020c5c26983ba87c3130428289e887870f0c4f3850911ed0f0e283850511e90eee66286451852151c1d2c54307b20e2215cc5a506ed084610882b8862f098c66282a78b7209a62d2823b93b614144ec422d8b4a08b2000c001027d05961808164838b164c4fd41658d6617142c98a22827f169c2c98a1909fe27ea032c5a502c9009603282688003098c00080250c462a342a7813e804b00741318001004a0e0c1bd81110c5a153c311860d0422026456540258002098c012817d8a9e08bc3118005151a04fe1538580804b098c2a780250002188c1f883a5038a0004131854f045e09dc2dd864d0c5a08440f8925700a60fa2000c62709b208ec0be82630a9e20740f785bb04ee278c311860d003a0c5c1be8357151a00140b5860100020abc09f43178c4e136411d82630a9e05f42dd8277103a07bc4f186230c1a00744bd8031070e04440028099076205ac16581b30cc6434c2934241862e0e22116c5a7139105f60be82630b7216943b3406fa1ee01ba0bec263198a03f62a7827700b6188c0f8913107750096131854f0c4e0f8412085bb04ee44b407e862d004a124c389817c81fb153c40e81ef0b7609dc4f183e10c1a00742e1848d0aee125421c837d0062188c1168663084a0c943fd80fd09b21c0a116c11f0e220b2c11680fd026d090613183e10a9e090431683c30c9a124c38980e7057205f41ec822f24ae0fa60c5884c84e7495c139813887c3117c231817c878709042a78623198a09dc0128383040a2a32120c48d0b7233142a7893500b607c4120871307f90eee077897a80fb007413b83f700fa0672162c3dd000a2a3209ec11f0c460b14002813d001e03fa1d8c11f058a00140b580fd02790ea63ba895e873f23cc28389da873b13fc2808c2e82771414632404b827604fc02586e4872b13fc28289ea858332f4005414f829e0b02134c9f3098a27da0c8c269032209b21bbc9dd0982276a1bac4f909fe2e4a1aac50709c9098e2ce8262869f03342a3426f8a8e150c28c80cc84c709bc131433f852e28ca15dc3e1249909be15d826f0c4e011c181c2cb09a6080215dc5a7140a27442d389f90b4e130418182bb13860c0402784f9141d0c0e18482ba84df0c0c13743078602013a181c5a705ef13fc4fc42bf8a0213fc61642bb8cf61a7a15cc6230b022824153c3a50bb50a8618e80ce84c7098c135427f9296141c4bb426f8b4e285a135c5a713f1098e2d382558a0e23fa011c0230b5e2faa126c2ff049702b40c342378cc2026a119c4f9180502e628380b88147028c5ff42278a0e247a100c8470402122a05cc0b9128d085637784b6841f0424375406385fe018a106c6030c0e159a05cc94f09822522000c001017102660008098807f000401f42078002147a101c00109b5080600084528113000404441b5800209320d9c0010d550676000869a8333000460d4197800209fa0c1c001110d045e00085d2808b0004022411180021b6a045c0010115043e0008d0a820f0004350410580022242081c001069d034e00085ce8087000402140cf8002034a066c001219900c600080308187109402e40c189f214145f740a38a0e2532011c507004501b61d4854480d7141c4a740698e822dc2033c5bd0e4d018e2de80ad04dd00d627c8c10804714144a2402185f205840fd401f8b721112000c00100460b4401a80630003008400f80010f5e14143d580670b3a1ef2033c62d00d9008600087c6803f000436340138cc20bf41a6400180261c9400f8013021e008c000843110d60eec3ad912300422e9429d810908b60d4c92e882906320a7c146880680430eec3ad91230002008c33085870596) (ReplayFast.packedGroup 6 0x18e403340e181c2300a256c50718e10df62dc88ac82230df41c28110894b1684481449f98ea042c4c1449b98ee13fc65743ab943a13fc4ff42c794c2042c485426d858e13dc2ab40a5814a033a0f1c3ab14b2141c48440e98ab603a427f849b03c609b224dc39d03ce0dda136c1e9132d036637486e300e247fc12480d9033d08561368271039208521a3c6450c9a0d3218ec2fd063a0d1a227cad909fe2b12221c1b7095e110a1ffcad907fe2b121d5c4ff075510265e584ff17b90f962e2842287170e2c1f284088703448c37b844e815302a41c0446ba1ee16ac235896e892f48a40da88af01a912560178514889f4974227819e80db069c036448381d6124222ec63d0c72146c2a3848508ba000c241921e892704dc130813c84070bf415f8203145d123e017821286331a043cb425186320944378448190161482239c47312dd03f617f80fc88fb1714624411f8306047a1d9c3b30a8d11c617e82cb0699114e30683690bfa193a1a1c3430005085618c823c826f04dc10a4395872a114a231c4970dd10f3e33083ce88b7327427d8c46833b067404c425184a208da22cc5a114f5114e52c8501149d11462d089f088971684513444793fe168463842c580a60b1221ec9c70b422e8a1d4c3a909fa141c4fa4025804a287450584bd13fd04860908138886f25f44b384bd12d910c64c28503195d10be0228440882b31dc2838984881f2984619809712cd102e27f8b9a88032d6427f8b5487fb14145c041df83be069487d43f7986e141462c43e1897e259a07cc72b01f10f5e2e2858e867f0f8463184fd12cd06ce19f81b287a316dc184830d15d10f3e31c864e879722fc17943138c7218fc001878706250f1e2a3854301da118424843b5878e0f5c1e583d11de109663b8825907690f1e1fb83c7079e3c121fbd0b907aa3bca189c44506250fa675f8ef50b5a3bba1d9c4610a8505360b38149076605321f0c5070ad10f0e1e1891309f224421e1c50709fa2aea1d4c8fb09f223da0d9c93b09fa2f0a044c719011206ca0eac1d500c509ae135850507510eee20a885287630d8c13843a989fe310219fc507067d00ce1b58032874b0e945dc850117890e9627f8505177907160e28c5d08010e764c38988872b13fc2828a5086ef28a427f8a2a86cf14045b9435ba1920d6a157c2af1572131455e4355952213fc549433f89f224f219dc9af09fe26aa191cafd09fe2be218bc9cf09fe273217bcc9503060352135cc310a0231a20cdc2fb0935041e0b58106805700b4015416b8aa205aa042c65d0109001e0cd80068333343c0cc420d8752132c3cc40ab8bf2083202cc01b01560164394426984d2141c27c892484d32c8c27e892284ab2c9c27f8b42827f05f409f8b3704520dd209fc13f0452081e5bf84f71701071662e8c64827f31846344137945e03ec25b40b98a821b4200fc0010b26169c00f89b30002007c01185a7017218b420540b9803e169c2ce80011361007e00f859d04d602e4260801f0b4e218205cc01f0b4e167403e8255003e169c2ce802309a60004313826b0dc213e4282847d141e27b40848b4b05720b4c103407d85ee285a00fc5a70046007c03e862d02c901f609f801f8046007c31682550b4e134c03e842f01721b8c86483e113fa171468286870a16122c20740b9851a153c14f892b0212076c6148cc5103a02e203ec00104aa008c269801f0c5a153c2d3807d03b630a4662881d0172042423e842e80fb1cfc4ca8268803f09542d385930046071409b84d3090a0dfc11c85b9003e02b433a807c858b096c37f42a789a60afa12ac2550b4e07142d3859309c5095601182550c5a0a9a15fc6610a8d09562d3859d04aa27e215cc66106750ace15984ff0a0e25e2159cc670a06258a158c2b11222141448742b18a0e142455942af89961e0a153c5a70785074630385fb03a215c214ac15d00610a46186898e84ff2f6c27f8bc684e7231c4f0413b857e04ec61e426399d22ad2120c2910a0213fc58b422d8fd2141c28289388183090459285031245020e0418b170a12248a041c5070a0a2482034c94b04fe3192032c263010627da011c0650422153c01189930b4a20740ed80010b4e269c1bb873e8047008c2d285a713b5008e2d2802309822a9c01184c100d2169400084a916160a3414f91230e12027411640b98c9a15d41ae818a8047264c10880690b4a008c28282950c2a1cfc64f862b03b604243b08cc5082a19342dc818501822eac0b0885316c5008e31380010172008c283890c8047141c011891f0b72148c39f4227826628ba06cc143012a12da034c227099a08442a78273052a01a44c9877901b101a626684c109761b8c8ff850500d219842a38bed0c1a16e449a8439097204f2034c627099e1cd400882bd00d10a56000895a81b313042668cc50b720362139c227099a189c05c422784e608442a7860d0b4a089c15382950ac613e45548639027a13fc5554295926a0a52153c1db00021cfc4ad42278002076c4c9873f044d09ce1088cc50b72169413982958a0a2a92139c211198a16e42d28023000214140608bf5160e1714308828d0d66255c187810916962d8a134c9970e7e26aa131c50709fe23f2120c507124d08463138046840f0c8c0ee9086840704cc1a341ff85fe25520bec74b0a9230720b5c37d1269)) (q (ReplayFast.packedGroup 6 0x2665c484ff174101a600f8a6109fe29e2033c3810ed9006600c802b91ba0ddc03283950022019c01581db01d2444c2dc8cc5099201a2015c06500220aec03340198282019400c809900ca050400c89170152023c13d8495005600c417f80568057019400c808f122e02a401581c9038e072c4978a35064a03b412a85a1067503b631084de815318e430580ad0b7a023c17f80a88057019400c89170c72182c05685bd011e0bfc04c802b0153018c0c78a470496373451a8103005e17b4105912701da0e2c27584d703aa187c22b402b80ca026401581db01fe023c08f80a904fd047e21f81059332168456a40ff86aa2e44200409985fe0584125402b89fe00ac04c8355080226f40f38b90813313fc01580990153168418b409989fe00ac15283d100ca05cc01fc5a1132d00ae032808f05fe09fc5c180a9157d00660b28167027616ec00c89a30b2e03fa00cc0190482059c09d89e3122e059401581050b521d9a015c06508fe142c0a9401982ce04ec4f18065122e182c310802b02d600643028297007e0b74131891713c600c408f83570a1620740ed924d0dc643242f4838901fd00fe17f80a703de058a00cc60b0c4200ac4f182ff0032057c01f817b033900fe0f681ef0339006631082ff0c1600640f683990386026200cc60b0c4200ac00c89e3007e09e200cc2ff003205ee053816280570bfc0b0829321f600ac0e18235033a07bc08082d882d705ac1fe8b7682d713fc1b341678b4205920a9cb57074905060be80651596023c088c1c50b4209b2083c497031e462449740c186ea081a034ca7509fe2972033ca3909fe28f2032c069028221342dc860d02ce054c32f89c51262149c31c850d020e019c0f181110182259415e86f9221e337c03241678b4e01920a0c4e1022203040a0830d109a16e45c882ad03b63314159411182ce0444034c0690b420192088c0650a4e21340bd80ef0b2e0aca077c5b90c42182c31c89a30c5a153c1c281110c12026407784c282cf00040a9410785fa050207dca9909fe2a6a06ac61f061501062838c0280170f4c1f140038bfa023c2dd816b103a09dc1bf80030cf20d8c00540038c82000c020918c800718e42fe85f500060fe487f842b046206ec0b38469077a15fc0bf818c8007000c160916f001d023e37582ff049603ec047819f020d010e06a80430585067e37582ff049603ec047816b086d029642380a480bf096c0cf805f049d04ae11a805c80bf0c0402f8ba702562f9c027830d16a1067e0958be7065a1c1c8648cb506e61b420b9c6eb021215ac92e405f95c204ac5f38309065a0aec38486f70b8e08940ed805f05b6018c53e82291969017e0958be706122b844c1849f24ba017c37191ff02e6067a054c309015a488438491230dee4974338819e811716f404580a905ed074604580d4825731d409581d10b76183417d84f919420f3c166424f858e3282102ccdf03c2118a095c25b15c20aac53e82db049e1b8c8ff82ab0cc229f465a820502562e9a127c24f19620b5c4a88b5085b731d42828c4a81b3078406c8cf485af0b5c155c2ab19590b5e12d8303184a16a451242cd89fe32b2163c4f918e90aae27f8c7484b7260c2838c74849f2b843308cb50daa2e9c147812b0df2443c67a8a2482570a3c114885705b6050c180812a840b1b5402e8cb0825708dc1a982fd030a04bc084818701ca02540288661040a29f4059812b196207a423182a282571b5434e8ba702564a2416b8146840b08dc17e81870cc2096c130845309e5074665885a1144906d64f88ab703c2294a0d0c1b508de15120cac2c7145900b6016867e81db093c0768440805b00b42bc8cb91459053e904834882930b6c209877319d60652016ca210af229ea004c48f029e006c075802d005e068465e8009030606ec1db81488343006c075800a829f006c075802f042618e431d814f246a48a4389831f0005053e2fe85f5031a05fc2c4835f058103ae31d83630102031c07591370625036e288803d807a302c2cb89dc807b277401e85a1181100f655380db0c46153c306886f007a29242dd881d13c609dc0ed81ef029e2fb40888bf901320b320a7c0db083a06846078b5f175a053c15d8b66829f188c306863b029d068600080da829f0a4c300403d81b608fc15586230a9e05ac49a838512f6081401e40db83a2170443688691616053c52489dd154e078466f86e90dc601c433e90c90492186c32a86530bc60c540d0844d085214a406d90e2865f178c21085b0829f27742dd854f04ee278c2d38c0f0c3e084c0a742cd89f23012155cbed0a0a2fe20e8c9dd065e2eb46068aa7003e16846078c090c1625cc166861f0a9e17245858581071e0a340fe81cf0b8a292c05c8301061e2d9c0e885b48173186c05c82aa865f3034553801f181e187c2d08c090a9e16040fe832f06c22d9c15d807303b62074524432f954e2c2c042828d0c360c345ab8c070a560cba1b0cc0d0b8a007c60785a1181217241c78a4b0c3e182c195829306c23734167906880e707844dc80730e7110de0f781ed006108361068436876b2a2427f8a8484fb296c51d8abe84b30ed413e82588977004439844b9968e13fc59644b18cc21a72154c9df09fe276a052c16b055202920b1c5bb148d02964f1803103de041a006c2fb02c600340528214895f) (q (ReplayFast.packedGroup 6 0x299c010815f0efa2cd45038ac903c22e42010c15f1906299c0a9896b02ce2cd40b18bd1140e2b240f0828d0ada10fc08f84f706022e3c112802118f5059e0b38a0682a7281c0a98b3502cf086c2d4803c82a7058c5e88c830362054c56441658b42281a0b1c0f902bf007c02f415b8a0e31520a9c33319bd05060a08bc90b2e27320a0c141000e052630f80848283007c5e640038006046209fc46f050d04ee2e28a7e826f07840e941318b76000c1a140e981d225d2093c2b90911047e182824281d3141c63140b185fa0c6c0ac80e9030a061c058873b08e901b633084b700da04da08ac0ad145d030608480c082230c1c67e406780ce1b4204bcab71232025c5164081a51e09c2018c031021e20b2007c00f22660202086c11705d903e616880f8820f30d42828c54820b09c418c826681f31b7c00340db861e19ca055c5f1015500ae1e6802a815717fc05540c38cc2080a025c2d109aa0802021c007018626ec1cf80a30efa06e436e84d5134e142c187804b00860bf45ab89c8808706e436e846109aa1df40c3804306c61abc07c922b0229012e4d380c31376028c0a181a32482012c20982d10ee60db44e440c38146182c1cf82a90cba08ec17c863b01861a7401a40a3803e279204ec2f912d20a5465b4035806a2c3c0988c21009f1df40034035806a142c1088c2101b61b7460b40358146027460b80350602013a07fc161096d013e0278bb1042230841688352806b2ffc0278bb105fa2ab488d876d22460e045b68c7d169600d2027c04f161e091c60f404f820a028c07f80070cba182c5ff82930c7613e42828c1117e6013c04386c8820b000461040ff96da307c05f803c81ef0c3c01f406b80d6300a077c6d7000d03ae28782a281d30c6c58f4043830e0144073804281a306b419440cb85261b2402740c185fe02b407f8062817f0c242e2861919f902de1868cfc813b1494003407d813a011c00082d3050616742d3807d03e6405c2699065019609f204ec09d08b2263204ec28303e600b480b82d3013a1b82052c4a512fd02760528be3095a25fc15d8ba3013a111a052c5a113ae0aec4e380a500ba240a052c50713fd027627c80b719390226142834680ef172c2e28a2280cb165c4ff404388760c84362403b89d2226a015c03b00ed00662698006801b0abc1ff400780ca003411f8011000e0d540068065047e0044003802b051a006467a8088803300ac006801900ca08fc00880070802010c1ad86e281331c2404e40698a162d5a015c069076a01a4032800d047e0044015809906760c243c2409980d20064191406980d209b4006823f00ca004466880c101d614c2034c065001a08fc0088007011200340328069047e004448b801f0132168408880ef0b2e0292003c065001a00640b680bf062e0c2419687090e1a1c1c20c86f70e7a19f486480d10452171416f8ced01d2091419885e301ee001a05fc0bf020a003418487850845041600680fb8452171418480e90bce33f205fc00d01f601cc05f40fb80321022075c07300190296032800d047e004405240bf803203ea034c00d02ca01a40f0826280d3098c0068019074a2b2c0328069048202dc15d816a816f0be41498161009e43ec180822519c901a60068019074a0594565806519be10fc2b686e902d60c0403882f902c2049c0fd4019803e006201fc22901d10066034844f00d2098c03282fd003218e428685b900d200fc27f8104807f00fc55f4069803218e403282fd001a08fc034860d016e03ac32f80bf002205aa075c00d047e01940088098816f01a405b849b001a01a405b8073075502de03280190c72183417e800d0cbe02fc135807302c901a603480b681d317140a440b780ca02dc006823f00220444039807c816f075c6534069801a08fc0328011016e01a42d080d1943613fc4fe40b78b420222052cb8509fe2e72044c9c109fe26f2034c28f001a07a418289b880870194006823f00222e1c27f8b9e80572ba427f8aec80330064015826c803309b400c85a702190066006823f008607cc565806505fa197c2868019002212ec09f8637028e06bc23880ea808714c400681e100ca0bf411f801f021a1434008813f22b23652015cacb0b7216840e240198cbe13ba006c0e9001a043400c8065005601a4052813a801b019408f8019005601a448b800d0be2190c16580ad0b7a0bf418e8089032e103402183ca811308541a2400d922e019408f8019112e18e40158069015a029417e800d0c0618142fb81d5039a08f449784b70086057c02b80890ab10036032801900d200ac2de80ad023e245c44b8107014a03a400680d1081a074405b84430c4615fa006c065003201a4015811f0596245c2de82fd049600340ad8196823f047c0a0413b8b3a071208fc0e9023e167425c861b0936054c04c830f0276050c92084130ee61b420a9c06502c204ee032802b00d2006417e824a823f0064032802b00d20294074801f05c904462058b8280d301a4074c0e90056006432f860b00ca0bf40be8639017e444c2d0839c81d301940158019095e0294088402b80320e54565863900ca0bf4015865f12aa059c09d402b803e32ea00cc01901d200aa07fc189044a1a3a076c27305c903a6032801f1976023c172801f0b420eaa054d25d0dc647fc14782ff00c6089417081430495) (ReplayFast.packedGroup 6 0x1e600083ce80eb000409e406f800209d2034c001010d017e000812280b3000434c405580020992020c0010c9d00e692e86e900e207a44dc40278002198417d85bd0016045404380ad049a0f3c02c87fd03ee291a002c055004e001401c800300822f4c32e84d501aa16545eb404180aa010202bc59f0005015607c80048083009c0204039800a03e40038027000a00e4268806f134900e601380050072001c36b80f90b162f5a020c4ff028100e6013800501f22f52013c027000e00f40024027804e0014003865d09aa03544d68597167900d62ca8002805b0a3418686e6804f001c3be8005803e12242998c9d000a0dfc0138002800b328c0028533193a18dc0478a710b7200b430285510aa6153c394809d00be02545cc839304521b3a016c533126a3272013c5a91429009617c86668047083c054401588ee000a002c01f067e001c3be800504d1003637190c9023d0016002830d07860a342b6832d0e16106c883821f0751001600281b280170004212400581f2007c074400180020094005860d0bde17ac305800709e646ac01340018016000430680050bde17ac30584f30b0a11b4000800b009a18d4324864b0c1a07cc00a808101c61d4c91480ce800301a40058135002a37c401c802d00460004034800b001a0f9c094885b02ee00d470c84b51a8d003601c802300d20fb40058643072e00340948176807300b4011800100160f7402b8039002a00d46cb4039802a378a01ac60d0c1612ac2ae8c70805b01a40058015025e3482011c00b002a192c324802d0762008a016c8a90015008e0058363001601a4097813500060004325860b031603240118d7319ee369c0bc83e110b5008e000860d0c1600b2000c02300d200e402080350016005432586430c1604a403f801d0002034c1a4853c808301a409a800a807304bc0054035800e01a40058643026a150a013c6430621002e0208027002a183430580350ade002c01c8ccd1b8a36bc4998449229a1a0c08d807a8073005402080af1b5d002e01380150c1a002c0f981c9250208fc31a805b1bda333467f8de3084e0f2406b400b806a15bc0208027002a18342f785eb0c96182c324808d1bda33346cb8daf007206f42c28075047e09c4023811b00f207ac1d186830b3a15748a684471416378c104805507b602f41c68df1083a12f4005408d802a33346cb821d1b5d01d6305860d002a365c00f802c8083183430584f3002a33340138ded07aa000c2b785e11bf215f46f283f107ea01a406f80150082365c11180790d0a47bc03a8cff007219a404b40758d120fac00a8133025a34846bd8d3f06e205e423c83a08083016c0e04027802a333403a8041004e00546f88d971bc6088c2ae860d0c1603d2020c02507b200540468041012203746bd4091804e0054306860b1bca365c1118039012219a2020c015008210ac6f44041802a010404bc14b1bd1010630680bb004e0054325860b0c9209c404c8151003e365c67f8d21081e025c0208194813300546f4860d0c960d64508818a80eb1834305804707be18342f785eb0c1648f42bf84f280af00546f8402b8b8a31da013c07500ae029418080a3004e01a400a860d0bde17ac321860b09e616141ef802b05a6026c00f84470a0e0262015c60b0c1a13cc2b785eb0be600041648447005633642558ce680af028c00a860d0c96182c32481c7038207cc3708191039e0004223810b00ae0262052c069002a02948b78dde814b028c01380690c1a182c05280e109e604b42b7802a81c304b400e864b0c86182c6618cd519ce0ad40d481a3090e32fc1a7816f041902be00a8221199902960518109004e17bc2f580350b0a0f7c09c40a38c1a182c279801d004e01a400a860d0bde17ac321860b01460f7c0528581019204946668df11a7e35ec6d780dd044202bc6ef80e10a8637d4076852d0966167464340e18c8606b41a7813e8193005469040a5802a18343378d20814700641f940358c1a00d2048c56f09e500ae306827b002a02446f180151be20adc152860d03e608fc00a8d7b1b5e00ac3418685229a47bc0df839b1b8a4a0467f4091802a192c321860b05a6085c1a4408d802a3332013c003004e183422f849521ed01d602d80150c1a192c32481f3092a18d41c68439010101a600a8dda804f009c03a8cdc804f0edc1e28cd8802b0054012c60d0c16011a00ac025002a0244013808d07821d52012c007003e0094321860b09a609bc093402580d20a22006c60d0c16003401280c903ce09cc64640998c1a182c052406b8b8a2ea2034c42d000d01060f48878806b182c2794003800603e401a80070292000a01ac035000e000c020877d1621010601a80411765010e146829f22460262020c003000e00f603486dc806b165c0214003803e2ac40708041129e01ac5b88003176e00d401e8c270c32091c2e28111162901ae020894f00062edc184817302b6293201ac2331829000e0358007156200d45b88661184e028c526804701fa000c60a84fb17ed04c6001866101fa07fc11b82c50261028e03980a282c7186c1878066806b010c6018219162a198431d82fd1562058c52681ff0b4200d20b1c205012a13e40c381611829056e3c280a282a724740858a82820f06dc4204021820e05946448021011e056c4b5411f93520db2010c16317a2)))) (q (q (ReplayFast.packedGroup 6 0x25543318119024e061c05080ce804b0be431d800900560454013887f12aa0e44012846702a2181c088810d05da10dc018833d014e0412012c027001204540cd839105f2033c0838117004a181c302829b053207ec028825302a2060c16c402b8012023c0944027822a0be40028091012e024c30183650b7600c421b81010455001608a8004803713ec00bc4f9027d000e00180f900c9000e0848661145e0bf44238009030a000c2a280e701d6006c3798017008a02ca00dc04b00060424517848b09a619842a2800900ea10ec3c4835d0b7e05b41174003821228bc001866101ca026c06382fd030a11c4068400382120bf40c28049145e022409084d30a6e050c00482fd0cc20d8c09c807500820ce42388681000610d401d40038012014c1b1884701a6000401580470b7202cc3a6801b08d640840308167004e000c1f4402b8056000408b83e5013a01ac09b80b68057049c27c802a827349242b98193028e055c2d680008243012429b81b880a707cc02985b901650226004866105fa0a141a44003a176000c85b4061823603d40f0807080930bf40c281a7145e19841d982bf01120d241d3807500c210ec02483c702720c0c0d14089945e0afc073866107660bf40c281a70012211c1508089090a1e4436280170241022651782bf01ce19841d982fd030a0d8c24881390876452403a4041869a01040728261011105b601a80470a9e057a0b5c4f30cb618840b0c161136616845a441618b2e162c4d8415b806a02e44d9412989ee13ec09440bb87ca02ea001c3bf00050016177800482a30bac002414f881a0012098c4110009049e28b800482331464002411582c20012088c4a1000904362518004820f0bd408640eb834a053a065c6e10196038e09a85050235032e047806481770004091811b0196049405d85a10a0a004c09a85b900f3019400384f905fa01e2065ca430612179c01f407980f2001205bc0bb0cc2019400080bd046e0c0405b80d701520364147803e816f14140384065816e1684009815b00ca18b405cc5a9000502de093850700e101960af80650b2e141c09340af851e0a3406f40ab89e2020203fd1230dee01fa000c0b902d6045405781110196038c00385050262186c0008119061a001419680b716ae1c2438585c10a161bdc20d924111a6050c0fe82ef05e60fbc20680ab02a1032e05781110c36000408c816d02d6001408a81610a0a04c4054805d00260eb405b8b5702be1704285862d0d460bbc19b85f9020d02be0b680eb02d6001408a80010232141409880cb01c60c24000811908461e14057416d822a05b421180010232038c18481730a0a04c20b6c16b000a058408a8505049a04c20b5c4f90229007e00f84a68057007c0154013803e004a035c01f00d5019600f806482cf007c0da4165803e10f20b1c01f07ed056e00f858282a3007c203414d803e157a0a5c01f0e6d051600f8b60827f007c619413d803e2c8209dc01f14a504d600f8ab68267007c61b4131803e3132096c01f178104a600f8c42824f007c4814125803e2a8a091c01f152d047e00f8a8e8237007c5624119803e2fa208ac01f18ed044600f8b5281ff007c58240fd803e2cb207bc01f143903d600f8a6081db007c52240eb803e29fa074c01f0fc5038e00f8ba881c3007c5be40df803e2bd206ec01f1711036e00f8a3681b3007c4e340d7803e27c2064c01f14d1030600f8a2c817b007c4c640bb803e2682052c01f13ad025600f89b680e3007c4ff4001803e1054007801f0002004c00f844a8003007c05c80a51752108c1478a7f00020c0406c8a268003007c00380b90cc20bf40528ba908460a3c53f82372412289c0f08cf50dd201c41248095000231342828c768173007c20a40a5803e029465782f50c7629fc21180af017212c46268509130a0b8c5a9820509f6025407f80048173007c20a801f014a32bc330863b00ea02a42df40af803e289a054c01f00ba1b5400940a5803e14940088430813f027c38040a3803e17145a9409d803e04ea04cc2e70eb9025e1798004812311fc002408d92564934075408184b2000a03dc2f9073214fa036c06d01b501be14986f103be0114331406d87761dca013c36f0005003e00380098012009c02580468013009c00186610b76046404780fd00de01b409880a1014e0d8c007800923f60e1c248846b0299003e165800e804f134c245802700960ae400f844700261414228402788ba0462009c027011a004c0408be280270b940098a7b065602445a68add051a32cc07b8ba302c212dc51080950409004e00982e4804f001427c8c708027009c330807b00b202c465985c511ca0cac0488097169a2b74146830101720264009809d069e051204ec1e508b5026633088e5032e0ce412e81a11442087c81140978cc208dc1a9819704c2089c1d9409197c602445f18a7b15ba32cc1718ba300e62882048c09100f701ec5d140918cc2094402c407b99660bf456e8163169a23942e282cb05aa198417e801306a60c740cb830103420e0470b874900f6178c28b8472810f17141968cfd0e121c342f2873d0cfa0cba040c081010e0236256897e810f32346598619048e17140888b4c81030cac0fa8081065607d4196408199661c1c86486d10c32323203fd24d24ba076c060400180020df203dc0010925) (q (ReplayFast.packedGroup 6 0x168402b858b005b008c013400180220c34000855b01220582000c30d003a00440008095005a0144003402d8022025c036830d06020064037838306f6043c27c8507000623ba000c30d002202e42cb8019010200040b08b29047200b204cca8b061a00ca04bc03f061a26aa04ac041061a26c2049c9b3061a009a048c04900fa001a047c50507ad00be56d82ad005d00b62828b1c801b2674013898b03d22544016872f0a56003450c4079825e01e202ec05d17220ac2045c04f0155014603c805102b6012403e400d809e0032044c5cb08f9021e545810b125101e603c800680cf06ac03340858a0e01aa040c04b000d01fe2468483009600040404005800a054a000c0d5000101f6042800080f31b7c000407581e20002039c1b9000101c60aa800080df03cc000406d800a1a9a035c00507f5019e22a800080cb00140ee4063800a0762030c00507a1017e36b800080bb00141164059800a166a029c6dd000101461678000809f1354000404b8cba0002024c61f0001011e0028940808300144e8403f800a050201ec005139500ee0028bbe807300144784033800a2a7a018c005132100be0028a9c805700145f04029800a0a0a013c00513a5008e0778000804327bc37584e2803f05d427c81148037001429c8140802b001414889908027001c0098005000200f40a04013800200444d581490b2e2ca2008c04f0001003e30b86190041002601a80b91339001607c8000800704540ba40018002000c06080bb0002046c011800500c9000e065800180ca00040078014800300040048005017200aa000c0030002004400a8071017a03640158079007216e40094011802a006c03985a101ea004c28280790b72004200dc01501ba00bc03c85b902c9000e00a8003000d005e4398024802b01940008027003e005400d8029026a038409d82ff06120e043b680170da100a6282801f002a006c08d80dd01ea052c17f81630c32019a00fc01f004f050400d8046803f006c0148027003e00bc18487850055007e17c82930002007c0b185c5027e186427c8cfd022a1a92017c0dd0a0a0382013c01b01c5008e28281348037006c00080270196023c056828f0026001c01781db004500be2a6803300ad009e000801b000a009c01780ed017e0322017c00100e602ea013c0a501f602f200dc0050036009c03e862d01720362013c15f000a009a00dc08f002600142d080d8800b006c00240298052000401780050036000401882470a0a04f2018c0050036011a017c141048e03f2014c029028200bc07e4029805202bc018814d007600fc02080db03f20252020c0af029a00bc01fc0ed007e000201dc14d006200a401d80ff0082011e282812c8083186c03f876d0da2000201dc14d006200a401d850502e604f201dc03b02120de40a186d880774974891870910a500c60a280df005f091c00040298052048c002801b01c500ae038850501ad00a6092811f07ca01b2013c59701b1005e30c8132802304ec06b813500e60382004c2f90012001400887630036009c32280cd0621001600284f9002d009e0628159136900962a183b30239006e32280090151005600480150276006c00286450151006e00484f901e9005600480bd002a0a0c01282d300360be403d80270532084c34a4027a1f6073c34a40258526002400a80ed0002007e17c8087060213ec08a82ec802b002400386610c7601d417c80a9003e005433083490186027c0444015800e002433080a902760b8c06d8301013a186c21982a70029007e00480e9000e198405880cd017202f200dc4fb0229005e03880170b2e057a00bc0710172001400f80090c5a01740094005822a002417c80050c0618142fb805e800b005c17c8009000a05443039101001218ec03a836900f9001600b80050c7601d417c80090036025c1a88187004e0be419a910b0205006e00b800500120be4303811121f6440465b834b0256442c0098187050208aa002c2f90012049c04b80050c0e053c87d8335030d005e00880098002006c0158009005e0564193801b022a13ec00b802f004a004c00d802b001202640ac802905f216f4056800b00c601bc21781db088a0fe41b5899a805f00bc05a82350036045427d84f9003605740ac802b001200a40128013027e022c02b402f803604540158009052600bc24e814101fa13745ab402f80560094065801b05d20a4c1458115002600bc000876f0012152c27d803100c6076c14e86e309f20ebc30d80fc806317140968687027900be01280cb00360ba4149828b022a004c88780010a960a7427d81db00c6107c09e401b849a006c17c81870056002401480a7014200bc0938119019d00be0488097022200c2015c03b0056009400980010a9600ec08a804110fe14d40238301005e00140a8850b0932181c0c082f1044a0d04065828d014500be023830100760454020819b10fe00041fc809308ca22bc399811702be04c4233802f012217e430180310e5a1622023c041000200ec08a82f905da181c0a88097005e0fe42858b7502bd010633180590076045417c804104ae061a020c11505f243ec3038027012d00ee27b80f7004a1684009402f85f221fc0a8809708ca22bc68a8467005e15545b48480805704541264025804a023c00d402785f2100a012c02500520be431d8115004e) (ReplayFast.packedGroup 4 0x105c49a4005809e012c000800f000a01ec00b8114800b000403e804900220c0400481db0026005449582a3000a0ab404340158c1e0124371912321921c2432a86d1065a0162007c00100fa0124898800d24fe07c40f985f7009e012c00481db002206643ca864d04ee0e5c009800f0a0e00e45c888ee801f004c00084ed0052004403e804904be013c0b484a916050026008800700fa012400480150b2e0262006c04d00b6022a004c011000e01f4024800908f60f9467e40098062165c019400380fa17d403840018002168402b858b0006008c4ce40038002168402b858b005a156c003804b00be05ac00689fb0086141408480208003000400180910032002405c8239001e33f404780888013000403b801f003a006c00482391329007e008815b135608e4202401d80861a1c084876f0836001c356804b009e044c20b8074803302440018001002200bc0b0861b051a15ac14e8019075a287a00cc32d043e0ee2001c091000600ac0204003807e000c05c85970472141401d4003807e009c01a82390a0a00f2000c01d00220c04000803f00a20244040800300da024c01a8507003201bc1c1837b0072043c00f4003807e0c0400e80110172165c00c806f04720e0c1bd80630076043c28384fb0006011a040c0950057165c01540518002))) (q (ReplayFast.packedGroup 2 0xc2c58064800b01f4004800103b60044002800d00260234283806b00290036000807d009244c40068845009e012c03980530766003c08c8045069e0e1c03f400f800219d402980670012001403e8049226200340f985f7009e012c0ed8011004a069c00781090546005427c8060801f01cc027804b006e) (q (ReplayFast.packedGroup 1 0x44006800e800701f42fa804b00aa0124001806905fe12540c5817100f2022a007c04b011a1b8c86489a90cad00360088061010a01f4024801100c6) (ReplayFast.packedGroup 0 0x1c002804b001200040ed801100060034005805d0105003603e860f009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36359 : (runProg 6 (evenMask 217) (s36359,get4 s36359 0) p36359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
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
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h52 h56 h63 h64 h76 h80 h84 h87 h90 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s36359 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4308 u90 90),(R Z7457 u80 80),(R u1 Z4 1)⟩,⟨Z922,(R (R Z5157 u84 84) u107 107),Z922,Z922⟩,⟨Z1879,(R (R Z5668 u106 106) u117 117),Z1879,Z1879⟩,⟨(R u121 Z2960 121),(R Z6548 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4516 u106 106),(R Z7729 u24 24),(R Z190 u84 84)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5313 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2058,(R Z5796 u107 107),Z2058,Z2058⟩,⟨Z3341,Z6767,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z424 65),(R Z4916 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,Z5438,Z1553,Z1553⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6060 u24 24),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3610,Z6869,Z3610,Z3610⟩⟩,⟨⟨Z695,(R Z5047 u117 117),Z695,Z695⟩,⟨Z1751,(R Z5544 u106 106),Z1751,Z1751⟩,⟨(R Z2661 u116 116),(R Z6316 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4068,(R Z7193 u80 80),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4356 u117 117),(R Z7521 u24 24),(R u65 Z26 65)⟩,⟨(R u52 Z980 52),(R Z5181 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u46 Z1926 46),Z5696,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z3048 121),Z6628,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z287,(R Z4570 u106 106),(R Z7767 u28 28),Z287⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5348 u90 90) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2126 121),Z5830,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3388,Z6797,Z3388,Z3388⟩⟩,⟨⟨(R Z545 u107 107),Z4955,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1600 u87 87),Z5462,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6126 u24 24),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3663,(R Z6934 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5086 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1792,Z5570,Z1792,Z1792⟩,⟨(R u56 (R u52 Z2679 52) 56),Z6374,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,⟨(R Z4132 u84 84),Z7258,(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4402,Z7599,(R u1 Z42 1)⟩,⟨Z1082,Z5239,Z1082,Z1082⟩,⟨(R Z1974 u110 110),(R Z5734 u117 117),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3199 126),Z6713,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4628,Z7824,(R u71 Z318 71)⟩,⟨Z1389,(R (R Z5377 u90 90) u106 106),Z1389,Z1389⟩,⟨Z2245,Z5968,Z2245,Z2245⟩,⟨Z3471,Z6822,Z3471,Z3471⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4986,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1650,Z5486,Z1650,Z1650⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z6192 u24 24),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3806,Z7022,Z3806,Z3806⟩⟩,⟨⟨(R u1 Z823 1),(R Z5108 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1826 52),Z5606,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2825,Z6440,Z2825,Z2825⟩,⟨(R Z4170 u84 84),(R Z7303 u80 80),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4462,Z7669,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,(R Z5275 u106 106),Z1118,Z1118⟩,⟨(R u71 Z2012 71),(R (R Z5764 u106 106) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3306 126),Z6740,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4680 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5410 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2299 46),Z6006,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3534,(R Z6845 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z635,(R Z5015 u106 106),Z635,Z635⟩,⟨(R u65 Z1700 65),Z5519,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2596,Z6260,Z2596,Z2596⟩,⟨Z3864,Z7100,Z3864,Z3864⟩⟩,⟨⟨Z875,(R Z5132 u84 84),Z875,Z875⟩,⟨Z1851,Z5638,Z1851,Z1851⟩,⟨(R u56 (R u52 Z2884 52) 56),(R Z6500 u24 24),(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩,⟨Z4246,Z7370,Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4328,(R Z7471 u80 80),(R u1 Z13 1)⟩,⟨Z940,(R (R (R Z5161 u84 84) u107 107) u117 117),Z940,Z940⟩,⟨Z1895,(R Z5674 u107 107),Z1895,Z1895⟩,⟨(R u121 Z2964 121),(R Z6568 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4530,(R Z7738 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5320 u90 90),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2071,(R Z5802 u107 107),Z2071,Z2071⟩,⟨Z3355,Z6778,Z3355,Z3355⟩⟩,⟨⟨Z440,Z4930,Z440,Z440⟩,⟨(R u63 Z1557 63),(R Z5444 u106 106),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6074,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3615,Z6878,Z3615,Z3615⟩⟩,⟨⟨(R Z703 u110 110),(R Z5066 u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1761,(R Z5549 u106 106),Z1761,Z1761⟩,⟨Z2665,(R Z6328 u80 80),Z2665,Z2665⟩,⟨(R Z4086 u107 107),(R Z7216 u24 24),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4374,Z7561,(R u65 Z30 65)⟩,⟨Z1032,(R (R Z5198 u90 90) u106 106),Z1032,Z1032⟩,⟨(R u46 Z1939 46),(R Z5709 u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u52 Z3079 52),Z6640,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨Z291,(R Z4590 u107 107),Z7782,Z291⟩,⟨Z1358,(R Z5355 u90 90),Z1358,Z1358⟩,⟨(R u46 Z2149 46),Z5841,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3424,(R Z6808 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z580 76),Z4961,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5468 u106 106),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u46 Z2456 46),Z6144,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3689,(R Z6971 u24 24),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z748 71),(R Z5091 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1814,(R Z5582 u117 117),Z1814,Z1814⟩,⟨(R u56 (R u52 Z2685 52) 56),Z6392,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩,⟨(R Z4144 u84 84),Z7273,(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4408 u117 117),Z7613,(R u65 Z62 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5249 u107 107),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R Z5743 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3204 126),Z6719,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4634 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1393,(R (R Z5385 u90 90) u107 107),Z1393,Z1393⟩,⟨Z2253,Z5980,Z2253,Z2253⟩,⟨Z3498,(R Z6830 u24 24),Z3498,Z3498⟩⟩,⟨⟨Z609,(R Z4993 u107 107),Z609,Z609⟩,⟨(R Z1656 u80 80),Z5494,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2509 57),Z6204,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3827,(R Z7042 u24 24),Z3827,Z3827⟩⟩,⟨⟨(R u65 Z843 65),(R Z5115 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,(R Z5612 u106 106),Z1831,Z1831⟩,⟨(R u56 Z2829 56),(R Z6456 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨(R Z4184 u84 84),Z7323,(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4477 u107 107),(R (R Z7696 u24 24) u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1124,(R Z5283 u107 107),Z1124,Z1124⟩,⟨(R u71 Z2019 71),(R (R Z5770 u106 106) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,Z6745,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z366 71),Z4704,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1490,(R Z5421 u106 106),Z1490,Z1490⟩,⟨Z2336,Z6016,Z2336,Z2336⟩,⟨Z3568,Z6853,Z3568,Z3568⟩⟩,⟨⟨Z650,(R Z5022 u107 107),Z650,Z650⟩,⟨Z1706,Z5524,Z1706,Z1706⟩,⟨(R Z2610 u116 116),Z6272,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3880,Z7145,Z3880,Z3880⟩⟩,⟨⟨Z882,(R (R Z5139 u84 84) u107 107),Z882,Z882⟩,⟨Z1859,(R Z5648 u117 117),Z1859,Z1859⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6510 u24 24),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4266 u90 90),Z7383,(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4340,(R Z7491 u28 28),(R u1 Z18 1)⟩,⟨Z958,(R Z5167 u84 84),Z958,Z958⟩,⟨Z1908,Z5681,Z1908,Z1908⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6584,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4548,(R Z7745 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5330 u90 90) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2079 u120 120),(R (R Z5812 u107 107) u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3375,(R Z6785 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4942 u90 90) u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u63 Z1568 63),Z5449,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u63 Z2407 63),Z6092,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3620,Z6894,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5075 u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1767,(R (R Z5555 u107 107) u117 117),Z1767,Z1767⟩,⟨(R u52 Z2670 52),(R Z6348 u80 80),(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z4102,Z7231,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4386 u107 107),Z7575,(R u65 Z34 65)⟩,⟨Z1047,Z5214,Z1047,Z1047⟩,⟨Z1956,(R (R Z5713 u106 106) u117 117),Z1956,Z1956⟩,⟨(R Z3119 u116 116),Z6660,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z295,(R Z4596 u107 107),Z7795,Z295⟩,⟨Z1370,(R Z5361 u90 90),Z1370,Z1370⟩,⟨Z2194,Z5855,Z2194,Z2194⟩,⟨Z3430,Z6812,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z587 76),(R Z4969 u106 106),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R Z5474 u107 107),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R u46 Z2465 46),Z6168,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3756,(R Z6988 u24 24),Z3756,Z3756⟩⟩,⟨⟨Z774,(R Z5096 u84 84),Z774,Z774⟩,⟨Z1818,Z5592,Z1818,Z1818⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6408 u24 24),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z4152 u84 84) u106 106),Z7280,(R (R Z4152 u84 84) u106 106),(R (R Z4152 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4430 u106 106),Z7623,(R u65 Z66 65)⟩,⟨Z1106,Z5261,Z1106,Z1106⟩,⟨(R u7 Z1990 7),(R (R Z5754 u106 106) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z3231 63),Z6724,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z331 71),Z4652,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u76 Z1439 76),(R (R Z5393 u90 90) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2285,(R Z5990 u28 28),Z2285,Z2285⟩,⟨Z3505,(R Z6834 u24 24),Z3505,Z3505⟩⟩,⟨⟨Z620,(R Z5002 u106 106),Z620,Z620⟩,⟨(R u1 Z1663 1),Z5501,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z6224,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3835,Z7055,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z851 65),(R Z5121 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u52 Z1835 52),(R Z5620 u107 107),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u63 Z2839 63),Z6472,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4206,Z7336,Z4206,Z4206⟩⟩⟩,⟨⟨⟨Z157,Z4482,(R Z7713 u24 24),Z157⟩,⟨Z1128,Z5290,Z1128,Z1128⟩,⟨Z2024,(R Z5777 u106 106),Z2024,Z2024⟩,⟨Z3324,Z6756,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z389 1),(R Z4908 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1498,Z5426,Z1498,Z1498⟩,⟨(R Z2345 u110 110),Z6036,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3575,Z6858,Z3575,Z3575⟩⟩,⟨⟨Z654,Z5031,Z654,Z654⟩,⟨Z1724,Z5530,Z1724,Z1724⟩,⟨(R u52 Z2619 52),Z6292,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3884,Z7167,Z3884,Z3884⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5146 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1867 u116 116),Z5656,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2952 121),(R Z6518 u24 24),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4278 u90 90) u107 107),(R Z7420 u80 80),(R (R Z4278 u90 90) u107 107),(R (R Z4278 u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4352,(R Z7513 u24 24),(R u65 Z22 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5173 u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z1922 u117 117),(R Z5689 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6602,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z268,(R Z4560 u106 106),(R Z7751 u28 28),Z268⟩,⟨(R u121 Z1279 121),(R (R Z5342 u90 90) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z5821,Z2083,Z2083⟩,⟨Z3382,Z6793,Z3382,Z3382⟩⟩,⟨⟨(R Z515 u12 12),(R Z4950 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1580,Z5456,Z1580,Z1580⟩,⟨Z2431,(R Z6112 u80 80),Z2431,Z2431⟩,⟨Z3645,Z6920,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5081 u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1788,Z5564,Z1788,Z1788⟩,⟨(R u52 Z2675 52),(R Z6360 u24 24),(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z4114,(R Z7245 u24 24),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4393,(R Z7588 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5225 u106 106),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z1963,Z5725,Z1963,Z1963⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6680,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4614 u107 107),Z7808,(R u7 Z306 7)⟩,⟨Z1376,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1376,Z1376⟩,⟨Z2207,Z5956,Z2207,Z2207⟩,⟨Z3446,(R Z6818 u24 24),Z3446,Z3446⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4980,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1637,(R Z5479 u107 107),Z1637,Z1637⟩,⟨Z2486,Z6180,Z2486,Z2486⟩,⟨Z3780,Z7004,Z3780,Z3780⟩⟩,⟨⟨(R Z783 u12 12),(R Z5102 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1822,(R Z5598 u106 106),Z1822,Z1822⟩,⟨(R u126 Z2815 126),Z6424,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4162 u84 84),(R Z7294 u80 80),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4448,(R Z7637 u24 24),(R u65 Z70 65)⟩,⟨Z1113,(R Z5270 u106 106),Z1113,Z1113⟩,⟨(R u7 Z1996 7),(R (R Z5759 u106 106) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6733 u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4660 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1464,(R Z5401 u90 90),Z1464,Z1464⟩,⟨(R (R Z2289 u106 106) u107 107),Z5998,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3524,(R Z6840 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z628,Z5010,Z628,Z628⟩,⟨(R u65 Z1692 65),Z5514,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2556 u117 117),Z6244,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3858,(R Z7070 u80 80),Z3858,Z3858⟩⟩,⟨⟨Z859,(R Z5127 u84 84),Z859,Z859⟩,⟨Z1845,(R Z5628 u117 117),Z1845,Z1845⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6492,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z4224,(R Z7355 u28 28),Z4224,Z4224⟩⟩⟩,⟨⟨⟨Z164,Z4496,(R Z7718 u24 24),Z164⟩,⟨(R u7 Z1146 7),Z5296,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2044 56),(R Z5789 u107 107),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3331,Z6760,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4912 u84 84) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1536 126),(R Z5433 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6048,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3593,Z6864,Z3593,Z3593⟩⟩,⟨⟨Z663,Z5037,Z663,Z663⟩,⟨Z1739,Z5537,Z1739,Z1739⟩,⟨Z2632,(R Z6304 u80 80),Z2632,Z2632⟩,⟨(R Z3939 u107 107),Z7181,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5151 u84 84) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,(R (R Z5663 u106 106) u107 107),Z1871,Z1871⟩,⟨(R u121 Z2956 121),(R Z6530 u24 24),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4296 u90 90),(R (R Z7437 u24 24) u80 80),(R Z4296 u90 90),(R Z4296 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4316,(R Z7461 u80 80),(R u1 Z5 1)⟩,⟨Z926,(R (R Z5158 u84 84) u107 107),Z926,Z926⟩,⟨Z1885,(R Z5670 u106 106),Z1885,Z1885⟩,⟨(R u121 Z2961 121),(R Z6552 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z194,(R Z4520 u107 107),(R Z7731 u24 24),Z194⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5314 u90 90),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2061,(R Z5797 u107 107),Z2061,Z2061⟩,⟨Z3351,(R Z6769 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z428 65),(R Z4919 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1554,(R Z5439 u117 117),Z1554,Z1554⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6064 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3611,Z6871,Z3611,Z3611⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z5049,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1754,(R Z5545 u106 106),Z1754,Z1754⟩,⟨(R Z2662 u116 116),(R Z6320 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4074,(R Z7195 u80 80),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4362,(R Z7530 u28 28),(R u65 Z27 65)⟩,⟨(R u52 Z986 52),(R (R Z5183 u84 84) u117 117),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1928,(R Z5698 u117 117),Z1928,Z1928⟩,⟨(R u121 Z3059 121),Z6632,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z288,(R (R Z4576 u106 106) u117 117),Z7777,Z288⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5350 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R Z5833 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3390,Z6799,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z574 76),(R Z4956 u106 106),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5465 u106 106),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6128 u24 24),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3665,(R Z6937 u80 80),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z742 71),(R Z5088 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1794,Z5575,Z1794,Z1794⟩,⟨(R u52 Z2681 52),Z6376,(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨(R Z4136 u84 84),Z7260,(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4404,Z7601,(R u1 Z43 1)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z5240,(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R Z1975 u110 110),Z5736,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3200 126),Z6714,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4630,Z7826,(R u71 Z319 71)⟩,⟨Z1390,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1390,Z1390⟩,⟨Z2247,(R Z5970 u80 80),Z2247,Z2247⟩,⟨Z3472,Z6826,Z3472,Z3472⟩⟩,⟨⟨Z599,(R Z4987 u117 117),Z599,Z599⟩,⟨(R Z1653 u80 80),Z5488,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6196 u28 28),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3809,Z7027,Z3809,Z3809⟩⟩,⟨⟨(R u1 Z825 1),(R Z5109 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1827,(R Z5609 u106 106),Z1827,Z1827⟩,⟨(R u56 Z2826 56),Z6448,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨(R Z4172 u84 84),(R Z7309 u24 24),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4464,Z7673,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R Z5277 u107 107),Z1119,Z1119⟩,⟨(R u71 Z2013 71),(R Z5766 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6741,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4686,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1476,(R (R Z5413 u90 90) u117 117),Z1476,Z1476⟩,⟨(R u46 Z2304 46),Z6008,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3563,(R Z6847 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z646,(R Z5016 u106 106),Z646,Z646⟩,⟨(R u65 Z1701 65),Z5521,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2605,Z6264,Z2605,Z2605⟩,⟨Z3866,Z7104,Z3866,Z3866⟩⟩,⟨⟨Z877,(R Z5133 u84 84),Z877,Z877⟩,⟨Z1853,Z5641,Z1853,Z1853⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R Z6502 u24 24),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩,⟨Z4248,Z7377,Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4330 u106 106),(R Z7479 u80 80),(R u1 Z15 1)⟩,⟨Z941,(R (R Z5163 u84 84) u107 107),Z941,Z941⟩,⟨Z1897,(R Z5675 u107 107),Z1897,Z1897⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6572,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4534,(R Z7740 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,(R Z5322 u90 90),Z1235,Z1235⟩,⟨Z2074,(R (R Z5803 u107 107) u117 117),Z2074,Z2074⟩,⟨Z3357,(R Z6780 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z459,Z4935,Z459,Z459⟩,⟨Z1558,(R Z5445 u107 107),Z1558,Z1558⟩,⟨Z2401,Z6076,Z2401,Z2401⟩,⟨Z3616,Z6882,Z3616,Z3616⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5068 u84 84),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R Z1762 u106 106),(R Z5551 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u56 (R u52 Z2667 52) 56),(R Z6332 u80 80),(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,⟨(R Z4088 u107 107),(R Z7217 u28 28),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4380,(R Z7567 u24 24),(R u65 Z31 65)⟩,⟨Z1038,(R Z5201 u90 90),Z1038,Z1038⟩,⟨Z1951,(R Z5710 u106 106),Z1951,Z1951⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6644,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z292,(R Z4592 u107 107),Z7786,Z292⟩,⟨(R Z1363 u28 28),(R Z5356 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2151,(R Z5843 u117 117),Z2151,Z2151⟩,⟨Z3425,Z6809,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z581 76),(R Z4962 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1606,(R (R Z5469 u106 106) u117 117),Z1606,Z1606⟩,⟨(R u46 Z2458 46),Z6148,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3690,Z6981,Z3690,Z3690⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5092 u84 84) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1815 u107 107),Z5587,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u52 Z2686 52),Z6400,(R u52 Z2686 52),(R u52 Z2686 52)⟩,⟨(R Z4146 u84 84),Z7275,(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4416,Z7614,(R u65 Z63 65)⟩,⟨Z1103,Z5251,Z1103,Z1103⟩,⟨(R u7 Z1984 7),Z5745,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3206 126),(R Z6720 u24 24),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4636 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u76 Z1426 76),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2254,Z5984,Z2254,Z2254⟩,⟨Z3500,(R Z6831 u24 24),Z3500,Z3500⟩⟩,⟨⟨Z612,Z4994,Z612,Z612⟩,⟨(R Z1657 u80 80),(R Z5495 u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z2512 57),Z6208,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3829,Z7046,Z3829,Z3829⟩⟩,⟨⟨(R u65 Z845 65),(R Z5116 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 Z1832 52),(R (R Z5613 u106 106) u117 117),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6460,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨(R Z4192 u90 90),Z7325,(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4478 u107 107),(R Z7700 u24 24),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1125,Z5285,Z1125,Z1125⟩,⟨(R u71 Z2021 71),(R Z5772 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3320,Z6747,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z367 71),(R Z4714 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1495,Z5423,Z1495,Z1495⟩,⟨Z2339,Z6020,Z2339,Z2339⟩,⟨Z3570,Z6855,Z3570,Z3570⟩⟩,⟨⟨Z651,(R Z5024 u107 107),Z651,Z651⟩,⟨Z1712,Z5525,Z1712,Z1712⟩,⟨Z2611,Z6276,Z2611,Z2611⟩,⟨Z3881,Z7152,Z3881,Z3881⟩⟩,⟨⟨Z887,(R Z5141 u84 84),Z887,Z887⟩,⟨Z1862,(R Z5653 u106 106),Z1862,Z1862⟩,⟨(R u121 Z2949 121),(R Z6512 u24 24),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4272 u90 90),Z7388,(R Z4272 u90 90),(R Z4272 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4342,Z7500,(R u65 Z19 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5168 u84 84) u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1919,(R Z5683 u117 117),Z1919,Z1919⟩,⟨(R u57 Z3021 57),Z6588,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4554 u106 106) u107 107),(R Z7748 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1274 121),(R Z5333 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2080 u120 120),Z5817,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3376,(R Z6786 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z493,(R Z4944 u90 90),Z493,Z493⟩,⟨(R u63 Z1569 63),(R Z5450 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u63 Z2413 63),Z6100,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3632,Z6901,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5076 u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1770,Z5559,Z1770,Z1770⟩,⟨(R u56 (R u52 Z2671 52) 56),Z6352,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,⟨Z4104,Z7233,Z4104,Z4104⟩⟩⟩,⟨⟨⟨Z35,(R Z4388 u107 107),(R (R Z7578 u24 24) u28 28),Z35⟩,⟨Z1049,Z5215,Z1049,Z1049⟩,⟨Z1957,(R Z5715 u106 106),Z1957,Z1957⟩,⟨Z3120,Z6664,Z3120,Z3120⟩⟩,⟨⟨Z296,(R Z4600 u107 107),Z7798,Z296⟩,⟨Z1372,(R (R Z5363 u90 90) u106 106),Z1372,Z1372⟩,⟨Z2196,(R Z5858 u117 117),Z2196,Z2196⟩,⟨Z3441,Z6813,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z588 76),Z4971,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5475 u107 107),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2469 46),Z6172,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3757,(R Z6991 u24 24),Z3757,Z3757⟩⟩,⟨⟨(R Z779 u12 12),(R Z5097 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1819,Z5593,Z1819,Z1819⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6412 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R (R Z4154 u84 84) u107 107),Z7283,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4434 u107 107),Z7627,(R u65 Z67 65)⟩,⟨Z1108,Z5266,Z1108,Z1108⟩,⟨(R u7 Z1992 7),(R (R Z5755 u106 106) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6725,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4654,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5395 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u76 Z2286 76),(R Z5992 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3519,(R Z6835 u24 24),Z3519,Z3519⟩⟩,⟨⟨Z621,Z5005,Z621,Z621⟩,⟨(R u1 Z1666 1),(R Z5504 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z6232,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3837,Z7056,Z3837,Z3837⟩⟩,⟨⟨(R u65 Z853 65),(R Z5122 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1836,Z5625,Z1836,Z1836⟩,⟨(R u63 Z2840 63),Z6476,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨(R Z4214 u106 106),Z7342,(R Z4214 u106 106),(R Z4214 u106 106)⟩⟩⟩,⟨⟨⟨Z160,Z4486,(R Z7714 u24 24),Z160⟩,⟨(R u7 Z1141 7),Z5292,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,(R (R Z5779 u106 106) u117 117),Z2030,Z2030⟩,⟨Z3325,Z6757,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z392 1),(R Z4909 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1499,(R Z5427 u117 117),Z1499,Z1499⟩,⟨(R Z2346 u110 110),Z6040,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3579,Z6859,Z3579,Z3579⟩⟩,⟨⟨(R u46 Z656 46),(R Z5032 u117 117),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1726,(R Z5532 u106 106),Z1726,Z1726⟩,⟨(R u52 Z2620 52),(R Z6294 u80 80),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3886,(R Z7173 u80 80),Z3886,Z3886⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5148 u84 84) u106 106) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1868 u116 116),Z5657,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2953 121),(R Z6520 u24 24),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4280 u90 90) u107 107),(R Z7427 u80 80),(R (R Z4280 u90 90) u107 107),(R (R Z4280 u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4353 u117 117),(R Z7515 u24 24),(R u65 Z23 65)⟩,⟨(R Z969 u87 87),(R (R Z5174 u84 84) u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1923 u117 117),Z5691,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6604,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z269,(R Z4562 u106 106),(R Z7756 u28 28),Z269⟩,⟨(R u121 Z1280 121),(R Z5345 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),(R Z5824 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3384,Z6794,Z3384,Z3384⟩⟩,⟨⟨(R Z518 u12 12),Z4952,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1582,Z5457,Z1582,Z1582⟩,⟨(R (R Z2448 u107 107) u127 127),Z6116,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3647,Z6923,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5082 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1789,Z5566,Z1789,Z1789⟩,⟨(R u52 Z2676 52),(R Z6364 u28 28),(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z4116,(R Z7247 u24 24),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4394,(R Z7590 u28 28),(R u1 Z39 1)⟩,⟨(R Z1074 u117 117),Z5227,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1966,Z5730,Z1966,Z1966⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6688,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4616 u107 107),Z7811,(R u7 Z309 7)⟩,⟨Z1381,(R (R Z5374 u90 90) u106 106),Z1381,Z1381⟩,⟨Z2242,Z5960,Z2242,Z2242⟩,⟨Z3449,(R Z6819 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4981 u106 106),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1639,Z5481,Z1639,Z1639⟩,⟨Z2488,Z6184,Z2488,Z2488⟩,⟨Z3801,Z7008,Z3801,Z3801⟩⟩,⟨⟨Z811,(R Z5103 u84 84),Z811,Z811⟩,⟨Z1823,Z5600,Z1823,Z1823⟩,⟨(R u126 Z2816 126),Z6428,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4164 u84 84),(R Z7295 u80 80),(R Z4164 u84 84),(R Z4164 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4450,(R Z7639 u24 24),(R u65 Z71 65)⟩,⟨Z1114,(R Z5271 u106 106),Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R Z5761 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6735,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4666,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5403 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2295,Z6000,Z2295,Z2295⟩,⟨Z3527,(R Z6841 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z629,(R (R Z5012 u106 106) u107 107),Z629,Z629⟩,⟨(R u65 Z1694 65),Z5515,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z6248,Z2560,Z2560⟩,⟨Z3859,(R Z7073 u80 80),Z3859,Z3859⟩⟩,⟨⟨Z864,(R (R Z5128 u84 84) u106 106),Z864,Z864⟩,⟨Z1846,Z5632,Z1846,Z1846⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R Z6494 u24 24) u28 28),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z4228,(R Z7359 u28 28),Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4506,(R Z7723 u24 24),(R Z166 u12 12)⟩,⟨(R u7 Z1148 7),Z5301,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2047 56),(R Z5791 u107 107),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3333,Z6761,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z418 65),(R Z4913 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1541 126),Z5435,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6052,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3594,Z6865,Z3594,Z3594⟩⟩,⟨⟨Z683,(R Z5038 u117 117),Z683,Z683⟩,⟨Z1741,(R Z5538 u117 117),Z1741,Z1741⟩,⟨Z2652,(R (R Z6306 u24 24) u80 80),Z2652,Z2652⟩,⟨(R Z4052 u84 84),Z7183,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5152 u84 84) u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1874,(R Z5664 u106 106),Z1874,Z1874⟩,⟨(R u121 Z2957 121),(R Z6532 u24 24),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4298 u90 90) u117 117),(R (R Z7446 u28 28) u80 80),(R (R Z4298 u90 90) u117 117),(R (R Z4298 u90 90) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4320,(R Z7469 u80 80),(R u1 Z6 1)⟩,⟨Z928,(R (R Z5159 u84 84) u107 107),Z928,Z928⟩,⟨Z1888,(R Z5672 u107 107),Z1888,Z1888⟩,⟨(R u121 Z2962 121),(R Z6556 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4524,(R Z7734 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5317 u90 90) u106 106),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2067,(R (R Z5798 u107 107) u117 117),Z2067,Z2067⟩,⟨Z3352,Z6772,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z430 65),(R Z4927 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1555,Z5441,Z1555,Z1555⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6068,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3613,Z6874,Z3613,Z3613⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5052 u117 117),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1757,(R Z5546 u106 106),Z1757,Z1757⟩,⟨(R Z2663 u116 116),(R Z6322 u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4078,(R Z7197 u80 80),Z4078,Z4078⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4364,Z7547,(R u65 Z28 65)⟩,⟨Z1023,(R Z5185 u84 84),Z1023,Z1023⟩,⟨Z1931,Z5700,Z1931,Z1931⟩,⟨(R (R Z3069 u107 107) u127 127),Z6636,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z289,(R Z4582 u106 106),Z7778,Z289⟩,⟨Z1341,(R Z5352 u90 90),Z1341,Z1341⟩,⟨(R (R Z2131 u106 106) u107 107),Z5838,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3415,Z6806,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z575 76),Z4958,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5466 u106 106),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2454,Z6136,Z2454,Z2454⟩,⟨Z3666,(R Z6939 u80 80),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z745 71),(R Z5089 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1797,(R Z5577 u117 117),Z1797,Z1797⟩,⟨(R u56 (R u52 Z2683 52) 56),Z6380,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,⟨(R Z4140 u84 84),Z7262,(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4405 u117 117),Z7602,(R u1 Z44 1)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),Z5245,(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R Z1976 u110 110),Z5738,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z3201 126),Z6715,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4632,Z7827,(R u71 Z320 71)⟩,⟨Z1391,(R (R Z5380 u90 90) u106 106),Z1391,Z1391⟩,⟨Z2248,(R Z5972 u80 80),Z2248,Z2248⟩,⟨Z3489,Z6828,Z3489,Z3489⟩⟩,⟨⟨Z605,Z4991,Z605,Z605⟩,⟨Z1654,(R Z5490 u117 117),Z1654,Z1654⟩,⟨(R (R Z2504 u80 80) u110 110),Z6200,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3823,Z7031,Z3823,Z3823⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5111 u84 84) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u52 Z1828 52),(R Z5610 u106 106),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6450 u24 24),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨(R (R Z4176 u84 84) u117 117),Z7313,(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4470,(R (R Z7693 u24 24) u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R Z5278 u107 107),Z1121,Z1121⟩,⟨(R u71 Z2016 71),(R Z5768 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3317,Z6742,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z363 71),Z4688,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1481,Z5419,Z1481,Z1481⟩,⟨Z2310,Z6012,Z2310,Z2310⟩,⟨Z3564,Z6849,Z3564,Z3564⟩⟩,⟨⟨Z647,(R (R Z5017 u106 106) u117 117),Z647,Z647⟩,⟨(R u65 Z1703 65),(R Z5522 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2607 u116 116),Z6266,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3868,(R Z7121 u24 24),Z3868,Z3868⟩⟩,⟨⟨Z878,(R Z5136 u84 84),Z878,Z878⟩,⟨Z1855,(R Z5643 u117 117),Z1855,Z1855⟩,⟨(R u57 Z2939 57),(R Z6506 u24 24),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4256 u90 90),Z7378,(R Z4256 u90 90),(R Z4256 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4332 u106 106),(R Z7483 u80 80),(R u1 Z16 1)⟩,⟨Z942,(R Z5165 u84 84),Z942,Z942⟩,⟨Z1899,(R (R Z5676 u107 107) u117 117),Z1899,Z1899⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6576,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4536,(R Z7741 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1239 57),(R (R Z5323 u90 90) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2077 u120 120),(R Z5805 u107 107),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3372,(R (R Z6782 u24 24) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R Z462 u12 12),(R Z4940 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u63 Z1560 63),Z5446,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2402,Z6080,Z2402,Z2402⟩,⟨Z3617,Z6889,Z3617,Z3617⟩⟩,⟨⟨Z705,(R Z5071 u84 84),Z705,Z705⟩,⟨(R Z1763 u106 106),(R Z5552 u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u52 Z2668 52),(R Z6336 u80 80),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z4092,Z7218,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4382 u106 106),Z7569,(R u65 Z32 65)⟩,⟨Z1044,(R Z5206 u90 90),Z1044,Z1044⟩,⟨Z1953,(R Z5711 u106 106),Z1953,Z1953⟩,⟨Z3107,Z6652,Z3107,Z3107⟩⟩,⟨⟨Z293,(R Z4594 u107 107),Z7787,Z293⟩,⟨(R Z1364 u28 28),(R Z5357 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2154 46),Z5845,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3427,Z6810,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z582 76),Z4966,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5471 u106 106),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2461,Z6152,Z2461,Z2461⟩,⟨Z3691,(R Z6983 u24 24),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z751 71),(R Z5094 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1816 u107 107),(R Z5589 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2735,Z6404,Z2735,Z2735⟩,⟨(R Z4148 u84 84),Z7278,(R Z4148 u84 84),(R Z4148 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4422,Z7615,(R u65 Z64 65)⟩,⟨Z1104,Z5256,Z1104,Z1104⟩,⟨(R u7 Z1986 7),(R Z5748 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3208 126),(R Z6721 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4644,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1427,(R (R Z5388 u90 90) u107 107),Z1427,Z1427⟩,⟨Z2256,(R Z5986 u24 24),Z2256,Z2256⟩,⟨Z3501,(R Z6832 u24 24),Z3501,Z3501⟩⟩,⟨⟨Z615,Z4996,Z615,Z615⟩,⟨(R Z1658 u80 80),Z5497,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2518 57),Z6212,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3830,Z7048,Z3830,Z3830⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5117 u84 84) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,(R Z5615 u106 106),Z1833,Z1833⟩,⟨(R u63 Z2836 63),Z6464,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4196,Z7326,Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4479 u107 107),(R Z7701 u24 24),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1126,Z5287,Z1126,Z1126⟩,⟨(R u71 Z2022 71),(R Z5774 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,Z6748,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z370 71),(R Z4716 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1496,Z5424,Z1496,Z1496⟩,⟨(R Z2342 u110 110),Z6028,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3572,Z6856,Z3572,Z3572⟩⟩,⟨⟨Z652,(R Z5027 u107 107),Z652,Z652⟩,⟨Z1713,Z5526,Z1713,Z1713⟩,⟨(R Z2612 u116 116),Z6280,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3882,Z7153,Z3882,Z3882⟩⟩,⟨⟨Z897,(R Z5142 u84 84),Z897,Z897⟩,⟨(R Z1865 u116 116),(R Z5654 u107 107),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2950 121),(R Z6514 u24 24),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4274 u90 90) u106 106),(R Z7404 u80 80),(R (R Z4274 u90 90) u106 106),(R (R Z4274 u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4348,(R Z7501 u24 24),(R u65 Z20 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5170 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1920 u117 117),Z5685,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3022 57),Z6592,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z247,(R (R Z4556 u106 106) u107 107),(R Z7749 u28 28),Z247⟩,⟨(R u121 Z1276 121),(R (R Z5336 u90 90) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2081 u120 120),Z5818,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3378,(R Z6788 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z509,(R Z4945 u90 90),Z509,Z509⟩,⟨(R u63 Z1571 63),Z5452,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2423,Z6104,Z2423,Z2423⟩,⟨Z3642,Z6912,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5077 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1773,Z5561,Z1773,Z1773⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6356,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,⟨(R Z4106 u117 117),(R Z7243 u24 24),(R Z4106 u117 117),(R Z4106 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4390,(R Z7581 u24 24),(R u1 Z36 1)⟩,⟨Z1054,(R Z5218 u117 117),Z1054,Z1054⟩,⟨Z1960,(R Z5720 u107 107),Z1960,Z1960⟩,⟨(R Z3121 u116 116),Z6672,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z297,(R Z4602 u107 107),Z7799,Z297⟩,⟨Z1373,(R Z5366 u90 90),Z1373,Z1373⟩,⟨Z2198,(R Z5864 u117 117),Z2198,Z2198⟩,⟨Z3443,Z6815,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z592 76),Z4972,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1633,(R Z5476 u107 107),Z1633,Z1633⟩,⟨Z2472,(R Z6176 u80 80),Z2472,Z2472⟩,⟨Z3775,(R Z6994 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5098 u84 84) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1820,(R Z5594 u117 117),Z1820,Z1820⟩,⟨(R (R Z2743 u54 54) u61 61),Z6416,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R (R Z4156 u84 84) u107 107),Z7284,(R (R Z4156 u84 84) u107 107),(R (R Z4156 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4440,(R Z7634 u24 24),(R u65 Z68 65)⟩,⟨Z1110,(R (R Z5268 u106 106) u107 107),Z1110,Z1110⟩,⟨(R u7 Z1993 7),(R (R Z5756 u106 106) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6726,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z334,Z4656,Z334,Z334⟩,⟨Z1447,(R Z5397 u90 90),Z1447,Z1447⟩,⟨(R u76 Z2287 76),Z5994,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3521,(R Z6836 u24 24),Z3521,Z3521⟩⟩,⟨⟨Z623,Z5007,Z623,Z623⟩,⟨(R u1 Z1672 1),(R Z5511 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),(R Z6236 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3841,Z7059,Z3841,Z3841⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5123 u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1837 52),Z5626,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u63 Z2842 63),Z6480,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R Z4216 u106 106),(R Z7348 u24 24),(R Z4216 u106 106),(R Z4216 u106 106)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4490,(R Z7715 u24 24),(R Z162 u12 12)⟩,⟨(R u7 Z1143 7),Z5293,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2035,(R Z5781 u106 106),Z2035,Z2035⟩,⟨Z3326,Z6758,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z398 1),(R Z4910 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1530 126),Z5429,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2347,(R Z6044 u80 80),Z2347,Z2347⟩,⟨Z3589,Z6862,Z3589,Z3589⟩⟩,⟨⟨Z657,Z5034,Z657,Z657⟩,⟨Z1729,Z5534,Z1729,Z1729⟩,⟨(R u52 Z2623 52),(R Z6296 u80 80),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3931,Z7175,Z3931,Z3931⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5149 u84 84) u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1869 u116 116),(R Z5659 u117 117),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2954 121),(R Z6522 u24 24),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4286 u90 90),(R Z7430 u80 80),(R Z4286 u90 90),(R Z4286 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4354 u117 117),(R Z7516 u24 24),(R u65 Z24 65)⟩,⟨Z973,(R Z5176 u84 84),Z973,Z973⟩,⟨Z1924,Z5693,Z1924,Z1924⟩,⟨(R u57 Z3034 57),Z6612,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z270,(R Z4564 u106 106),(R Z7760 u28 28),Z270⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5346 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2089 57),Z5826,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3385,(R Z6795 u24 24),Z3385,Z3385⟩⟩,⟨⟨Z519,Z4953,Z519,Z519⟩,⟨Z1585,Z5459,Z1585,Z1585⟩,⟨(R (R Z2450 u107 107) u127 127),Z6120,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3649,Z6925,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5083 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1790,Z5567,Z1790,Z1790⟩,⟨(R u56 (R u52 Z2677 52) 56),Z6368,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,⟨(R Z4124 u84 84),(R Z7250 u28 28),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4396,(R Z7594 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5228,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R Z1971 u110 110),Z5732,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3195 126),Z6692,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4622,Z7822,(R u7 Z316 7)⟩,⟨Z1384,(R (R Z5375 u90 90) u106 106),Z1384,Z1384⟩,⟨Z2243,Z5964,Z2243,Z2243⟩,⟨Z3469,Z6820,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z596 76),Z4983,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1641,Z5483,Z1641,Z1641⟩,⟨Z2497,Z6188,Z2497,Z2497⟩,⟨Z3803,Z7009,Z3803,Z3803⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5105 u84 84) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1824 52),Z5601,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u126 Z2818 126),Z6432,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4166 u84 84),(R Z7298 u80 80),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨Z88,Z4452,Z7659,Z88⟩,⟨Z1115,(R Z5272 u106 106),Z1115,Z1115⟩,⟨(R u71 Z2007 71),(R Z5762 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3302 126),(R Z6737 u24 24),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4668,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5406 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2296 46),Z6002,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3528,(R Z6842 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z631,(R Z5013 u106 106),Z631,Z631⟩,⟨(R u65 Z1695 65),Z5516,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2576 52),(R Z6252 u24 24),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3860,(R Z7075 u80 80),Z3860,Z3860⟩⟩,⟨⟨Z866,(R (R Z5129 u84 84) u107 107),Z866,Z866⟩,⟨Z1848,(R Z5634 u117 117),Z1848,Z1848⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R Z6496 u24 24) u28 28),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z4232,Z7367,Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4508,(R Z7726 u24 24),(R u76 Z182 76)⟩,⟨(R u7 Z1149 7),Z5305,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2052,(R (R Z5792 u107 107) u117 117),Z2052,Z2052⟩,⟨Z3335,(R Z6764 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z421 65),(R Z4914 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1542 126),Z5436,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6056,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3596,Z6866,Z3596,Z3596⟩⟩,⟨⟨Z684,Z5040,Z684,Z684⟩,⟨Z1744,Z5540,Z1744,Z1744⟩,⟨Z2658,(R (R Z6308 u24 24) u80 80),Z2658,Z2658⟩,⟨Z4056,Z7185,Z4056,Z4056⟩⟩,⟨⟨Z917,(R (R (R Z5153 u84 84) u106 106) u117 117),Z917,Z917⟩,⟨Z1876,(R Z5665 u106 106),Z1876,Z1876⟩,⟨(R u121 Z2958 121),(R Z6536 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4300 u90 90) u117 117),(R (R Z7450 u28 28) u80 80),(R (R Z4300 u90 90) u117 117),(R (R Z4300 u90 90) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4322,(R Z7470 u80 80),(R u1 Z7 1)⟩,⟨Z938,(R (R Z5160 u84 84) u107 107),Z938,Z938⟩,⟨Z1893,(R Z5673 u107 107),Z1893,Z1893⟩,⟨(R u121 Z2963 121),(R Z6560 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4528,(R Z7737 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5318 u90 90) u107 107),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2069,(R Z5800 u107 107),Z2069,Z2069⟩,⟨Z3353,Z6773,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z431 65),Z4929,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1556,Z5443,Z1556,Z1556⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6072,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3614,Z6875,Z3614,Z3614⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z5063 u84 84) u106 106),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R Z1760 u106 106),(R (R Z5547 u106 106) u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2664 u116 116),(R Z6324 u80 80),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4082 u106 106),(R Z7204 u24 24),(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4372,Z7548,(R u65 Z29 65)⟩,⟨Z1027,(R (R Z5188 u84 84) u117 117),Z1027,Z1027⟩,⟨Z1937,(R Z5703 u117 117),Z1937,Z1937⟩,⟨Z3071,Z6638,Z3071,Z3071⟩⟩,⟨⟨Z290,(R Z4584 u106 106),Z7779,Z290⟩,⟨Z1355,(R (R Z5354 u90 90) u107 107),Z1355,Z1355⟩,⟨(R u46 Z2141 46),(R Z5839 u117 117),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3422,(R Z6807 u24 24),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z576 76),Z4959,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5467 u106 106),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u46 Z2455 46),Z6140,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3670,(R Z6948 u24 24),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z746 71),(R Z5090 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1813 u107 107),Z5579,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 (R u52 Z2684 52) 56),Z6386,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,⟨(R Z4142 u84 84),Z7264,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4406 u117 117),Z7612,(R u1 Z45 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5248 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1977,Z5741,Z1977,Z1977⟩,⟨(R u126 Z3203 126),(R Z6716 u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4633 u117 117),Z7843,(R u71 Z322 71)⟩,⟨Z1392,(R (R Z5383 u90 90) u107 107),Z1392,Z1392⟩,⟨Z2250,Z5976,Z2250,Z2250⟩,⟨Z3495,(R (R Z6829 u24 24) u28 28),Z3495,Z3495⟩⟩,⟨⟨Z606,(R Z4992 u106 106),Z606,Z606⟩,⟨(R Z1655 u80 80),Z5492,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2506 u80 80) u110 110),Z6202,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3826,Z7037,Z3826,Z3826⟩⟩,⟨⟨(R u65 Z840 65),(R Z5113 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 Z1830 52),(R Z5611 u106 106),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u56 Z2828 56),(R Z6452 u24 24),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨(R Z4182 u84 84),Z7320,(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4474 u106 106),(R (R Z7694 u24 24) u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1123,(R Z5280 u107 107),Z1123,Z1123⟩,⟨(R u71 Z2018 71),(R Z5769 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3318,Z6743,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z364 71),(R Z4696 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1487,Z5420,Z1487,Z1487⟩,⟨Z2334,Z6014,Z2334,Z2334⟩,⟨Z3566,Z6850,Z3566,Z3566⟩⟩,⟨⟨Z649,(R Z5019 u106 106),Z649,Z649⟩,⟨(R u65 Z1704 65),(R Z5523 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2608 u116 116),Z6268,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3875,(R Z7130 u28 28),Z3875,Z3875⟩⟩,⟨⟨Z879,(R (R Z5138 u84 84) u106 106),Z879,Z879⟩,⟨Z1857,Z5645,Z1857,Z1857⟩,⟨(R u57 Z2941 57),(R Z6508 u24 24),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4264 u90 90),Z7379,(R Z4264 u90 90),(R Z4264 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4334 u107 107),(R Z7490 u24 24),(R u1 Z17 1)⟩,⟨Z943,(R Z5166 u84 84),Z943,Z943⟩,⟨Z1902,(R Z5678 u107 107),Z1902,Z1902⟩,⟨Z3018,Z6580,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4546,(R Z7743 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5325 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,(R Z5809 u107 107),Z2078,Z2078⟩,⟨Z3373,(R (R Z6783 u28 28) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z467 76),(R Z4941 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u63 Z1566 63),Z5448,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2404 63),Z6084,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3619,Z6892,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5073 u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,(R Z5554 u107 107),Z1765,Z1765⟩,⟨(R u52 Z2669 52),(R Z6340 u80 80),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z4100,Z7224,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4384 u106 106),Z7572,(R u65 Z33 65)⟩,⟨Z1046,(R Z5212 u106 106),Z1046,Z1046⟩,⟨Z1954,(R Z5712 u106 106),Z1954,Z1954⟩,⟨(R Z3118 u116 116),Z6656,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z294,(R Z4595 u107 107),Z7793,Z294⟩,⟨Z1369,(R (R Z5359 u90 90) u117 117),Z1369,Z1369⟩,⟨Z2193,(R Z5848 u117 117),Z2193,Z2193⟩,⟨Z3428,Z6811,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z586 76),Z4968,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5473 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2463,Z6160,Z2463,Z2463⟩,⟨Z3754,(R Z6985 u24 24),Z3754,Z3754⟩⟩,⟨⟨(R Z754 u80 80),(R Z5095 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1817 u107 107),Z5590,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2738,(R Z6406 u24 24),Z2738,Z2738⟩,⟨(R (R Z4150 u84 84) u106 106),Z7279,(R (R Z4150 u84 84) u106 106),(R (R Z4150 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4426,Z7622,(R u65 Z65 65)⟩,⟨Z1105,(R Z5258 u106 106),Z1105,Z1105⟩,⟨(R u7 Z1987 7),(R (R Z5753 u106 106) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6723,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4650,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u76 Z1430 76),(R Z5390 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2259,(R Z5988 u24 24),Z2259,Z2259⟩,⟨Z3503,(R Z6833 u24 24),Z3503,Z3503⟩⟩,⟨⟨Z618,Z5000,Z618,Z618⟩,⟨Z1659,(R Z5499 u117 117),Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z6216,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3833,Z7050,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z849 65),(R Z5120 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 Z1834 52),(R Z5618 u107 107),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2837,Z6468,Z2837,Z2837⟩,⟨Z4204,Z7329,Z4204,Z4204⟩⟩⟩,⟨⟨⟨Z141,(R Z4480 u107 107),(R Z7702 u24 24),Z141⟩,⟨Z1127,(R Z5288 u117 117),Z1127,Z1127⟩,⟨(R u71 Z2023 71),(R (R Z5775 u106 106) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3322,(R Z6754 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z387,(R Z4906 u84 84),Z387,Z387⟩,⟨Z1497,Z5425,Z1497,Z1497⟩,⟨(R Z2344 u110 110),Z6032,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3574,Z6857,Z3574,Z3574⟩⟩,⟨⟨Z653,Z5029,Z653,Z653⟩,⟨Z1723,(R Z5528 u117 117),Z1723,Z1723⟩,⟨Z2613,Z6284,Z2613,Z2613⟩,⟨Z3883,Z7155,Z3883,Z3883⟩⟩,⟨⟨Z909,(R Z5143 u84 84),Z909,Z909⟩,⟨Z1866,Z5655,Z1866,Z1866⟩,⟨(R u121 Z2951 121),(R Z6516 u24 24),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4276 u90 90) u106 106),(R Z7416 u80 80),(R (R Z4276 u90 90) u106 106),(R (R Z4276 u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4350,(R (R Z7512 u24 24) u28 28),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R Z5172 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1921 u117 117),Z5687,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6600,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z267,(R Z4558 u106 106),(R Z7750 u28 28),Z267⟩,⟨(R u121 Z1277 121),(R Z5338 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2082 u120 120),(R Z5819 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3380,(R Z6789 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4948 u90 90) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1574,(R Z5454 u106 106),Z1574,Z1574⟩,⟨Z2429,Z6108,Z2429,Z2429⟩,⟨Z3644,Z6919,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1787,(R Z5562 u117 117),Z1787,Z1787⟩,⟨(R u56 (R u52 Z2673 52) 56),(R Z6358 u24 24),(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,⟨(R Z4108 u117 117),(R Z7244 u24 24),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4392,(R Z7584 u24 24),(R u1 Z37 1)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5220,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1962,(R Z5723 u107 107),Z1962,Z1962⟩,⟨(R Z3123 u116 116),Z6676,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4603 u107 107),Z7802,(R u7 Z305 7)⟩,⟨Z1375,(R Z5371 u90 90),Z1375,Z1375⟩,⟨Z2204,Z5954,Z2204,Z2204⟩,⟨Z3445,Z6817,Z3445,Z3445⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4975 u117 117),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1634,(R (R Z5477 u107 107) u117 117),Z1634,Z1634⟩,⟨Z2485,Z6178,Z2485,Z2485⟩,⟨Z3776,(R Z6998 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R Z781 u12 12),(R Z5100 u84 84),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u52 Z1821 52),Z5596,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6420,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4160 u84 84),Z7287,(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4442,(R Z7636 u24 24),(R u65 Z69 65)⟩,⟨Z1112,(R Z5269 u106 106),Z1112,Z1112⟩,⟨(R u7 Z1995 7),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6728,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4658 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1461,(R (R Z5399 u90 90) u117 117),Z1461,Z1461⟩,⟨(R u76 Z2288 76),Z5996,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3522,(R Z6839 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z625,(R Z5008 u117 117),Z625,Z625⟩,⟨(R u65 Z1689 65),Z5513,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z6240,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3854,Z7061,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z856 65),(R Z5125 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u52 Z1838 52),Z5627,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6484,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨(R Z4220 u107 107),(R Z7352 u24 24),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4494,(R Z7717 u24 24),(R Z163 u12 12)⟩,⟨(R u7 Z1145 7),(R Z5294 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2042 56),(R (R Z5784 u106 106) u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3328,Z6759,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4911 u84 84) u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u126 Z1535 126),Z5432,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6046,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3591,Z6863,Z3591,Z3591⟩⟩,⟨⟨(R u46 Z661 46),Z5036,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1735,Z5535,Z1735,Z1735⟩,⟨Z2625,(R Z6300 u80 80),Z2625,Z2625⟩,⟨(R Z3935 u106 106),Z7179,(R Z3935 u106 106),(R Z3935 u106 106)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5150 u84 84) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1870 u116 116),Z5661,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z2955 121),(R Z6524 u24 24),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4292 u90 90),(R Z7433 u80 80),(R Z4292 u90 90),(R Z4292 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4355 u117 117),(R Z7518 u24 24),(R u65 Z25 65)⟩,⟨(R u52 Z974 52),(R Z5178 u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1925,(R Z5694 u117 117),Z1925,Z1925⟩,⟨(R u121 Z3046 121),Z6620,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z284,(R Z4566 u106 106),(R Z7763 u28 28),Z284⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5347 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2095 57),(R Z5828 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3386,(R Z6796 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z522 76),Z4954,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1591,(R Z5460 u117 117),Z1591,Z1591⟩,⟨(R Z2451 u127 127),Z6124,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3651,Z6927,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,(R Z5568 u117 117),Z1791,Z1791⟩,⟨(R u56 (R u52 Z2678 52) 56),Z6372,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,⟨(R (R Z4128 u84 84) u90 90),(R Z7254 u28 28),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4400,Z7598,(R u1 Z41 1)⟩,⟨Z1076,(R Z5237 u106 106),Z1076,Z1076⟩,⟨(R Z1972 u110 110),Z5733,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z3197 126),Z6708,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4624,Z7823,(R u7 Z317 7)⟩,⟨Z1388,(R (R Z5376 u90 90) u106 106),Z1388,Z1388⟩,⟨Z2244,Z5966,Z2244,Z2244⟩,⟨Z3470,Z6821,Z3470,Z3470⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4984,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1643,(R Z5484 u117 117),Z1643,Z1643⟩,⟨(R Z2501 u110 110),(R Z6190 u24 24),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3805,Z7017,Z3805,Z3805⟩⟩,⟨⟨(R u1 Z817 1),(R Z5107 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,Z5603,Z1825,Z1825⟩,⟨(R (R Z2821 u117 117) u120 120),Z6436,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨(R Z4168 u84 84),(R Z7300 u80 80),(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4456 u117 117),Z7668,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1116,(R (R Z5273 u106 106) u117 117),Z1116,Z1116⟩,⟨(R u71 Z2010 71),(R Z5763 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3303 126),(R Z6738 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4676,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5408 u90 90) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u46 Z2297 46),Z6004,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3531,(R Z6843 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z632,(R Z5014 u106 106),Z632,Z632⟩,⟨(R u65 Z1698 65),(R Z5517 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6256 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3861,(R Z7096 u24 24),Z3861,Z3861⟩⟩,⟨⟨Z868,(R Z5131 u84 84),Z868,Z868⟩,⟨Z1849,Z5636,Z1849,Z1849⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6498 u24 24),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4236,Z7369,Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4514 u106 106),(R Z7727 u24 24),(R u76 Z185 76)⟩,⟨Z1222,(R Z5308 u117 117),Z1222,Z1222⟩,⟨Z2057,(R Z5794 u107 107),Z2057,Z2057⟩,⟨Z3339,Z6765,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z422 65),(R Z4915 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1546 126),Z5437,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6058 u24 24),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3609,Z6868,Z3609,Z3609⟩⟩,⟨⟨Z686,Z5045,Z686,Z686⟩,⟨Z1750,(R Z5543 u106 106),Z1750,Z1750⟩,⟨(R Z2660 u116 116),(R (R Z6312 u28 28) u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4064,(R (R Z7191 u24 24) u80 80),Z4064,Z4064⟩⟩,⟨⟨Z919,(R (R Z5155 u84 84) u106 106),Z919,Z919⟩,⟨Z1877,(R Z5666 u106 106),Z1877,Z1877⟩,⟨(R u121 Z2959 121),(R Z6544 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4306 u90 90),(R Z7454 u80 80),(R Z4306 u90 90),(R Z4306 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36359 ok36359)
