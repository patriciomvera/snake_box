import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s28132 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 3288670247) (lf 136350985551916) (lf 3288670247) (lf 3288670247)) (node (lf 48933703852101) (lf 7969660049559096819724) (lf 48933703852101) (lf 48933703852101)) (node (lf 1648378493358686254) (lf 7453232293481722200100) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 95118293049477) (lf 12482723851) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 125357748158536) (lf 16040452263) (lf 16040452263)) (node (lf 14027448521) (lf 6272586620770541846548) (lf 14027448521) (lf 14027448521)) (node (lf 16712130791) (lf 909823888732012592) (lf 16712130791) (lf 16712130791))) (node (node (lf 116558232961156) (lf 116554004594699) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576050203) (lf 8412697184591615311930) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 8191327227616722354196) (lf 122610245066907) (lf 122610245066907)) (lf 3244303)) (node (node (lf 4228128799) (lf 1026915279751708712) (lf 4228128799) (lf 4228128799)) (node (lf 869298094524989600) (lf 8486529214475047567450) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 59930162520133) (lf 972859989864153110) (lf 59930162520133) (lf 59930162520133)) (lf 3547567))) (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 11745452195) (lf 954857684640301100) (lf 11745452195) (lf 11745452195)) (node (lf 118761216090310) (lf 6272586616372495335436) (lf 118761216090310) (lf 118761216090310)) (node (lf 17114718383) (lf 101166076461092) (lf 17114718383) (lf 17114718383))) (node (node (lf 1695889) (lf 14630469643) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 139652204838996) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726248130400632900) (lf 6125057704176870785044) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007707) (lf 118759604682840) (lf 1007707) (lf 1007707))) (node (node (lf 729111) (lf 1116978477548240924) (lf 729111) (lf 729111)) (node (lf 12685107373) (lf 8043735284817523802176) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 6493992586751244533782) (lf 14832853205) (lf 14832853205)) (lf 3326235)) (node (node (lf 12953329809) (lf 837769590141796392) (lf 12953329809) (lf 12953329809)) (node (lf 46734412128323) (lf 909811794976522266) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029942616103) (lf 7453250302382673575962) (lf 61029942616103) (lf 61029942616103)) (lf 3539277))) (node (node (node (lf 2483134469) (lf 85771235803164) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 105565330604086) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947140) (lf 7453232280287582666764) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811059) (lf 909828290939273254) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 981884783653765174) (lf 5436088337) (lf 5436088337)) (node (lf 11437260579116744491030) (lf 7379535399074901999670) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103367511432038939215151174) (lf 7969741118750436147220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310388927) (lf 7969930297422576746566) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 981886983751221386) (lf 126454307012636) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115691405495) (lf 9371900862525073948744) (lf 106115691405495) (lf 106115691405495)) (node (lf 140202699612367) (lf 7453277321781414592534) (lf 140202699612367) (lf 140202699612367)) (lf 3195179)) (node (node (lf 12013887651) (lf 109956934729768) (lf 12013887651) (lf 12013887651)) (node (lf 8412670170696942895236) (lf 134702926594110) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846502) (lf 828753601639006240) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211615))) (node (node (node (lf 1138699) (lf 139646432772107) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 125356808634426) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 8781559983183671934988) (lf 14027448519) (lf 14027448519)) (node (lf 958549) (lf 7453277332776530870314) (lf 958549) (lf 958549))) (node (node (lf 12013707411) (lf 105558888153099) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 8486457137089800208438) (lf 135802505322663) (lf 135802505322663)) (node (lf 136903762026697) (lf 7969849205141493235732) (lf 136903762026697) (lf 136903762026697)) (lf 3514795)) (node (node (lf 103914386186381) (lf 9371846795140289593372) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028256) (lf 1117009263874179148) (lf 175926223028256) (lf 175926223028256)) (node (lf 120960776274080) (lf 7674728322658879438870) (lf 120960776274080) (lf 120960776274080)) (lf 3522871)) (node (node (lf 30239321546787) (lf 1026940568519524392) (lf 30239321546787) (lf 30239321546787)) (node (lf 127007486173379) (lf 1103512764146368586) (lf 127007486173379) (lf 127007486173379)) (node (lf 16040878283) (lf 7453376406470775062560) (lf 16040878283) (lf 16040878283)) (lf 3342697)))) (node (node (node (node (lf 155659) (lf 3539321) (lf 155659) (lf 155659)) (node (lf 57727649128485) (lf 9371765739143089799212) (lf 57727649128485) (lf 57727649128485)) (node (lf 7047028805) (lf 5682272791614206427148) (lf 7047028805) (lf 7047028805)) (node (lf 1958119) (lf 7010528450110397169700) (lf 1958119) (lf 1958119))) (node (node (lf 774704907479523466) (lf 12886040640) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941189365801) (lf 14227767372) (lf 26941189365801) (lf 26941189365801)) (node (lf 1712273) (lf 7453178241490100633620) (lf 1712273) (lf 1712273)) (node (lf 16577781943) (lf 104465953521726) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691241495) (lf 119856096297046) (lf 3691241495) (lf 3691241495)) (node (lf 11585104749883086422042) (lf 900825483691229248) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 999920078253801626) (lf 6125012669280108625942) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195157)) (node (node (lf 6375596059) (lf 12214255656) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 9372063008604333998182) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280644) (lf 6272613645666841002010) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227975))) (node (node (node (lf 1335435) (lf 85771235426332) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 1144008871808434220) (lf 1417261) (lf 1417261)) (node (lf 12175202411205714526218) (lf 7453178237092054122508) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1949872) (lf 891802893152731172) (lf 1949872) (lf 1949872))) (node (node (lf 1695879) (lf 15301959780) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 16643981398) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311307530389) (lf 7231862348601457147924) (lf 119311307530389) (lf 119311307530389)) (node (lf 893021) (lf 8191264200311683235902) (lf 893021) (lf 893021))) (node (node (lf 1269787) (lf 774704902915325980) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 954873077803089992) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 738672809240461334) (lf 14832803997) (lf 14832803997)) (lf 3490077)) (node (node (lf 2885984291) (lf 981884780365135912) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 1103492970118201376) (lf 55531042086981) (lf 55531042086981)) (node (lf 65428391780391) (lf 7453340374375221149722) (lf 65428391780391) (lf 65428391780391)) (lf 3342673))) (node (node (node (lf 13221601413) (lf 1105960) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511141) (lf 12214517814) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 882806691430170636) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 101166210678822) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 1144014369366392843) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091763) (lf 864791189785149494) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106603593) (lf 7453277320681902964756) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204243271870) (lf 972886378143219782) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 51129505521691) (lf 8412535038512355262492) (lf 51129505521691) (lf 51129505521691)) (node (lf 140200686117039) (lf 1117002666804428872) (lf 140200686117039) (lf 140200686117039)) (node (lf 14967087265) (lf 891813891356016662) (lf 14967087265) (lf 14967087265)) (lf 3326251)) (node (node (lf 55528357437477) (lf 1117002666804314152) (lf 55528357437477) (lf 55528357437477)) (node (lf 43435608825923) (lf 134704671424600) (lf 43435608825923) (lf 43435608825923)) (node (lf 9076870067985174806694) (lf 7453277327278972731424) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342687))) (node (node (node (lf 614411) (lf 837764098019508268) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 109964048269376) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 6124994653782087483412) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 7453367404769078444074) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 109960491614280) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 9371972910223507357750) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52233044189211) (lf 7969876226739257507860) (lf 52233044189211) (lf 52233044189211)) (lf 3211529)) (node (node (lf 103914654638221) (lf 1026906483658948636) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421857) (lf 1026940568519524428) (lf 106115691421857) (lf 106115691421857)) (node (lf 13060754226330580041762) (lf 7453376400973216923670) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 3506491)) (node (node (lf 10847144912192706764834) (lf 1144039658134208552) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1035941177416278150) (lf 5682263784414951669772) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15973761226) (lf 891800694129475616) (lf 15973761226) (lf 15973761226)) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 3391869) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 864785691555921964) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 6493929530858903093260) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 17114718439) (lf 7305703376888051138596) (lf 17114718439) (lf 17114718439))) (node (node (lf 385035) (lf 622603) (lf 385035) (lf 385035)) (node (lf 35737416605713) (lf 15435874380) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107619411) (lf 6272613642368306118676) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264583272) (lf 107764488405060) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10256777044239291965458) (lf 1144034161448697946) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 105015911276699) (lf 8412616123096857378880) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869909) (lf 7674539171474529533974) (lf 6241869909) (lf 6241869909)) (lf 3277079)) (node (node (lf 1318945) (lf 622632) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 1103469879568367636) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304034852) (lf 7305631313796454940698) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3457353))) (node (node (node (lf 1597603) (lf 10470121500) (lf 1597603) (lf 1597603)) (node (lf 59926403964941) (lf 9371900847131911159852) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698504387) (lf 828750301761896460) (lf 14698504387) (lf 14698504387)) (node (lf 1007735) (lf 828759099599880230) (lf 1007735) (lf 1007735))) (node (node (lf 139277) (lf 16643981323) (lf 139277) (lf 139277)) (node (lf 3959840787) (lf 136354072559706) (lf 3959840787) (lf 3959840787)) (node (lf 9003002018649834406084) (lf 7969732111551181389844) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1810621) (lf 891820485338775620) (lf 1810621) (lf 1810621))) (node (node (lf 85232590957989897477251082) (lf 102265050841116) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956091) (lf 1035937872303718472) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451407) (lf 7231871356900223533078) (lf 69825364451407) (lf 69825364451407)) (lf 3211559)) (node (node (lf 3422904355) (lf 1026922976333217832) (lf 3422904355) (lf 3422904355)) (node (lf 125908377182403) (lf 1103496269055787046) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526599) (lf 909811794104107034) (lf 131407143526599) (lf 131407143526599)) (lf 3473749))) (node (node (node (lf 1237127) (lf 102258474024971) (lf 1237127) (lf 1237127)) (node (lf 846773498580123812) (lf 136351656640566) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449747535) (lf 101164465848332) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 7453367402570055188518) (lf 2023635) (lf 2023635))) (node (node (lf 936845490254913676) (lf 900822189384204346) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 105015777091735) (lf 900819986804178998) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973401673) (lf 882806691967041556) (lf 5973401673) (lf 5973401673)) (node (lf 3187075) (lf 8781623067663315697738) (lf 3187075) (lf 3187075))) (node (node (lf 51129237020685) (lf 9150449837458353291292) (lf 51129237020685) (lf 51129237020685)) (node (lf 864796144299327662) (lf 9150566955237920948296) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14832836817) (lf 999900282413105174) (lf 14832836817) (lf 14832836817)) (lf 3178801)) (node (node (lf 125905692565637) (lf 126450682921000) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687899719) (lf 1103490773510832196) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755017) (lf 972878685319921696) (lf 66527500755017) (lf 66527500755017)) (lf 3391845))) (node (node (node (lf 1663115) (lf 94567328825388) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 119859653066816) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 7010438369321756573716) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 8191264189316566958122) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 1035937874518523976) (lf 1220629) (lf 1220629)) (node (lf 12886417590) (lf 7822320309438543102010) (lf 12886417590) (lf 12886417590)) (node (lf 104576584825608357357961242) (lf 8191246162823429537812) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178765)) (node (node (lf 6936696433977169445004) (lf 8412697168098940895260) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557171377) (lf 1117009263874195540) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789603) (lf 891795196571336726) (lf 15369789603) (lf 15369789603)) (lf 3277119)) (node (node (lf 127005875364007) (lf 102266124582956) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 6272559594774731063308) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857051963562) (lf 909815092638990368) (lf 130857051963562) (lf 130857051963562)) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 10994520702000933650442) (lf 7822320301741961707564) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 119311039013061) (lf 7674521151578461880332) (lf 119311039013061) (lf 119311039013061)) (node (lf 17114718383) (lf 855785095276511268) (lf 17114718383) (lf 17114718383))) (node (node (lf 9961593105864873607178) (lf 14228217940) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 11215908654132681310224) (lf 119860995244116) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14698569923) (lf 7305631310497920057364) (lf 14698569923) (lf 14698569923)) (node (lf 136905708437688) (lf 999910180299456586) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2214780949) (lf 85767007567900) (lf 2214780949) (lf 2214780949)) (node (lf 855787295844155546) (lf 954868679756578880) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6241820701) (lf 7969714098252183502870) (lf 6241820701) (lf 6241820701)) (lf 3195163)) (node (node (lf 35736342732817) (lf 15301640232) (lf 35736342732817) (lf 35736342732817)) (node (lf 14161633475) (lf 909809595953266710) (lf 14161633475) (lf 14161633475)) (node (lf 134155788124324) (lf 7453223280784909303834) (lf 134155788124324) (lf 134155788124324)) (lf 3342667))) (node (node (node (lf 172037) (lf 900805696441352220) (lf 172037) (lf 172037)) (node (lf 11068532859376786292772) (lf 8412697176895033917484) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 59928551710789) (lf 6493992581253686394892) (lf 59928551710789) (lf 59928551710789)) (node (lf 1007715) (lf 792724800862027814) (lf 1007715) (lf 1007715))) (node (node (lf 270353) (lf 900819990092513334) (lf 270353) (lf 270353)) (node (lf 12550824099) (lf 139653278580836) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 6494001592850987663380) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544902529118) (lf 8191327254005001420868) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 120409073868947) (lf 116558702215196) (lf 120409073868947) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 8043735289215570313288) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 105785658223678075989245982) (lf 7969741119849947774998) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3326247)) (node (node (lf 15235063971) (lf 1035933474257109032) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 1103492970789290026) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941351) (lf 7453223284083444187168) (lf 135805726941351) (lf 135805726941351)) (lf 3359067))) (node (node (node (lf 598021) (lf 126452897726504) (lf 598021) (lf 598021)) (node (lf 846773498580074636) (lf 12482871354) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989319) (lf 7674755338759085572108) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 8191264187117543702566) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 1035930178205564986) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669463) (lf 9150485880549023481910) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901717) (lf 972878684514615316) (lf 8120901717) (lf 8120901717)) (lf 3293443)) (node (node (lf 10478164982626875768844) (lf 8043681221830785957916) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1144019321196298414) (lf 9150620998433449492552) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 122060556402896) (lf 7969849206241004863510) (lf 122060556402896) (lf 122060556402896)) (lf 3359031)) (node (node (lf 125355399856260) (lf 1035944469373550632) (lf 125355399856260) (lf 125355399856260)) (node (lf 12027736550504854519879) (lf 1103500669249847366) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 66527500738601) (lf 7453367399271520305184) (lf 66527500738601) (lf 66527500738601)) (lf 3539301))) (node (node (node (lf 81000833945388945089052676) (lf 12214919222) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 13422395464) (lf 11745452199) (lf 11745452199)) (node (lf 12396576851988690042896) (lf 7969669061156398088212) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798679) (lf 7453376415266868084784) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525670533) (lf 116557561364556) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328261814) (lf 9150485882748046737466) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610379350171) (lf 8191264177221939052564) (lf 122610379350171) (lf 122610379350171)) (lf 3293453)) (node (node (lf 8117414155484147122316) (lf 819749693805658152) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869299194305118384) (lf 9371981933915436531796) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1859747) (lf 909809595080851478) (lf 1859747) (lf 1859747)) (lf 3408193)) (node (node (lf 1035927981531652230) (lf 116559775957036) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874311) (lf 7231790286609372577804) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 6494001601647080685604) (lf 1957999) (lf 1957999)) (lf 3506547))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 57727649128487) (lf 139649520484396) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874309) (lf 8191020978444014092300) (lf 57729796874309) (lf 57729796874309)) (node (lf 1648386740299874350) (lf 7969741127546529169444) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 6346382602072256233604) (lf 12483387450) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 126457259802696) (lf 16040583343) (lf 16040583343)) (node (lf 1712335) (lf 828747003763834900) (lf 1712335) (lf 1712335)) (node (lf 16712130743) (lf 882809992917844030) (lf 16712130743) (lf 16712130743))) (node (node (lf 954848892909928580) (lf 981901276328181844) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104751532957909034) (lf 8486529196882861523002) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245001371) (lf 972858890352525332) (lf 122610245001371) (lf 122610245001371)) (lf 3260687)) (node (node (lf 6375612447) (lf 1035922479140667432) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 9371981937213971415130) (lf 1597507) (lf 1597507)) (node (lf 59930430971973) (lf 8781623039076013375510) (lf 59930430971973) (lf 59930430971973)) (lf 3195205))) (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (node (lf 12550791339) (lf 94563771973676) (lf 12550791339) (lf 12550791339)) (node (lf 118761216090308) (lf 828747003226963980) (lf 118761216090308) (lf 118761216090308)) (node (lf 140203773452495) (lf 7453340379872779288612) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433739) (lf 14630871130) (lf 1433739) (lf 1433739)) (node (lf 12953460909) (lf 14630469718) (lf 12953460909) (lf 12953460909)) (node (lf 102762974726248130400632852) (lf 6272631656766815633428) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007675) (lf 7453367415764194721854) (lf 1007675) (lf 1007675))) (node (node (lf 270357) (lf 1144000075715117084) (lf 270357) (lf 270357)) (node (lf 12685107357) (lf 8412697187890150195264) (lf 12685107357) (lf 12685107357)) (node (lf 14832853149) (lf 7231862349700968775702) (lf 14832853149) (lf 14832853149)) (lf 3375389)) (node (node (lf 105563922071696) (lf 864791188308672552) (lf 105563922071696) (lf 105563922071696)) (node (lf 46734412161093) (lf 1103492969715548186) (lf 46734412161093) (lf 46734412161093)) (node (lf 65427989127207) (lf 7453277323980437848090) (lf 65427989127207) (lf 65427989127207)) (lf 3178833))) (node (node (node (lf 4630618117) (lf 981870490002604060) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 109963377180726) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947084) (lf 7453250294686092181516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 679987) (lf 936849888703545382) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 1026920779927552054) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 8043618185729653817398) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151126) (lf 747678908983590932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310257855) (lf 8191291226307494019142) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1286173) (lf 136349911810076) (lf 1286173) (lf 1286173)) (node (lf 106115691405487) (lf 981894675970048072) (lf 106115691405487) (lf 106115691405487)) (node (lf 139652943790286) (lf 7969786155846221561878) (lf 139652943790286) (lf 139652943790286)) (lf 3244331)) (node (node (lf 15235113123) (lf 981894675969933352) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276495052932) (lf 134703329247300) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1071983720075411622) (lf 7453232291282698944544) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3244383))) (node (node (node (lf 106507) (lf 11543830572) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 126456320278586) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 5682272796012252938260) (lf 14966989007) (lf 14966989007)) (node (lf 2040053) (lf 909828291207708714) (lf 2040053) (lf 2040053))) (node (node (lf 14161191059) (lf 109960491532360) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322647) (lf 1026920777310191670) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885001) (lf 7305793440084505690132) (lf 16711885001) (lf 16711885001)) (lf 3547567)) (node (node (lf 88521223348365) (lf 954848888547278876) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926222913568) (lf 119852807929932) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 7969876227838769135638) (lf 1859683) (lf 1859683)) (lf 3359035)) (node (node (lf 56628540153895) (lf 1144034160575987752) (lf 56628540153895) (lf 56628540153895)) (node (lf 927851487757353094) (lf 134704133898320) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040878251) (lf 7674737335355692335136) (lf 16040878251) (lf 16040878251)) (lf 3162479)))) (node (node (node (node (lf 286731) (lf 3187075) (lf 286731) (lf 286731)) (node (lf 7046766629) (lf 837764093791649836) (lf 7046766629) (lf 7046766629)) (node (lf 5973352521) (lf 6051207673089068548108) (lf 5973352521) (lf 5973352521)) (node (lf 2089199) (lf 7453250307880231714852) (lf 2089199) (lf 2089199))) (node (node (lf 774704907278172292) (lf 13422878792) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416622125) (lf 704588) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 7674539170375017906196) (lf 1728595) (lf 1728595)) (node (lf 1144050661371723958) (lf 891820490707484740) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 5838725143) (lf 125351037157387) (lf 5838725143) (lf 5838725143)) (node (lf 105016045559979) (lf 7822320312737077985344) (lf 105016045559979) (lf 105016045559979)) (node (lf 990912328639266970) (lf 828747003898052630) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162391)) (node (node (lf 4228112407) (lf 12482723880) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 1103463281961631756) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 6493974574551758274586) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260743))) (node (node (node (lf 1597579) (lf 774704907143184412) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 954857684774584364) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175256455500821782538) (lf 6051252709085342334988) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 15973613744) (lf 909817291662245924) (lf 15973613744) (lf 15973613744))) (node (node (lf 1695919) (lf 15435874315) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 17046683734) (lf 1466419) (lf 1466419)) (node (lf 121510599237829) (lf 7305649324896429572116) (lf 121510599237829) (lf 121510599237829)) (node (lf 1711434936395595868) (lf 7674737355146901635140) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 50031738724379) (lf 7822194192156302082076) (lf 50031738724379) (lf 50031738724379)) (node (lf 864795044787617948) (lf 109956934762568) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1826911) (lf 6494001593950499291158) (lf 1826911) (lf 1826911)) (lf 3522845)) (node (node (lf 2886000675) (lf 1035927976698888232) (lf 2886000675) (lf 2886000675)) (node (lf 46734412128261) (lf 134702523777060) (lf 46734412128261) (lf 46734412128261)) (node (lf 61029808136231) (lf 7674755346455666966554) (lf 61029808136231) (lf 61029808136231)) (lf 3375445))) (node (node (node (lf 11074183301) (lf 327691) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 119858981978166) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 891813890684928012) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 1071957877524906022) (lf 2007251) (lf 2007251))) (node (node (lf 11879587985) (lf 1144014370239397942) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957927) (lf 8043645207327418089526) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882133) (lf 7969786154746709934100) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204243140798) (lf 999907975907491910) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 15944730714125) (lf 7379535384781250838556) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866551) (lf 1144024264971305032) (lf 140200551866551) (lf 140200551866551)) (node (lf 14967054545) (lf 909828289865531414) (lf 14967054545) (lf 14967054545)) (lf 3391789)) (node (node (lf 55528357404677) (lf 1144024264971190312) (lf 55528357404677) (lf 55528357404677)) (node (lf 56629748359235) (lf 16443179112) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500755045) (lf 792721502327144480) (lf 66527500755045) (lf 66527500755045)) (lf 3514795))) (node (node (node (lf 1155211) (lf 900814492534374444) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 12885524544) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 6272568606372032331796) (lf 16040714443) (lf 16040714443)) (node (lf 8523817079) (lf 7453376411968333201450) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013756563) (lf 981894679258415176) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 9371981917422762115126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398278171) (lf 7453376399873705295892) (lf 51133398278171) (lf 51133398278171)) (lf 3227913)) (node (node (lf 121506840682637) (lf 1116978477548535836) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691389105) (lf 1035953265466703948) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 7674737329858134196246) (lf 15504023779) (lf 15504023779)) (lf 3522875)) (node (node (lf 10847144912193109426215) (lf 1117019159478976552) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1035941177349128326) (lf 5903624713299868942348) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15973761194) (lf 7674755349754201849888) (lf 15973761194) (lf 15973761194)) (lf 3309935)))) (node (node (node (node (lf 9518817198302440800260) (lf 3416479) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 90067113590792198824411146) (lf 8043645201829859950636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614661) (lf 828744804203675660) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911055) (lf 7453277329477995986980) (lf 16040911055) (lf 16040911055))) (node (node (lf 647179) (lf 1138764) (lf 647179) (lf 647179)) (node (lf 35737416572945) (lf 16643981388) (lf 35737416572945) (lf 35737416572945)) (node (lf 14698586323) (lf 6493974571253223391252) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583256) (lf 1071965575314260038) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 100065692762246) (lf 1144039658134208523) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015911211163) (lf 8486403099391829803072) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869901) (lf 828750302432985110) (lf 6241869901) (lf 6241869901)) (lf 3293463)) (node (node (lf 35736342749213) (lf 14227767336) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624729795) (lf 134702523645972) (lf 13624729795) (lf 13624729795)) (node (lf 134155788370116) (lf 7453205266386399789082) (lf 134155788370116) (lf 134155788370116)) (lf 3490121))) (node (node (node (lf 7158066364012550996100) (lf 819740903416971292) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 1026915279752052780) (lf 26941055082509) (lf 26941055082509)) (node (lf 981897982089117834) (lf 7010483400919983849484) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974947) (lf 7305703377987562766374) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 16644137080) (lf 2214731789) (lf 2214731789)) (node (lf 12550856883) (lf 139652607492186) (lf 12550856883) (lf 12550856883)) (node (lf 9003002018649834406036) (lf 8191093040436098662420) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16376365244) (lf 7969930296323065118788) (lf 16376365244) (lf 16376365244))) (node (node (lf 85232590957989897410068490) (lf 105563585773596) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956087) (lf 1117002666804346952) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913148743045081579550) (lf 7305658333195195957270) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3227943)) (node (node (lf 11208532131) (lf 1035930175722176552) (lf 11208532131) (lf 11208532131)) (node (lf 125908377215173) (lf 134701315325990) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526567) (lf 8781559990880253329434) (lf 131407143526567) (lf 131407143526567)) (lf 3490133))) (node (node (node (lf 1368199) (lf 102263909990440) (lf 1368199) (lf 1368199)) (node (lf 792728653582860428) (lf 139650191573046) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 7453340366678639755276) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 7453376409769309945894) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 102259682131979) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 8043681236124437119030) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901719) (lf 891813891221798932) (lf 8120901719) (lf 8120901719)) (node (lf 3195139) (lf 8781650089261079969866) (lf 3195139) (lf 3195139))) (node (node (lf 10478164982626875818004) (lf 900805692481929244) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1144019871287689398) (lf 8486529204579442917448) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 14832836769) (lf 101165136936982) (lf 14832836769) (lf 14832836769)) (lf 3211569)) (node (node (lf 94569074278532) (lf 136347495530536) (lf 94569074278532) (lf 94569074278532)) (node (lf 56630151012419) (lf 1103496271069052996) (lf 56630151012419) (lf 56630151012419)) (node (lf 66527500754985) (lf 101165808025632) (lf 66527500754985) (lf 66527500754985)) (lf 3424613))) (node (node (node (lf 1155085) (lf 981879286095626284) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 125357211287616) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 7231799298206673846292) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 909820590197129258) (lf 8523800679) (lf 8523800679))) (node (node (lf 5704491029) (lf 1117002667811340360) (lf 5704491029) (lf 5704491029)) (node (lf 136352328261814) (lf 900822185827434554) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357895706) (lf 891794097059708948) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3195149)) (node (node (lf 8117288054694580748428) (lf 8486529180390187106332) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557171361) (lf 8486529211176512684116) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892579) (lf 7674755344256643710998) (lf 1892579) (lf 1892579)) (lf 3309887)) (node (node (lf 819750800901554310) (lf 105564659515436) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259987013) (lf 6493920523659648335884) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693645) (lf 8781559994178788212768) (lf 7315693645) (lf 7315693645)) (lf 3391859)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 8412616112101741101100) (lf 11745468587) (lf 11745468587)) (node (lf 972891882211819716) (lf 7969669056758351577100) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 17114718439) (lf 882806693040783396) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187979) (lf 1106006) (lf 1187979) (lf 1187979)) (node (lf 106114751783085) (lf 125358553464916) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 7453205263087864905748) (lf 14698569875) (lf 14698569875)) (node (lf 1121531563521802424) (lf 111063023288394) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 188437) (lf 954848888546983964) (lf 188437) (lf 188437)) (node (lf 846779546229620890) (lf 981890277923455040) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6241755165) (lf 720658410730946582) (lf 6241755165) (lf 6241755165)) (lf 3244315)) (node (node (lf 4362346513) (lf 15435874344) (lf 4362346513) (lf 4362346513)) (node (lf 15235375299) (lf 1103492969447112726) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 828753601236353050) (lf 1892455) (lf 1892455)) (lf 3391821))) (node (node (node (lf 303109) (lf 900805696709787676) (lf 303109) (lf 303109)) (node (lf 11068532859376786292748) (lf 9150611975841031946284) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 42336231399437) (lf 828752500785184780) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007699) (lf 855785095410728998) (lf 1007699) (lf 1007699))) (node (node (lf 401425) (lf 100064886882358) (lf 401425) (lf 401425)) (node (lf 12550824083) (lf 136354877866086) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 828753600833699860) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902529086) (lf 972885278631592004) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 837755303000948874) (lf 10469687324) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 96114251527134608856825886) (lf 8412670170690432434248) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14967070927) (lf 747680008495218710) (lf 14967070927) (lf 14967070927)) (lf 3457321)) (node (node (lf 11476983971) (lf 1116998268757737512) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276696404162) (lf 909820591472197674) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 131407143297191) (lf 8191093047033168429088) (lf 131407143297191) (lf 131407143297191)) (lf 3391835))) (node (node (node (lf 335889) (lf 126453166161960) (lf 335889) (lf 335889)) (node (lf 1433647) (lf 116560715481146) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 7969903243938975268876) (lf 7449731143) (lf 7449731143)) (node (lf 1108019663920054450) (lf 909818391173873702) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5570256915) (lf 1116994971498381370) (lf 5570256915) (lf 5570256915)) (node (lf 105015642841239) (lf 9371846809433940754486) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901705) (lf 999900282278887444) (lf 8120901705) (lf 8120901705)) (lf 3318163)) (node (node (lf 88521223397525) (lf 8412616103305648078876) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 981901273039798348) (lf 1581121) (lf 1581121)) (node (lf 122060556402848) (lf 855766399552307222) (lf 122060556402848) (lf 122060556402848)) (lf 3408183)) (node (node (lf 1026915284114751620) (lf 1144030862041055272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736550504854511682) (lf 134703462809670) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 57731139051561) (lf 7674728328156437577760) (lf 57731139051561) (lf 57731139051561)) (lf 3359079))) (node (node (node (lf 81000834017446539126980612) (lf 12214255627) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 116561655005256) (lf 12819226795) (lf 12819226795)) (node (lf 12396576851988690042896) (lf 675621314945531924) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798647) (lf 7674755358550294872112) (lf 7986798647) (lf 7986798647))) (node (node (lf 85771907383428) (lf 9328836684) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644571321) (lf 9371846811632964010042) (lf 16644571321) (lf 16644571321)) (node (lf 121510733439179) (lf 8781559987581718446100) (lf 121510733439179) (lf 121510733439179)) (lf 3326221)) (node (node (lf 8117414157133615890572) (lf 900814488306286632) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 869299194305118368) (lf 1026940568519524438) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876069) (lf 8781559988681230073878) (lf 1876069) (lf 1876069)) (lf 3440961)) (node (node (lf 8486322024707295297670) (lf 11543429164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416071) (lf 7305577262904345001996) (lf 5436416071) (lf 5436416071)) (node (lf 69826438291535) (lf 828753601907441700) (lf 69826438291535) (lf 69826438291535)) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 286725) (lf 286725)) (node (lf 7046766631) (lf 819749695282135084) (lf 7046766631) (lf 7046766631)) (node (lf 5436416069) (lf 666609717644263436) (lf 5436416069) (lf 5436416069)) (node (lf 13503584176538181550126) (lf 747687705076613156) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 702640716170477700) (lf 12886007872) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8781505959783715651750) (lf 136352864600136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712329) (lf 7010456383720266088468) (lf 1712329) (lf 1712329)) (node (lf 17114783975) (lf 891817192172601406) (lf 17114783975) (lf 17114783975))) (node (node (lf 116558702747780) (lf 1026937272601968724) (lf 116558702747780) (lf 116558702747780)) (node (lf 11585104751532957909018) (lf 9371972912422530613306) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 999920078253867210) (lf 999880488116797460) (lf 999920078253867210) (lf 999920078253867210)) (lf 3293455)) (node (node (lf 2080595991) (lf 1116987273641295912) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 9150621013826612281444) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 6051252716781923729434) (lf 57731139018789) (lf 57731139018789)) (lf 3162439))) (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 12550758563) (lf 981879282807177260) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 7010456379322219577356) (lf 1663051) (lf 1663051)) (node (lf 16040730801) (lf 7305793448880598712356) (lf 16040730801) (lf 16040730801))) (node (node (lf 1695883) (lf 15301927012) (lf 1695883) (lf 1695883)) (node (lf 11879686289) (lf 15301640278) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726246480931749908) (lf 6493992585651732906004) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007725) (lf 7674755366246876266558) (lf 1007725) (lf 1007725))) (node (node (lf 729109) (lf 94568469331996) (lf 729109) (lf 729109)) (node (lf 12953559213) (lf 8486484164185122619456) (lf 12953559213) (lf 12953559213)) (node (lf 1810645) (lf 7969732112650693017622) (lf 1810645) (lf 1810645)) (lf 3391773)) (node (node (lf 1335331) (lf 100060658843688) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 909811795379175450) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273252903) (lf 909828290133966874) (lf 57731273252903) (lf 57731273252903)) (lf 3211601))) (node (node (node (lf 10000375941) (lf 1026906486276390940) (lf 10000375941) (lf 10000375941)) (node (lf 103915460059301) (lf 12214435894) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939107644646129676) (lf 7453277316283856453644) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 111830139851395718072385586) (lf 972878685722574886) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715085) (lf 1035927979182309430) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 8412553067204515938358) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511405016791359471638) (lf 6494019607249497178132) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140203773386943) (lf 936857581124190278) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143888236565) (lf 139648446742556) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117051) (lf 1026930672914841672) (lf 140200686117051) (lf 140200686117051)) (node (lf 14967087321) (lf 855785094336987158) (lf 14967087321) (lf 14967087321)) (lf 3260715)) (node (node (lf 1351717) (lf 1026930672914726952) (lf 1351717) (lf 1351717)) (node (lf 1026937276696404100) (lf 134703731900490) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1108012517094375590) (lf 747685506053357600) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3277151))) (node (node (node (lf 221195) (lf 11543085067) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 136351925076026) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 5903633724897170210836) (lf 16040730831) (lf 16040730831)) (node (lf 2007269) (lf 101166479114282) (lf 2007269) (lf 2007269))) (node (node (lf 10403111059) (lf 954873081494143048) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 8412697182392592056374) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354006204616) (lf 7453367392674450538516) (lf 136354006204616) (lf 136354006204616)) (lf 3383707)) (node (node (lf 103914654638229) (lf 85767678951452) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691421881) (lf 125351037157452) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913040483) (lf 8191237156723686408214) (lf 6913040483) (lf 6913040483)) (lf 3391803)) (node (node (lf 10846928735012546469922) (lf 1035953265466703912) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 8486430125394151096454) (lf 134704670769240) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040681643) (lf 7969885240535582031904) (lf 16040681643) (lf 16040681643)) (lf 3244399)))) (node (node (node (node (lf 548875) (lf 3219847) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 8043618180232095678508) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 6124994649384040972300) (lf 7047094345) (lf 7047094345)) (node (lf 1958095) (lf 828759099465662500) (lf 1958095) (lf 1958095))) (node (node (lf 253969) (lf 13422362635) (lf 253969) (lf 253969)) (node (lf 35737416622121) (lf 14630469708) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167571) (lf 6051252713483388846100) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 936856486981271620) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 139646433148939) (lf 5838921751) (lf 5838921751)) (node (lf 105016045559963) (lf 900825484362317888) (lf 105016045559963) (lf 105016045559963)) (node (lf 999919527894007962) (lf 7231817313704694988822) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211543)) (node (node (lf 6375596055) (lf 12885426216) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 134702523580428) (lf 13624713411) (lf 13624713411)) (node (lf 107598678058756990325784612) (lf 828750302701420570) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3293511))) (node (node (node (lf 1335443) (lf 10470088732) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 8043735273822407524396) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175256455500754599946) (lf 6272613637970259607564) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15973613744) (lf 828755801064947750) (lf 15973613744) (lf 15973613744))) (node (node (lf 927837190414745734) (lf 15436177510) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3959873587) (lf 125358956118106) (lf 3959873587) (lf 3959873587)) (node (lf 119311307415701) (lf 7453223277486374420500) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007261) (lf 7969885260326791331908) (lf 2007261) (lf 2007261))) (node (node (lf 85231410240267290920763402) (lf 9150359765465805717532) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 981894675969966152) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 828753600967917590) (lf 52232909938767) (lf 52232909938767)) (lf 3227941)) (node (node (lf 3422871587) (lf 864793387331960872) (lf 3422871587) (lf 3422871587)) (node (lf 97926090784102505085681668) (lf 134702523793446) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 7969903251635556663322) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391829))) (node (node (node (lf 13221666949) (lf 1138728) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511117) (lf 125356540198966) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465223) (lf 909828289194442764) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 7453340380972290916390) (lf 2007219) (lf 2007219))) (node (node (lf 14027071633) (lf 900822189115768890) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957911) (lf 900819986133090358) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401685) (lf 792714905257377812) (lf 5973401685) (lf 5973401685)) (node (lf 140203706269886) (lf 7969930299621600002122) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 18143888187405) (lf 8412553052910864777244) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866543) (lf 8412697192288196706376) (lf 140200551866543) (lf 140200551866543)) (node (lf 14967054497) (lf 936849887629803542) (lf 14967054497) (lf 14967054497)) (lf 3457325)) (node (node (lf 10773096719422698307588) (lf 116553870311464) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 47834058006599) (lf 12349038696) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273498697) (lf 855785095008075808) (lf 57731273498697) (lf 57731273498697)) (lf 3309923))) (node (node (node (lf 1269899) (lf 900814488306286603) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 116561118134336) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 6493929535256949604372) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 7674755355251759988778) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 1026930672914726923) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 7379562422871689527354) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 7674737328758622568468) (lf 52232909840411) (lf 52232909840411)) (lf 3293449)) (node (node (lf 103914386137229) (lf 8043735265026314502172) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691389089) (lf 1117018059967332428) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876195) (lf 7969885235038023893014) (lf 1876195) (lf 1876195)) (lf 3211583)) (node (node (lf 10847144912193109418018) (lf 1144040757645852712) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1646665) (lf 6051198665889813790732) (lf 1646665) (lf 1646665)) (node (lf 15973564586) (lf 7969903254934091546656) (lf 15973564586) (lf 15973564586)) (lf 3342703)))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (node (lf 10994466657705893576714) (lf 9150449846254446313516) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119310502125765) (lf 7231799293808627335180) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911023) (lf 7969786163542802956324) (lf 16040911023) (lf 16040911023))) (node (node (lf 647199) (lf 14228185172) (lf 647199) (lf 647199)) (node (lf 91880723694654925561987088) (lf 17046683724) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916739) (lf 828750302298767380) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988130267224) (lf 936859785516154954) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10134634630) (lf 10469310492) (lf 10134634630) (lf 10134634630)) (node (lf 855787295844221098) (lf 9150485886046581620800) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6241869853) (lf 7305631311597431685142) (lf 6241869853) (lf 6241869853)) (lf 3326231)) (node (node (lf 4362346527) (lf 704552) (lf 4362346527) (lf 4362346527)) (node (lf 14161600707) (lf 1103492969312894996) (lf 14161600707) (lf 14161600707)) (node (lf 134155788370084) (lf 6272631660065350516762) (lf 134155788370084) (lf 134155788370084)) (lf 3195211))) (node (node (node (lf 1089541) (lf 837755296490422283) (lf 1089541) (lf 1089541)) (node (lf 59926672416781) (lf 1116987273641639980) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388921925) (lf 7305631306099873546252) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 7453277330577507614758) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 17046683659) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 126459138850916) (lf 12282388643) (lf 12282388643)) (node (lf 9003002017000365523092) (lf 738671709728833556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089087) (lf 8191291225207982391364) (lf 2089087) (lf 2089087))) (node (node (lf 102814874558611) (lf 109961632350236) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823350956063) (lf 1144024264971223112) (lf 69823350956063) (lf 69823350956063)) (node (lf 12913288357382577569822) (lf 7453232285785140805654) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3260711)) (node (node (lf 11476967587) (lf 900825483422728232) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853765) (lf 134702523826218) (lf 117111478853765) (lf 117111478853765)) (node (lf 127008828350631) (lf 6125057710773940551712) (lf 127008828350631) (lf 127008828350631)) (lf 3359063))) (node (node (node (lf 1630343) (lf 109960223064104) (lf 1630343) (lf 1630343)) (node (lf 846773498580123788) (lf 105565599039546) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6375989323) (lf 8191210129628363997196) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 7674755353052736733222) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 102263910137914) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 8412616117599299239990) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865737) (lf 909828289731313684) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 972891875701358672) (lf 3227907) (lf 3227907))) (node (node (lf 10478164982626875817996) (lf 7822320292945868685340) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1144019871287689390) (lf 9150611991234194735176) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 14832771233) (lf 7305766419586253045782) (lf 14832771233) (lf 14832771233)) (lf 3244337)) (node (node (lf 125355869642914) (lf 139646433067048) (lf 125355869642914) (lf 125355869642914)) (node (lf 12027664488512367419458) (lf 1103500669115629636) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 57731273269289) (lf 7453340377673756033056) (lf 57731273269289) (lf 57731273269289)) (lf 3457381))) (node (node (node (lf 42334217805837) (lf 1026915279751708683) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 126456722931776) (lf 12819243183) (lf 12819243183)) (node (lf 44535523156041) (lf 7305586274501646270484) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523800663) (lf 909828291610361904) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182981046450943836164) (lf 1117002668079775816) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136352328261814) (lf 8043681238323460374586) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584816600607743361050) (lf 7674755343157132083220) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244301)) (node (node (lf 8117414157133615939732) (lf 9371981903129110954012) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557105825) (lf 9150611997831264501844) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007363) (lf 7969903249436533407766) (lf 15504007363) (lf 15504007363)) (lf 3350935)) (node (node (lf 1035923583015338118) (lf 109962706092076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528773) (lf 828743704692031500) (lf 4899528773) (lf 4899528773)) (node (lf 7315693613) (lf 972865487422292000) (lf 7315693613) (lf 7315693613)) (lf 3424627)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 11611234467) (lf 8486403088396713525292) (lf 11611234467) (lf 11611234467)) (node (lf 114362699792580) (lf 6051225687487578062860) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040911055) (lf 909828290805055524) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187975) (lf 704523) (lf 1187975) (lf 1187975)) (node (lf 11879702701) (lf 126458065109076) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 7969714097152671875092) (lf 1744981) (lf 1744981)) (node (lf 136905573990584) (lf 972891881070067792) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 270359) (lf 1026906483658653724) (lf 270359) (lf 270359)) (node (lf 855786745484361882) (lf 1116998268757835840) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12839352759550854397980) (lf 6125057705276382412822) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 3277083)) (node (node (lf 10805813393) (lf 16643981352) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 909809596355919894) (lf 1613893) (lf 1613893)) (node (lf 57731273482279) (lf 7453232287984164061210) (lf 57731273482279) (lf 57731273482279)) (lf 3457357))) (node (node (node (lf 565253) (lf 85771235721244) (lf 565253) (lf 565253)) (node (lf 11068532857727317475340) (lf 9371972904725949218860) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388872717) (lf 7453223273088327909388) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007667) (lf 882806693175001126) (lf 1007667) (lf 1007667))) (node (node (lf 663569) (lf 954863185889493046) (lf 663569) (lf 663569)) (node (lf 1499191) (lf 139653412798566) (lf 1499191) (lf 1499191)) (node (lf 52232641470535) (lf 7010510426915794632724) (lf 52232641470535) (lf 52232641470535)) (node (lf 14093884496544902398014) (lf 7674755370644922777670) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 981870491076804746) (lf 119857237147676) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 96114251527134608588390430) (lf 8486457146985404858440) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 17114587355) (lf 6494019608349008805910) (lf 17114587355) (lf 17114587355)) (lf 3522857)) (node (node (lf 12013854883) (lf 109956263641128) (lf 12013854883) (lf 12013854883)) (node (lf 954873085387358340) (lf 1103496269324222506) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 135805189808295) (lf 738678306798600224) (lf 135805189808295) (lf 135805189808295)) (lf 3539291))) (node (node (node (lf 598057) (lf 136348502523944) (lf 598057) (lf 598057)) (node (lf 3288719403) (lf 12482953274) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 8191264172823892541452) (lf 7449862223) (lf 7449862223)) (node (lf 991349) (lf 8191291208715307974694) (lf 991349) (lf 991349))) (node (node (lf 10134659219) (lf 900825487650652224) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 1026920777310109750) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368585) (lf 101165002719252) (lf 14564368585) (lf 14564368585)) (lf 3350935)) (node (node (lf 121506840682651) (lf 8486403079600620503068) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738356162593) (lf 1026937269984591948) (lf 35738356162593) (lf 35738356162593)) (node (lf 122060556337312) (lf 7305793441184017317910) (lf 122060556337312) (lf 122060556337312)) (lf 3424567)) (node (node (lf 125355869642884) (lf 125351037157416) (lf 125355869642884) (lf 125355869642884)) (node (lf 127007083520195) (lf 1103496271471706186) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500509225) (lf 8191237162221244547104) (lf 66527500509225) (lf 66527500509225)) (lf 3457383))) (node (node (node (lf 95117487743109) (lf 12214951990) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040452267) (lf 13422477384) (lf 16040452267) (lf 16040452267)) (node (lf 1513254010252492816) (lf 6051225691885624573972) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7986667575) (lf 7969903263730184568880) (lf 7986667575) (lf 7986667575))) (node (node (lf 954848892909928580) (lf 119856096297036) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 1026922976333365306) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 7969930269934786052116) (lf 121510733373595) (lf 121510733373595)) (lf 3162383)) (node (node (lf 2214846491) (lf 94563100622888) (lf 2214846491) (lf 2214846491)) (node (lf 869299194305052832) (lf 1035953265466703958) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 59930430972003) (lf 7969930271034297679894) (lf 59930430972003) (lf 59930430972003)) (lf 3473729)) (node (node (lf 26940786663461) (lf 119858310889516) (lf 26940786663461) (lf 26940786663461)) (node (lf 5973286983) (lf 7453151215494289850380) (lf 5973286983) (lf 5973286983)) (node (lf 69826438291503) (lf 7010510435711887654948) (lf 69826438291503) (lf 69826438291503)) (lf 3375481))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 548869) (lf 548869)) (node (lf 3288670245) (lf 8412535047308448284716) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 8781316788803793485836) (lf 5973286981) (lf 5973286981)) (node (lf 13503584176538181550126) (lf 6494019616045590200356) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 774698310208405636) (lf 12885426187) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 139651399532616) (lf 1450033) (lf 1450033)) (node (lf 14027399313) (lf 7305604288900155785236) (lf 14027399313) (lf 14027399313)) (node (lf 17114783927) (lf 909831590682116158) (lf 17114783927) (lf 17114783927))) (node (node (lf 3691175955) (lf 1144030862913814612) (lf 3691175955) (lf 3691175955)) (node (lf 11585104751532957843482) (lf 9372062984415078187066) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 999920078253867162) (lf 5903651740395191353366) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326223)) (node (node (lf 4228112411) (lf 1144008871808172072) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 9371981942711529554020) (lf 5033730115) (lf 5033730115)) (node (lf 59930162274341) (lf 6125039693076896153626) (lf 59930162274341) (lf 59930162274341)) (lf 3211591))) (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 1116987273641558060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99739700883462732043010058) (lf 7305604284502109274124) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1949904) (lf 882795693897973796) (lf 1949904) (lf 1949904))) (node (node (lf 1433735) (lf 15301640203) (lf 1433735) (lf 1433735)) (node (lf 12953460881) (lf 15435874390) (lf 12953460881) (lf 12953460881)) (node (lf 102762974726248130400518164) (lf 828752501322055700) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1007709) (lf 7969903271426765963326) (lf 1007709) (lf 1007709))) (node (node (lf 729121) (lf 7379472334386467536924) (lf 729121) (lf 729121)) (node (lf 12953559197) (lf 8486529200181396406336) (lf 12953559197) (lf 12953559197)) (node (lf 1810589) (lf 8191093041535610290198) (lf 1810589) (lf 1810589)) (lf 3440925)) (node (node (lf 2617548835) (lf 100061329932328) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 134702523744288) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808365607) (lf 999900282681540634) (lf 61029808365607) (lf 61029808365607)) (lf 3244369))) (node (node (node (lf 11074117765) (lf 1035913685531148316) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 116560447045686) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114897932) (lf 855785093665898508) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023669) (lf 999900283486847014) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 1144014369970962486) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503480342) (lf 7379562420672666271798) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777753) (lf 7453250299084138692628) (lf 1777753) (lf 1777753)) (node (lf 140204243271902) (lf 8191327255104513048646) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 18143888236557) (lf 7379517370382741323804) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117047) (lf 1035937872303800392) (lf 140200686117047) (lf 140200686117047)) (node (lf 14967087313) (lf 882806692101259286) (lf 14967087313) (lf 14967087313)) (lf 3309867)) (node (node (lf 55528357404707) (lf 1035937872303685672) (lf 55528357404707) (lf 55528357404707)) (node (lf 1630279) (lf 134704134553680) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 7453250305681208459296) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3318163))) (node (node (node (lf 352267) (lf 11543863340) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 139650460008506) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 6051207677487115059220) (lf 13893198023) (lf 13893198023)) (node (lf 2007253) (lf 7453340383171314171946) (lf 2007253) (lf 2007253))) (node (node (lf 12013723795) (lf 109960223178824) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 9371927874227233570870) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 7674728321559367811092) (lf 1794139) (lf 1794139)) (lf 3178761)) (node (node (lf 121506840682645) (lf 981870486714155036) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691421873) (lf 139646433149004) (lf 106115691421873) (lf 106115691421873)) (node (lf 6778806307) (lf 882787997316579350) (lf 6778806307) (lf 6778806307)) (lf 3440955)) (node (node (lf 10847144907794660253730) (lf 1117018059967332392) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1035937878814244998) (lf 5534689831825006821388) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15235375275) (lf 8191246169420499304480) (lf 15235375275) (lf 15235375275)) (lf 3260783)))) (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (node (lf 10920940892388331929636) (lf 8412553061706957799468) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7047159881) (lf 6272568601973985820684) (lf 7047159881) (lf 7047159881)) (node (lf 1958063) (lf 7010555471708161441828) (lf 1958063) (lf 1958063))) (node (node (lf 647185) (lf 13422911560) (lf 647185) (lf 647185)) (node (lf 35737416605737) (lf 15301640268) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 6125039689778361270292) (lf 6107603027) (lf 6107603027)) (node (lf 13872496543863466164312) (lf 972885284000301124) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 47832446984211) (lf 1144034160575987723) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015911276715) (lf 8043681241621995257920) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810525) (lf 7453178242589612261398) (lf 1810525) (lf 1810525)) (lf 3227927)) (node (node (lf 6375858207) (lf 13422362664) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 1103464382010146836) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 7010483408616565243930) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342663))) (node (node (node (lf 1597587) (lf 10469212171) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 8412670155297269645356) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698537163) (lf 6493974566855176880140) (lf 14698537163) (lf 14698537163)) (node (lf 1704112) (lf 7453250308979743342630) (lf 1704112) (lf 1704112))) (node (node (lf 1187857) (lf 16644104312) (lf 1187857) (lf 1187857)) (node (lf 3959840803) (lf 126458467762266) (lf 3959840803) (lf 3959840803)) (node (lf 121510330671253) (lf 7674584206371291693076) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007229) (lf 8191246189211708604484) (lf 2007229) (lf 2007229))) (node (node (lf 85232590831888008332066826) (lf 100066027552796) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 1026930672914759752) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451415) (lf 7010510428015306260502) (lf 69825364451415) (lf 69825364451415)) (lf 3162407)) (node (node (lf 6644097059) (lf 900822184887795752) (lf 6644097059) (lf 6644097059)) (node (lf 125907571876035) (lf 1103492970520854566) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214755541699262988326) (lf 8191264180520473935898) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3424597))) (node (node (node (lf 13221798021) (lf 100059182333963) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 126456051843126) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 972878683977744396) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 855775195645329446) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 900822184887795723) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 7822320307239519846454) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882121) (lf 855785094202769428) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162371) (lf 8191291228506517274698) (lf 3162371) (lf 3162371))) (node (node (lf 51129505521677) (lf 7379562406379015110684) (lf 51129505521677) (lf 51129505521677)) (node (lf 140200551833775) (lf 8486484168583169130568) (lf 140200551833775) (lf 140200551833775)) (node (lf 14966988961) (lf 972878684648833046) (lf 14966988961) (lf 14966988961)) (lf 3522861)) (node (node (lf 125905692565667) (lf 125351037075496) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630151028807) (lf 1103492972131467326) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273498665) (lf 909828290536620064) (lf 57731273498665) (lf 57731273498665)) (lf 3375461))) (node (node (node (lf 1400971) (lf 954857688331354156) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 12885606464) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 828744804740546580) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 7969903260431649685546) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 1026930675532202056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 900822185156345914) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357961290) (lf 7969885233938512265236) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326217)) (node (node (lf 121506572181645) (lf 8412670146501176623132) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691323553) (lf 1144039658134208588) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789635) (lf 8191246163922941165590) (lf 15369789635) (lf 15369789635)) (lf 3244351)) (node (node (lf 127005875298467) (lf 100067101294636) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453701) (lf 6124985642184786214924) (lf 44535120453701) (lf 44535120453701)) (node (lf 15168258218) (lf 8191264183819008819232) (lf 15168258218) (lf 15168258218)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 1138821) (lf 1138821)) (node (lf 10994520702001000833034) (lf 900814488574951468) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 119311039013063) (lf 7453160222693544607756) (lf 119311039013063) (lf 119311039013063)) (node (lf 17114718415) (lf 792723701350400036) (lf 17114718415) (lf 17114718415))) (node (node (lf 647215) (lf 14227767307) (lf 647215) (lf 647215)) (node (lf 11215841098488869093392) (lf 14227783764) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916691) (lf 7010483405318030360596) (lf 14295916691) (lf 14295916691)) (node (lf 136905708437720) (lf 972888582535184458) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12215050374) (lf 900805692213231644) (lf 12215050374) (lf 12215050374)) (node (lf 855787295844221082) (lf 9371846814931498893376) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241820749) (lf 7453205264187376533526) (lf 6241820749) (lf 6241820749)) (lf 3162395)) (node (node (lf 4362346525) (lf 14630469672) (lf 4362346525) (lf 4362346525)) (node (lf 15235342531) (lf 134702523662358) (lf 15235342531) (lf 15235342531)) (node (lf 1099004218327990436) (lf 6493992588950267789338) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3244363))) (node (node (node (lf 106501) (lf 837755301926486044) (lf 106501) (lf 106501)) (node (lf 11068262641749675245580) (lf 1144008871808516140) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388921869) (lf 7453205258689818394636) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 7969786164642314584102) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 837769595577647158) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 136354743648356) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834291348) (lf 6272640663966070390804) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826438225983) (lf 936856481612562500) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120409073885339) (lf 10469605404) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823216705591) (lf 954873077937373256) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357382309134366) (lf 7674593214670058078230) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3309863)) (node (node (lf 12013838499) (lf 1026926274868150312) (lf 12013838499) (lf 12013838499)) (node (lf 125907571875973) (lf 909820591069544490) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941383) (lf 7231862355198526914592) (lf 135805726941383) (lf 135805726941383)) (lf 3490135))) (node (node (node (lf 139269) (lf 125351036780555) (lf 139269) (lf 139269)) (node (lf 846771849111306380) (lf 109963645616186) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731147) (lf 7969885229540465754124) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 7969903258232626429990) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 1026922976333217803) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 8486403093894271664182) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385289) (lf 936849887495585812) (lf 5973385289) (lf 5973385289)) (lf 3252619)) (node (node (lf 10478164980977407000588) (lf 900805693153017884) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1144019871287656622) (lf 9371972920119112007752) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 14564335777) (lf 7453340372176197894166) (lf 14564335777) (lf 14564335777)) (lf 3309873)) (node (node (lf 1026915284114751620) (lf 1026937269984591912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736546106405347394) (lf 134703328591940) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 66527500738633) (lf 7305793446681575456800) (lf 66527500738633) (lf 66527500738633)) (lf 3506533))) (node (node (node (lf 80999653353768227677749252) (lf 1116987274916986924) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 136352327729216) (lf 16040468655) (lf 16040468655)) (node (lf 1513254010252525640) (lf 7453160227091591118868) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 8523800631) (lf 7453340386469849055280) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108525670547) (lf 1144024265575612488) (lf 117108525670547) (lf 117108525670547)) (node (lf 16644513974) (lf 8412616119798322495546) (lf 16644513974) (lf 16644513974)) (node (lf 122610379350219) (lf 7969903248337021779988) (lf 122610379350219) (lf 122610379350219)) (lf 3260685)) (node (node (lf 8117414157133615939724) (lf 11543085096) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115288670369) (lf 9371972926716181774420) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859779) (lf 8191264178321450680342) (lf 1859779) (lf 1859779)) (lf 3375425)) (node (node (lf 1035927981061849222) (lf 11543347244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852103) (lf 7010429357724455305228) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315497005) (lf 6272640672762163413028) (lf 7315497005) (lf 7315497005)) (lf 3473779)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 12550774955) (lf 9371846803936382615596) (lf 12550774955) (lf 12550774955)) (node (lf 118760746303684) (lf 6125012663782550487052) (lf 118760746303684) (lf 118760746303684)) (node (lf 17114718415) (lf 972878685588357156) (lf 17114718415) (lf 17114718415))) (node (node (lf 1433745) (lf 1138774) (lf 1433745) (lf 1433745)) (node (lf 12953460911) (lf 136353669906516) (lf 12953460911) (lf 12953460911)) (node (lf 48933972254741) (lf 720657311219318804) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040507) (lf 114361558171728) (lf 1040507) (lf 1040507))) (node (node (lf 5972959255) (lf 1035913683047612444) (lf 5972959255) (lf 5972959255)) (node (lf 12953559227) (lf 954868679890862144) (lf 12953559227) (lf 12953559227)) (node (lf 1810651) (lf 6272631657866327261206) (lf 1810651) (lf 1810651)) (lf 3293467)) (node (node (lf 12953329821) (lf 17046683688) (lf 12953329821) (lf 12953329821)) (node (lf 55530236715075) (lf 134702523695130) (lf 55530236715075) (lf 55530236715075)) (node (lf 61029942616135) (lf 828755800259641370) (lf 61029942616135) (lf 61029942616135)) (lf 3490125))) (node (node (node (lf 1409392645) (lf 954848892238331932) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786243596) (lf 102266795671606) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 51132727140365) (lf 828753600296828940) (lf 51132727140365) (lf 51132727140365)) (node (lf 811091) (lf 891813892429758502) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 100064886964278) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 139654620758136) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 7453232284685629177876) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204310388959) (lf 8191264204709729747014) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 981886983818403978) (lf 125354795368476) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 96114251522628260181950494) (lf 9150539933640156676168) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17114587343) (lf 7453250300183650320406) (lf 17114587343) (lf 17114587343)) (lf 3162411)) (node (node (lf 15235080355) (lf 954873077803057192) (lf 15235080355) (lf 15235080355)) (node (lf 1026930679425286276) (lf 1103492971191943216) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108016365720846534) (lf 6494001599448057430048) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3277149))) (node (node (node (lf 1188989886728896516) (lf 139647037456424) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 3288719399) (lf 119859250413626) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 909804097522712588) (lf 14027448523) (lf 14027448523)) (node (lf 958565) (lf 972868785957175334) (lf 958565) (lf 958565))) (node (node (lf 10403094675) (lf 900825487919087680) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 1144014369366573110) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 7453340371076686266388) (lf 16711885013) (lf 16711885013)) (lf 3449251)) (node (node (lf 103914386186389) (lf 9150485866255372320796) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028272) (lf 1035944469373550668) (lf 175926223028272) (lf 175926223028272)) (node (lf 122060287901856) (lf 7453367393773962166294) (lf 122060287901856) (lf 122060287901856)) (lf 3473719)) (node (node (lf 1368103) (lf 139646433148968) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 1103500669518282826) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282128667113555558440) (lf 882793494874718240) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3309929))) (node (node (node (lf 95118293082253) (lf 12483354682) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 119860189937736) (lf 12819226791) (lf 12819226791)) (node (lf 14027448521) (lf 6125012668180596998164) (lf 14027448521) (lf 14027448521)) (node (lf 17114800375) (lf 8191264192615101841456) (lf 17114800375) (lf 17114800375))) (node (node (lf 116558702747794) (lf 125353654517836) (lf 116558702747794) (lf 116558702747794)) (node (lf 34638576115755) (lf 8412670162993851039802) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245066955) (lf 936830093333495828) (lf 122610245066955) (lf 122610245066955)) (lf 3211535)) (node (node (lf 2214846487) (lf 954857684640038952) (lf 2214846487) (lf 2214846487)) (node (lf 869299194036617376) (lf 1144040757645852758) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57731139264581) (lf 936831192845123606) (lf 57731139264581) (lf 57731139264581)) (lf 3522881)) (node (node (lf 2751782949) (lf 125355869110316) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 7674512144379207122956) (lf 7047028807) (lf 7047028807)) (node (lf 1648386740300070958) (lf 7305658340891777351716) (lf 1648386740300070958) (lf 1648386740300070958)) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p28132 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17ba838c6b10bde0c6432a850d15862b2c1988ae6a0df3904836c2bf1a951e663ba87988e2f202c38b506b805e0f0a834c06d20b5419e02982d50225419605085429f5b0fe47d64f8b9f160862831c3ed08f94186061844f01311c0e3818098a0bf0ddc178505d819e1184056505b819e416623180ac96c712fc5b1505780ce3e7282ac7850dcd1e1e38c8786a0a7050c0d1505182860212827c38908591cbe3978098a09b09947be504b819e411a824c7870f2b20343ca504780de09c40565045818e02b2821c0990dfa202c373805f000a0772820c2a5015940fe1bb81a2a07b001c1ea503b80a609cc0565039880a11e281ac18700ca40d281bc4710a8540d606c9033857e3e72818c57b03ad40be01b807aa05b3efc3a150238176114c811502b88960e241fd83d6a05302ec22c85a520451c0604c8701204f3efc02f47078e0e0262812c6b7067d408e10683ff0dad408637e809883bb07740f35011a02202623f9c8130fe619124d0c3311341407e1c584ad0779407602580faa0370a8c1be501986020ce280bc045010940561ae82988e5f1cbc0f550138d6e0cf2808c7030ee31fa43b8500f81321bf44058751053140363e38746a00b061c0329004822b014406e8114a01706d412a500981ba3dfa803c05102291e3e3ba878ea00b0ce4096877320071f1c38f5001836a074a7ffc6ff01313e3618080991f1a04b2783c09908fa3c1c37e4ffd84ee189a7fdcfdf06c53e560d98f949ff301440894ff78d1a0bea109c30104253dd60298f749feb09d41aa420f9fae083c39d88049faf19747eb4ff3851e0d8a7f8c33106bd3fbe0c6818b1ec20c147f6c8210ecb204c3b24feb8fd21d127f4c4c70ab53f9e3d487750df53f963a387c70df13f8e063824b05513f8603580c704963eca7efc8010ef53f7613981f29fb71a447ecc6ab0ffe204c408473b8fde1cea7c3c0511f0d1a4e32e848f09b2144434946e18dc21eca7bac2731ee93f5e33586909fab20843ddc8130f753d562fc86288ec73d543b14801900620027e9c70501313c8e2428560904b1edc3e588248f5b204c3d6473f8e7e3c8c14a4faf83563ebc7be4fd186be3d667ac87629f9f172c7794fcd855a0cdc1824fcb818a3de240ec81f103a3d827e4c46501593dfe0288f7e9f8f08547c5c0991f161d027e2c80b0e7d3f0e3fd87329f830b4408b4fbf8ff61baa08bc051022d3e7604c8f9d02213ef640f87629f4701ac04346f39f461bca7ddc7411f473e8c14b4fb9901a1bca7dbcf7b052d3bde32286ab1dee1fc235ec6e50d793ed632e86e51ec13e0e3228f830f9d3ece02380829f63019c0d58fa91f5f08547cdc7311f3320343a0472f9f361cca36ec19f07011b6e3c780990dba1c1a368c72f0e6e1b4436d86e70f1a3e623c4c70101311b5e04c86fd0e021b4436b86e70f123e667cc805e9f5b02641eb87011f571fec3c44fa98356079a7d3c389097e0f6a7d2c077052a1bcc7d1c80d0ea53e86038845f01593e7e3fd870e9f3b1c3c7cdc7fb0e011d5e36d87569f33001c1eb4f97808e074a7bcc06b02c63de2385c80b0e153e5613f8053059e07ca7c9c7e90e393e4603580849f0b3e143974f8f90161cba38cc80d0e311e1640587849f1b1c647c5c80d0dfd3e261b78354827f01b409f4f8781ba044a388c7110fd21cd27c2c80b0dcd1c2640687089f07207c3f84f818db61cda7bfc2d10225077639b80990db61c120eac1d5003607727bec1ab03c93dee04c875110161bf27bcc04501053dde04f83589eeb06cc0f94f73895a04027b8c52b0ab93dbe02a838b07cd3db600e8f6b8062074a7b4c6bb0dcb2074372880f901e1aaa0a0c06d02813d9e23685429dd719ac77547618c221b22371c6e30ec13d960de81bf0cb51a5e33184e10d2d1a4e25187b30d261b8637088069ec7199c3594f618cd63d3a7a0cf410ec51b7e40086df0ef60d7a7afc28706bd3d76341866305de1a6a7adcf1500653d6637287769eaf19dc35e4f558dca1ddc1b04f5386c20b147a8c7770eb3207c3ac4f4f8d3e1af27a6c65d0d253d2e08682c48feb1fd43224f498e4e1ebe40187ae8f731ee440f87229e8f19fc3644f458f563d0e40f87b89e83207c3fe4f3f81960aa279ec6630d2d3cee0cf85609e731b7c3ae82c49e6f1eac3dac81f0f693cd61be8f33854e0a7c0564f31864e1aca797c27b044d164e33285929e5b1984264848d09413cae00c802f07793ca60db81b506353c9e0da8245044d3c161c98f049e4b03ec01681d89e47202c3a84f2186420c6a78fc3250d650f8e02a83e29e3b1e2c78dc7e90e213c6605280a900653c5e35587d31006205278ac1b70372196a789c05508ce0f8a788c0550d2e1a041f54f0f8c4e18bc13b8f0d88e202b234ec4e30d393c2e331869c9e13198c33f869a9e0f202c3d14f0580e2119c2194f038aaa1aca77fc071071a3bfa780c46100aa104c1c583e49dff117c2194efd8d560d7c40888130ef13bee19486b29df313bc35587b91def207c4074ef58376089a779c65d0d22162c778c7ff0fa3204c3e84eef8d561d343f788169ddb16ec76d4eeb8d221aec774c7fd1dcf207c40e4ee58cba19bc26986929dc703b409e4ee18cba19c43494edf892a125c0194edd8d460ab419783029db706ec13c81fa9db3078c107468f8cba1a3a76bc3d10821) (q (ReplayFast.packedGroup 6 0x10b2348c65d0d211ae634f86b886071a8c18144f58d4213d2278c6a109e10c263518308860f1a8c18343058d460c1234ac65d0d29128633084a08d771a7c35d421780ce085a2c8c65f0b21162632f85888b17197c2c547e390061fd23aec8030eb91f4e40187d28fc3204c3fb479b90261e6a3a5c8130e951c9640987248dab1fec36a472d8ff61cb23e5c80b20411b3e40586ce8f03202c3f1477f8f021dfa3b5c7810ed51d3e3c0874e8e7b1e0439e472b8f021caa3dbc7cb0f6d1ece3e587b28f3f1f2c3cf47938f961e4a394c7cb0e511f763f787dc8f3b1fbc3ce47918fde1e423eac7ef0fa91b6640f86d88fb7207c3ed47758eea1fb23e4c7750fc11f1e3ba87c88f531dd43d445698f8e15a23f4c7c70fd51f7e3e387de8a3b1fa428e47c58fd21f12369c80d0da51e0e40687828d57206c35547f990321aaa3fbc8110d551fc640b86aa8f9b205435546458ff219123dfc7f70c891b663f886448ad31f342b4451d8f7e1472009c6d900251b5636a80128da71b4c00946cf8d9e004a7bcc301030e099c19c4f2f80a63f72793c6810d2d3c4e0378f2e9deb01bc793443380e210ca045c06b0115165633285949ddb014c77641f380a607ca0fdc05303f507de02981f683eb014c0fa41f980a607e2113c06f044d3b8e0378ef48967199c25943e580aa0f92041c06b0105022603580888b3319942cc45978cca165a25bc667096d12c633384b0896b199c25a46998cc61a6234dc6630d353b6e0368ee2827b01b409e413b80da04ea1f3c05507cd0fa602a83e89d531a0479e4db187263c4a565c0531db526a61418fc88e7f1cfc10a48c78452074a3b9c067188232fc11680d70296085c7f5812c82270144089801901a605ca3a6c57700651d1e3f7874c8e830c941284173818a01ac82886fe8133045c04c417182e61ac40b84737840636c2399c0d301ba1bfc3998147028a2ff2399cc370296326a387c067060208643a387c70df21bfc0018076852b08543a08747101a1f1c3a986f9052a01dc1ad90528dff019c0c383010e6e04b21e9c1fd052d02661e980991c9a39dc6d48e671aae097c03281ab030a0474090811b1baa3a9c66f80c50dfd021603580c50109021e0358229010d1bfe7bc854d04523aa410a8741101a1bfc83085571d491bae03289a881330f4c04c8e351c5e367469a80670602061c06c86eb025a1c3c08e8dc28e1f050c0338261018a1c744638741101a1bfc387471d80ce01ac10c8217035208a47d98e008dd70c0403382610e3a1fa43a28219042e06940d482291f2e3802286c0d9030e02ec180806704c21434099852d1cb204743b98dc28a5b14b47ce81110a621c4c801833e8a5b14bc2969011067d1436033871d0fd21d1410b811d023608a46e18fcb197d02661e9826b0a1a0afc6878d411a7e01940c3820101760c040d582190e861d043a387fb101a1f1c37587330dfe1d4c38f81e70b3602646bb8acb202a345a565c187018a2b2c1ad81a315cf01940a18163025a035c63b4acb81760804135829504523f2c2a68c77158704946ba40998176026483084591ae635a47808d5f007a017c2048d788a1b09ac2868da31b42343c1008067035604747be8d930e66046c3fd8c890e863f2c11482148a1b09ac03281870a1a0c040d582190e861d043fd880d0e661db47be901915960d6c178450d80d634fc08e8dc7018a046c6638163202d0f4e57383d30a1a38d47178d9d1a6a31041308067060202ec0c38037045a085c3a08747101a1f1c37f86f900ee051c6e1870f118f39643b9c54d0242395a387c26120c2395409087058aae395a286c2bf20e2343a1e9cae715862b9c2868065030e0f4c71a8e2f1a6a3104130830101b208b410b87430e821fec406870f0eda044419f811d024214bc6e186fd9cae153472c43d3830e019413586fd1cc23504622830103560364058803704321d0c3a087fb101a1b5439986ff002607b404c838307a6166c2248e7907d701541f546fd84d6019437e8301035608643a187fb0e6608047be46fd9a7e310c08e80bb1b8e048473787050a9a398c01b8e710dfa1b2c33f82f48dfb02ec7cd818704d608040908e6f023a371c03288c70aae39b4830844f0dfa40d4397880b097e166c3738e6b00be0fb420283e7071639a2382c35b0e0a1534738470581b209ac0c380651f360cf43b787730ff61f1c3878705022214b404c4f9b84d614c4297903495cf393473b8da91cce314c12f80650356080405d822d1f760852286d0750a1a2b0e6ce8da318523684135820100c608b47d7450da0ea01940c39073030e0194135850d1cc2350418081ab01b226a609987379fd60862286c73706b608045738f9b023a371c090811b1cde153466389a90a1a142424d849302ce03fa39bcac30e6e08045738f9b023a41e239bc35d04023e6c06c873720f3371c090854d1cdd1cde135818700ca0c0439b4f9b84d6019469f8c1706023df41168f9b042d2b0e56190778c161b3283ad0751b3a0afc687507580ca061c83890739c6a38bc69a8c4104c20c0406c822d0266085c7f5cfeb0e3941c6032826b057e350469f8c17040202ec18081ab045a3eec10c50038f8e1dca573c26b030e40645738f7c8e6f3df409990030e6d2b9e39987fb0edd2b2e1008e74958741c42848acb15ce0cc4561831d0cae) (ReplayFast.packedGroup 6 0x113c1e682291bde150c2d184e71f993f768048d1701b206140d5825d00ce1fac11485a302863f7410c82fd06b20d441ad83cd201d3f763a28f991f263ffc096844f08a20bf46f78df30d8a0d627ddc0f5013207f47da8fbb19353f360a1812e9f770114043c0bb010e1faa7dac11b1a2e3f046e74de1870a37827d9c59b07d53ec60b6816f0d6538760968feb04312f160238f90972b37ac1e6c451089e37cc3628dee81eb07f404c8b9501762f1407a83cd1c393ebe78a81da972b03141b681a30a4e058c0b48fc1172a046c7d3cb9b0d653e96237838b07c90bd633182f4972b2e543594f979f2e1d0a7cdc2bd05e13df61c283d69eaf11841f54f2586da0bc2740c1631f2139de5e286b29cb712143174e53989a3946116876c9c170a0c700c46f015903d60d5825d045603d25ddc6c505060d5a5dbcf170b1d231e01681da8fd706ac3b6c25d01e91cd63db86448e2f011c384c0c91f2107f60fe8dc3013239040918cbf2012047469a46f381923e8a2d1c0450115010602081a90a1b01dc7f28214846b0b4417841fd813208d40fe820d1cb507f60fe8cbf023639047e08d3483fb390462081fd1c0202d4116825d06da402469a80370a1a028406681211cae1bcc72a8c41203a1fac01784ad09ba153472883e31cb2101421e8e53097e2caa286c037016a08b412e86f3034507f605a822d04ba07f21e7c6ab0efe0d8211ac23501320f3c720438f87220e3c32d44a983121f2a1e7c2d10e3a34d408d8cbe879b0214175c16902d61aca042c047010908d611a871d197d08d608d81171a69085e12e822b03fb06a407acfbb0429026604c821701ea368c7308e770356099c18082bd1d0106be0a582ea81eb143410b809901ea3df47338e631886371c1ae8da1028e06bc70580b51772097c1008037023a048c7928d3f198e049c11482d9059a03740258e6f020212a478a865b0ada076a0d7c25f03fa02d402082331e4903d610b82010132085c7be8da10a1a310c1e68e67006e02d40c3806504be03d47c086ed1fa6017c6cc8e6f081e39ca0d6c4410f3e1fe207ac18704be0af40f281eb001e06bc0d681a71c161cd407a8115198d03d601b80b500ca2edc5dd825f079e3ffc3c48fb90e121c647df807700f204bc02f82350a2604943e687af01ea123c1d184a0879f00dc05a8bb717760f3c37386e90e2e3ee4384812f00ee01e411a8513101e03d424786d90b4639ca1e7c3cf00bd1cd60a1814b1f36331a1e6ce671a7e080415e8065030e02d412f81211cde3d5c15e80b504be061c03280d90236331c01b83cd034e382c02581211cde0694463859b006e02d415e87350de7050c37980768e6b40743f5802f1b3213742a683e71f3a39c425f8e6a879b079439a8f811e361bb47e981110892017c00983ed079a0e0c3b64f9b81ba40727bec2170356097c2868099057a3df4614822d042a1d0c1008f979f8641327bec1ab04be3df43a18fc3040207927bec219042a0c041168c528a1b085c04c82bd0a1a39dc6d18e6104ce0c040d58e8184321d0c7e181e50ee70814740450d842e02642868da10ee639766e38123198e047408a8d3e8ee7097c1008e67030e019415e871d198e035c3b981a71c16049472e8e6e9eaf36643974e5d808e031405d8d99010e3eda6ccc54d0aae39c42278e6c879f11242cd83ed079e0fa473547738e3a331c01c80bb0402097c0f287311f021bb47e9844900be1b4c1f6838307921db61f18e6a8e3b01140b180848a1b085c04c850d0e3a375408e81231aae045466f471d84021c723a9c2191f321db238ec1ab04be0af482687311f32086418086fd9b26048c08e8c89022a343a286c1ab04be0af406286fd040241343988f99042a08a4115850d1c451bf615e8201018a06ac12f904d0e623e6410c8215060208a41158d990a1b011c7d142eb81ae1bfa172c2e50ca60baa10bc099057a36747268e2f1c6a0c0413381870a1a31043b9822d016a085c3a187451f3240347cf8f930ee21d4c37c833f1ef20d746e1803700ee050c37e8d3501ba40747008207052d1bf606c81110266048429786fc8a1b367472681871c5e099c1808e3501320af42868dc306ba0ce4091876d197e3e640228219042e003c11490050286022a286cd9d030e0c0438e850d02c632fa286cd9d0602061c38e814304ce035c286812d200a1c7c147900d042d1c76062826703461c741ad87450ee20ce2286c0391b3a035c2868d350176061c133830100ca050c0b5812d0e361c7c38c8fbf20063ffc803805f067e112401780e9024a0fb435a83e30a16395c72985430aae11641fd8e5c8a5b063c296473f84ba1cfa387c2670e1d3c960318fa48d7b1a7c35e4f1180d2408a775c25f2051207e0c28fee8dff099c37f421380ce084a40dc0bd20712066227847c902f098480a481580d2413a409c4551f4d204634f8fb4901b1a7c775480b8cc63c42401c04b1e491fee02a905c8fef018c81747f584ca3ec23f7c6a31f991fb634f8f568fd7012c082469d8cc61a72279c6a109e513be35084ee8b1b197c2c6458f8cbe163a096c065025901ee031807a842b019c10a412f80ca04ba099c065026501de0318076885301a4214413180ca04c2213c069084d10ae034842a80f3018c03c44a78cc2129a252c6610949128e33084a28433019c10c442d80d2))) (q (q (ReplayFast.packedGroup 6 0x34d4675ccdf19f233ac0c384591f150bae06582770346050c2ab854f05d634d606b812518831bfc75342eb99be33ec67c818708ba3e2a020c0cb00820bac13a836f034638d4293904f179f2b9c13a806b1cf2112429f8e9904ea38ac7cd4ae7825a352a175c04103563a1c80c80411d0e05cc0d580cb0346050c73d41738356099418082190e8a1dc40c3835b06720af48368cd51ff2035c00c8172825b046c66a404181960ddc02082750346149c82780cb06ee010413a81a30a4e3f047f181691f4e061408d812119ea32b467b81ff0a9a3e6c2278cf880830ddc0658265035604b40208cdf18a6052c127822905d501061bb80cb207e050c293804102f20924175cffd055104b61bb80cb05d6006401a8047009204b47528cdf1c463a8c08d81ff080a355c02f8ff90dce0af47c7904c825b09940d58301030e08643a1874503463f0c7c981431a6a04b457380d7022607fc65642eb86ee032c13281ab18823f8c72a8bcf05d640fa72ac26503560c040c38f8b043211243a187451f863e4c69a8d9c9b8735cc2278d769b3b01ac0d180ad00a22b9a69ac11b057e32b40ff904c9883032c13b81a302d605a46208cbf979e1aca620c1871f1605cc06b8cf508a233ea61ec5290d651d4e18087531cd5010637f8c3d01ae01045fe4baf89c60bea382c7051b86048c08e8cbf022a34d2166c2cd05b20e5e1cb83950cb51c165d780871b3a02f40588e5518821c1465f8fcb049a3c0a382c1250e09367672080871b3a32fc1bb80cb175e393639b81a29b3b032c6ce80d7023604947208d351cae40fc0a185570a9a395472c8189089e3e347e08e4c9f1b019c1338f8c9f17019c13383011f1541be7c281e6a0c3011474042f586ee0bd4781505d86ea1aca089c1ab0602044c10c8f97857a3e5a829c1690d654146080852902ed413e0bc8329055140e615e8ff8a06b3e5c10c4e73840a39ca817cf8503c940a622787ca9c5707fc1028fe31c55408e01680faa0430dc4359501f857a045a80cd019189930f661e81af195940767a8835ea03306bc66a5017808a3e8a80ac61f0d8d3c367868ffea02315b42c9500f84ea0dac1688350a00b182c2f64fbb82fa061468b4e3586aa0d5c1918e349f3709940d580670f123f4c7e1900d1f753a660c48e989e1b0aa47cc8229042939fe1bb8da49cfb09dc1544e7b8dfe035c66a4e7980a202b273ac18702fa3752735c35b06ee3de415e8f8720dd39860228f909b47031c0238da29ca30d5c71ac2b30635372613a905a9b47092c7d14d418ae617ba0fec60d0159021e04381fd1ce9332602783bc988b401c01783e283fb021c0fe8e629887145c3554bbf85c60b6c32d477388da0faa39fc25f0b42180238ec2831e19143623683e8879715b42f741fd810e369472880870246047466a81151a9502661c5846d07c5021e04c808703fa38d41e5871c808308bc02043cb9cc2368c0328c45177e0db405880370a1a33248048d41030a03643b981211cfa0f2c39bc16502ce1aca1e5c1ab04ca068c2ab854d013e028473d8e7f1f8a113c373878903ba017c36a859b07da0f2c1c183e51cf1143608d8fc11a81093e01b80b10a1907f6043809903fa093c621825f1b4230a40d5822d042a1d0c7e18067017e1cdc6e4873e9887310c091811d198e402469f4c4384be06ac7358037188539ae0918bfd2012047460b4e69887a01e26e4d04d1b8f0d6c7cd4c43817e051c116850c849f07f4043824f1b4230a40d5822d016a08043b6424f83fa097c04380991ca2310c6e380b50402093c7e08d3e849f01940c2811b0242331c7378557188600dc7368d990f961b9c02f83ed080a0fec7348e6b009a407a0fec1fd1c5d021e04c8087049e1c7638e8dc89fdf11841f1471d8246047466490091a81093e7e0871d1a82046c66440878132021c1278cc7201234fc38e811d1b8d05b60b686b29f631034739424f9f82046c69f416f849e1aca07ac0c902de3e42043c1fd0402021c06280f503fa3ec404c4fe587160f8a7d8c0af1fca402408e8b9b0fd608a47d84feb87160ef27d8cfb10b45076e0ed8031077d3f96091811d1f8231da7e6c7cb0e0e1b9c3c78fe481eb03d46c9408783fa08047e681fd0132021c00c80451efe048c08e8c769fcb40f402f4fdd8cc61aca7e6c09901ea364c38e8c891f82046c6874e53897e0442728c1fd040203d2630c38b07d50a5601181d281eb07f40d580bb01ea0a547288c3698bb146c1e7429581ea07f404c8295013e033405d81ab1ca63f3405d81ab04ba0db48048e510356019c62c8c17030a048462d8fdd05fa0d541a882bd209a3e047e9844f08a2318462e4fdd80ce08647cc8fff089e153462e4fcd83563f747e68c4c9fbb06ac7e68bfd02363f0460b4fcd817639427e2c1ab1f1e3f147ddc1e504320af41e6c2fd06a10a5607a81fd01320f3405d81ab04ba0a546268fb58356019c1b69009182e06140908c5b0aae153462c8c5d089e3f4c3818f81201a1f140f28219057a043417e85370d6a0d4a630c6c518c10f3604c80f503fa06ac14a8bfd079a313408d82d1182d0f360fe81ab01320a5407a8f2518990a5605d825d00ce08b401b829481eb02ec0fe81ab04ba019c04c80f51f6a326c6e790091f76345c04f80a10192061406c8deb1fba0af482687311f021c647cc8fd3042a) (ReplayFast.packedGroup 6 0xa6e130835d0671093e33281d8849b00f405d820d0812017a0e6c5730bd105ce130835d1fa6400c19c416d8a4e05ea0b3c51f027a00647c8415b81ca04ea07ac5011db503862cf860081b7037c0ad813a810f04ec09f80ed0a09010604380411c5e397473180db06ee032c5dc8e4c81b7331c08d81251a7e39bc7398da10196153473881890aae39b405e903f0a4e3664663803900ca036c0bc8323201e399c13587cb0dce3ec402f40db819640fc5dc905280af01247d14041810e1c1402080af00b602e405e80570162036c6f58c371b9e09940d580e1008a03d45d4816d1f21044e13281ab06020afc81a40e19b26059c64d81251bda03846ea8f7f201e00640738f2106360c8c04140e181ae2ea403383010dfe08640a187431fc21cb436a8db9039a08a40418019009203846f08dd881b7036c0898173025a31320b9c1130aae33540928e968227044c6148173191204942ab8dac822709940d5811302e6093460b90091f0e314c15e830120690936090855718b505ce13281ab1f9608a412682151f2e0bd2089c1730aae044c5fe812518b5044e1328fc10226337c0928ea682e7155c56140db98b23a545ee80db1ae6046c0908cf51d9a3f2c12685530d65036e6d582651f82044c75240418082036c37e40e1882e3fe41668fee81b70104382808702e6036c070811504ca06ac0338fbb049e04746bb8d79040a11d40ee85a10791093e7dd82650356019c6f78df1040a18946f9845d0b42077211ac5790e99038608a80e1024e04742a58d7481c3345c090854b1bd9036e06d817301c2045413a826500ce3eec11a811d1ae6352c6e18d7706d61f2c7cd87a300ba206211ac27505fe373c1b58f9b040a37c2070c173022a036c13a817304ca06ac0338fbb01c23f4c80687e904320bf411a811d1a960dac1aa86b50d8a180c6bd4235835609940338fd3201a086417e87e904ea373c1b583550d6a1b143018df281c309d42248235023a352c6b98b9b0ea60dac22686c506ae38d41aa8d6905920c6c2a180e10d62142c24980fe846b11247dd82751a2e2e5406c8dcf06d60d542a182fd0469036e06d8172835f06bc22784591d7906be767844d1d7d038601780e101c60fac098c5b10b6e196a06dc1151cea09940d58067049e0c047c580db1b86036408e82bf0dd614b46f740db8356099412783010432403437c87451f2639d47c584490a5606bc14d811d032e35cc5ce8b990ea61bfc098844d04ee000c06d84e71ad2150c35f82eb018e305c3878079046210fc77c42eb80aa02b4015876107d50a6e0d58265060208643a287710892345c06c82bf0dd60cfc27386b50a85093e6ea811d1aad06be13281ab06023e2c10c84490e8a3e4c3b88f7906760afc35a8d17024e35d42a184e70a8a04cc098850b01a6050c0a3849301fa011460b417382ce0a6c0b98fc1035639d41278f8b0892033c0b3805105d6048c09281af1bda30dc2a5806b1bde02b422e82771be50bae73a824f1f1611240b38c9b024e33dc2a58ceb082e311211ac4e70dd505ce0d5826502e60a6c0b382351cea093c1758f8a85ff37ac2278dee85d711240b3805105d6048c0d78deb186e114403580c71be609dc05642eb8892059c0288cf508a233ec8038277004e4114399417385360dac0b9429b99aa048c6e7417382ce39d40b9824f99be048c6ea417386b601441808f8b043211243a287711ef20af47fc80270032034c39986ff018e050c056829b0105059e0b38d17024631da0b3c11b023a326a020c705010e01040b38c891cfe2e8c0658e4c82cf032c08d81251b4a343c6d683770aae15346d58daf02ce3f046d44167889e2e945d082650356019c0c78fd30e0640343f487c50432085417f822902ce39f46d94167831e1adc30385ab0b4e16a429a853709221cd42624041810e032c3828041049e05cc17581a302ce05942ab8e770196068c0b2816720123e9c0908bdf0d650bae0438705008205cc175824e88eb11741e4c6251af50bae06581ab0346050c0b381650aae153c1758fa71f0e0af465f862504ca06ac18081871f1608643a187451f863e4c3b881ed02620cfc29885fb1da50bae06c8121188105ce13281ab06de05ca127c0870e0a010406582eb06de068c0b381651cee0104065836f034605940b3827504ca06ac03390091f4e0614786836f04ea032c0d18e350082058c0a182650356093c1b7827504ca032c0d181670286058c0b290091f4e06140d580d91c3a0bf41a882d302422b9c3638449057a019c7da8fc5209a00dc37886e71f02004c03c805f07060f241f684751d7a18441f24ae78a9a1b1476684511da10bae17580cb0346050c0b1816702ca32fc065826503560c040c38f8b0dfe086406c87430e8a3f0c3b88ae704ee3e9c7c382bd209a093e10282a90452093c62f4ae784ca06ac3a98f87057a07b419f85fb17c21aca3a9cd7308a235ea175c265035605ce1bb87531d0d04b606590608083032c0208cf915ce04b413a836f034638d42aa854f179e05e419183510c4a0b8c363412d99f204b402080cb04ca06ac7438301030e3e2c10c84490e8a3e4c0b982eb1b3a40620b9c1ab02e6406267cc04119f2155c7e08ac39a6a046c5614d3598ee048467b4cf986ee032c0d582eb034633e42aa806b209d33e617580cb03461fec0a185570a9e)) (q (ReplayFast.packedGroup 6 0x8c44618833107a22f428c88431182147c61085090a1622fc465852b0916194432a866f0996201c40787e10f6e3b9c3ff84c10d721a3c1e3859f0bf216fc4624843917a1464461865d0d4601ac036812b0d561cac45d80751812055c08c8154907b341c460812b00d601b47398c228463399c0b7886711fe223c41e82311a0e228a118c65d014601ac037802900da145409582ad0d46367c6118d0b04621aac3b58305057e07cc6cd483d9a0e210c74a86710cba1a8c038806f107a144c3f087ff0d223a1c2ec85cb10b5223e433816f11fe30b4418807100d601bc036888f0796241447c85f500ea146c611812b120630842848e4d120d223e433816f11fe30b44188519055a19c432e86a300e201ac037806d0bda17bc2fc86550ac6142c44785f700ea308c305880f0256398c4888ee70d7530b643388ff0a3e143c15686710cba1a8c751865d02de01c4035801700de00a41e585ef0ac6075c4478075185a30ea751c07100de3a5441f8843091e17bc2b18ef6911f223c47c8ef7091e23f2322c6450f66128274cc06b004e005c036810102f13a5e28b85a69d2b01c403785f51d0f0f2c4224e7f8a520c9c7b14e7d8bf21aea42dc07100de17bc2b9885a9cf718243144e7780e201bc1e54e7380ea22ea403c65d0d46201c3fc8ee11185320e64a8c83028e2fd2612c51f1841307e035801700de00a40ec8256983b30746128301183d39be035806f04a9382626e84b09bfb0c94035806f0546095247fc32700d601b447f4df78fd23f4a684c65d066e203260fc06b00da307c6124c2d909a0724454416f82de0bda610c07100da14f42844c1d80de308460e81470296324260ecc2100d601bc5f88145185923fe293819f02ed223e038806f0bea23fa0b7ce67014601c400b806f0052198c0f9888f064e05c41bb836d10fa220c426816f03a6219c60e81c9079622a260ec06f183905be1bb832700de05ba60ecc1d1a120c046fe82011c1d34267048d1f057e37da456c48f0945223e051802903e6399c737883110fa341c441884d114604ac447810d113d223e0368d0903c601744568f27111d341e038806d0a42341a737c8991cde21f244cc83101e62262737c899106239bc4414e719ce6048415f8cc09cdf009c00b80fb1cce39bc7384e7598c62f9c0a38c649ce704846704e7180da228c44f812b021a318a33ec67d1e9539be038806d0a3e1424285852b0916365444f4e6d891a13342514e6b991e081464f4d958a3219f408684cd01e6130c79b84a282e301ac013801700da41440b84c1d80d601bc0368c1d1b2a08b46cb4d078926142a60fcc1f057e318c683814d1811399e0138ff8983f01ac0368d8718fe053460f4d89849e095a640c7f10faa1622610c06b00de01b46108d89029a3202731c911066e230217ac45305e9397600b802903b123fe1e588fe9cab1a8c3f04c3380e201bc8024c2580d601b46198c249be719c472a4c339be6325c0a58c329b1f3ce44114c25984a363a72cc6e30589395e035806d1b1a308c0a68c829cab0b147a686e38dc62022461c07100de17d44614e4d8a560cdc40848c38796230a717c671055a0cbc7a94b95972a1f32715cc290941388e305862a9c3b1f443f086390b153096642814d184937ce0a2814717ed37c613c81bb03e937ae1398dea9bdf275c4e683a5137d07060e081c30cb537b6033825d1fa537ae0d981f49bc3114c1c483db209210b2367c1a70d9d376622b83890b560f6a6eac5ab07b1373e1068e489b8709ac0c787889b73011406382431f4536ce189813a9b5f032c0564dad88de0fa26d4c2711b5136ae11490309b5309046d2c1b5044d3686628803f19b9207640e87fc9b3b34fc056806d0635366621b843517f1364e32e8fd91dc135ee600812117cd35e67ea84f09aef10cc2f84d7585e21a6a163c0cd018a2ffa160c2c10c6e0b1a6b4c40b080a358a6abc04b0201352e2dd81fa9a7f01bc13d80ac9a6b013c0194d178d12196a0d4c25d035208ac10a4d0f88b6167c1eb4cfb81ca3fe21e2c467078933e6189827b06a133ae0638fa282df094412a816b02dd337e1a082b30629335619b8ee11dd23d3a663c27506b132fe1c08dc90ac1326e2b2858a8fb71f6c3e74c5f8a4a1aca62dc525096131663418698820b037c09d40ff820a006407f4c538caa164a626c4930961311613e8ef4878b0e4c1f243bb877600741e24c41871a0ef261bcf3d0c9e1652614c7b30ff12f86290849309652f7e3d687d10b1218fc2504bdd8a2e0ea42224bcf892612d25dcc331060d2ea610f8f20974b0c8c3594ba38ada17a21bdc19f06f52e8629181370a0d2e761d9859297371ecc5ccc8071e992e563d784a295cf19ac7a64ac384f60d523c1c7830f49206607c84b48ea715c42b780328e9b124c2824745853a410239ac3210d65131628884c48e67186430b80ad0e0a12242ae472d8c3202b2387cfdf06c11c160ce80ac8dff132c2d346fd843e17aa37cc56d0b291bc67ec868e8dd7087c18a46c3854618aa2d4c60b0d91169e7ec8f4c8a6f1b0c18b453188c614b624480ac898b123c27a44758f1a3eac7c087890016079a1e4c06908ae1f2a19fc01903a50cee1c5841507c50ce60248f9085ff0c0419f42f587120ffc175c3d720aa017a07ac19d01e90b360669058859312fc4098f1d0221) (ReplayFast.packedGroup 6 0x2f6e302836b17b530d62a8902097b3046c2574b99973212bc08d805500a22f625ccc4af186a155c08d805500a22e6264fcced080a1024762429584920a5263dc09d002a3e8a61ac4af186a03c468a4b999ad610346b847b78a4e1aca260c66f09821edc5cc4c7583fe384214ac015052930d609184ae81670534059807897b71ad41ab44af98ea102463d84af193e155c67f8bdb00a2015408e8d4897b7154402a8021002a2f6c67986b31aa203ec26f8c3499ff01546f44c9f98ea10242028c7b00aa3b1263acc7b18ea015464f8ced9d5610347584c9f80aa31d463d84af00a235742ab8dd698f70ffc1fd83f518ea12bc0288eb71ace155c08e8dde98eb12bc1f68051004a005463a83bd095a0fec1ff8c7b19fe155c08e8c9e98eb015463a8ced1aca12ba63ac4af1aca01542ab805118ea047464c4ce3864604f2257c4af07da009401080150a4e14941de8ce302063412671c021002a040c02a83fd080e338a682c05519de0fd46744cf19bce34125eccd6d081e35c2257c4af17b20ffc1fe8d0297b30154677840f19e512be2578bd90a5637742ad4bd987da01543598d6f19e22f642038bd099e30fd41ff83fd1d7512be1f68cf11ac237941fd83f507fa37d42578eb90a8e3aca75ac1ab03b937d66788d611bca0ff475a8ddd07fe01446fa811d1b013b1e0108015065203ea75ac3ed07ea0ff43598d6f17a9379e1fe83ff07f63b526f2cd6100aa34146b08de700aa01442a78eb51ada04746f24ec384ca3ea275ac40f1ac2379c2a7805500a23b3a757c2111db9379e02a8ec7081e3b2a6f1c81d1fad3776010801502ca03ea6edcfc303cd35be01280150cce19941e044af804a005425783bc9ac301540288d61080a0fd46b78ec31ad6153408e8de29adf0154028854b0aae35bc08e8de69ac335846784d65895a35426b0c021002a3dcc02a80511ac20fec7578d5d0a9a375a6b0cd651d6a35842a6811d1bb535962a585571aca04746ee4d059a0a102c2068ec89a0b3b042078ec499e301546828cf119db33b42068cf299e3341402a8cf119e6103c2a58cee9a0b0fec1ff83fd1a0633fc2a58d049e1b1b643fe4d918ad6165261ac32705f5171e2b285888b87171c32785c2984f309c6c8814b1869309e0a68145184d375e08e8dd69db719943594d1580aa014468a811b1931398e3428e629da70cc47b04ed186460d52175c011000a0baa767cd71023a37a273ac3231ce9219e2fa886687030c9415183809d9b148c78f4ebf8246346a75ec68305de1a62719c48d0941347625d8d1c9bff37fc1038e329d4f08040928ca49d4b04946344d138242347264acc95023a048c6374c95992a046c6894ea383da1c440884d51804200540804cdb9aa2046c66d4e9586be3a1e3bf88269ceb148c09b81749b7f0ffc6bf48a5840a08346df4863914a218a739c5230d6539ae0298e6a999b33341028cb89ccf08040ff8e0c9cc7015402986110b8d395e2b585c489fb13f42194d898d5e3622726c5e50bce16fa14dc18105351b4636881e687e30e141f883d49bef069c6e5c26d03cd369e29484b09b3f11e46cad0270f4d351e23783e49a83372c1008dc49a231874686c5730b7d342e1c6843299bf1a1c36445018a02050263bc4ed0265311e0c7826f204931160c280d9022131060c68fd2985b140c7824c2184ca07b260ec0e91ff130660c58110982b079c488c9110e71302610a874912231dd430049099bee1802483c70f0d2924160af810492071c1446148fd863e337a47dc93f01e62a6a416c82d01e62252452c8a50392212247cccab196212ec63348db8ffe1f442c447b98f72055242dc07510b5236633f8f3c91a30c7c35948cb8c221a1436348c58cda1a3a20fc41f1eae108a461c5270ab9230634383470d9522fe335868e917b0e9c5ef48b7a02e05d2451c56d079631142f4487d8ad6164a439c5950b26013c62048718bee01d4437c7f10f3a111a434c3af076e00ca42dc1591e921292429c01920d521162fa81c9051e08fa420c33306c120fe024808a906f01c40378d409057078c72448079bfa01020b7d06f00bd0106020880711b622dc42980a3005207cc0b788691cce01ac47f883711aa01d46098c51187e174c2ee82bf11b22344623848506b21844313480782de08c645d8698808305bc733887d11fe08c4020887110b620ac038806b004e005c03684df01fa21bc24680f3021a36546318c771cea14ac27685530a1221ca020c16f11fe399c020884100e200ac00b806f079622ec422869b09be138c41f883b078204341d38d46808305bc40388ff1cce228c273812b0082216e45d869a808301b40358c2300ea009c00b84df09c603f472b85570a9a369c00b8071005601bc03683cb00820f0447d810d10b5228e0b7880711fe01c4037806d008222ec34d84df09c601c403783cb1cce01ac01580170782228c28f8551121223f40868842917701c4037864f0bdd228e733806b004e005c07e88a31212240c47e807501e604345f348a39cce028c038806d184214241ac854d1839223e28c80f31cd91d863428760846308c445948678392164242dc06b00da210c47e88e309da34442028d0c9087210c60c84351829210e21b843b1ac120f633f869890671a0434c480781460f1e01481f284631a8c0b78e6700e201b432e886711fe)))) (q (q (q (ReplayFast.packedGroup 6 0x2dc426b84cd16912c7e54384cf155528ae26c84d314552c2e58584cf163d2dc65b884d1167d44fe586810d158d21ae257886aa27b027c1ab513b8ab2158429f87049b3b120c2448d9ca27312142105137821a353a89ac33306bd449e1d49126a2672a241d28a7aa263138c791512f8d0642c2896c51315114406880880e904b19d441286b8a21f443c11f512b9d0e1aea894c6812161449e1d38b32a24b0e942ed8866a23f0ea488f5123869a186436451218a7e1b3288fc3a716591cce29387330d8d076e02781da904b2094261511d8c8613c2818c66b2061446e3a58778a233030c23d51178c22232c3148dc90c4d3ede1318fb6a22b0ea45494d798cea12442978d791e9d444e0948174a2231e4c3eb4d438236350a887c74f0fb116b60f185ac9c030154700510d874e29e2885c39707d544260228100a20f164c02781d2a20b3d3477486baa2071a143644fa98cba3ea2880cf4309e143fe00d802d02013dae7b583bca1fb19cc5a350fb85220a2c38150f98fc2208435c4f2d87463cb237fc66f0dfd43de3ce87b0a1eb14ac46550f387463412878c01b00620ef268bc6650ad6345a877d0ef0ba2174c4df50ef967a17744ec4ae18ce219b457050ed851e0d7a875c06d003e4392575c66b0ce219b457550e9a00e0b92873c6710cde29227c6c65d1f19439618b831900de0ae615c82bb0065438e036806b02f12b26338866f159143862f1865aa1bf0d143654e959d2a1aea86ec5c50b8211bc1f14bdf8d422f7a712ce25097e348a86dc5f511b5436624884eea1af031c31550d58bb2266a2d3c65d0b4d26d62eb89b48de3197437850d38cae0c52868c521092612c45f0838d009a0efa867cdb10b854336547851b127d432e2908493009e012c25a50c98cc60acc341865a8dbf1b7c34850c78bea1f827a2c51107523d12862c7e90f193bde0f985c88aff15fc77b50c38be60ea471550c18fa61dea85fc5110a2e2a325efc48f1c5528de1d48bde941328240868a36810703140414e51827a394418c44a7894e1f5a85ec4c711b13f3e2b2866d1f9d3d7e1968f5e9ffb3ff431750bb8196068a715c6611c5542e633188d0a16f19fc36350b58cf6197c2e58fdaa16717e431350b189c63cf2848c66d212142be28b8519126d42b62fc90ab850e18b2854cd910b8618b46df8f74873700c400e839aa14f01d422250a58c4e18a413980cf0551428e2428626a143146c544509f863e0acc1a08316a13b3bbc11e459780ea1fe43cf844487370e6c1c68596a1370ccc1e75099850e094284bc5cb1189425612882552127011c7c880c90c5d3bc65ec8ef1117d129e3d984a69fdb2f7c7f6503f88be40fa848c5cb0d21423e2f988daa11b0d2c34386ca985330a42534e51827a394279ccf390d95422e09e8f20a1133c5c2c5508783461572842c5dd0ba22792841c12b12b5420633a852f0d7941fe0cb9078a0fb197432f8ab681b7036c2ad507b865e4062479c4af11e5237625788dca0f30ccc80c5075805e00740804ffb9ff63d32839c2fb175541c633b83330d7541be3a2862aa0db1ecc3eb506b873641861c68592a0b3070c0da8594a0ab039409e500f8d3e403a829c7ff0d29414634085be9e8b123c2628f450941413e2eb8de2a09303cc3495045803a0762820c6470d6540fe235862aa06b0a8412c5031903a3d32813c66f155540961d38f2ca04319ac33a8aa8a0331c3c77050178cba198454f500f8fc21ffc7eb50098d3e1f847f6c7ff117d3f8e257888a9fab1ffc3474fc5895e20e27ddc4170b853ed619b87ef1f633fb435d4fa98d3e19ac2d34f8d9fb21a5242dc51910b5367e05e8d9e90e3146c4384cd58cee33527c5c1871f1935060c38f8a91b7172c46d48a5914a3502415c5d310553e9e06182988593063416442ff84ce0bfa070c45b01c1207e34f881e98ef062463b4dd588b63752734c0b71cd1382613a8dae82cf149c0b3421384ce084a40bc0bf102d20562298814901b19744064de78a4a38220dec1bd1bcd02ce01f80b29f2f03948034d4b8502352a7bfc3330fd91fde05887f699e709ec6794ee384f23b8a7b9c5ab0da13d5e283865906353d4e13e80ac9e9311b419d490f8d3e1a844874f398ca60c52370c6e11dc93cde26e85589e3b067c4614ef5836607ca767ceef04753b2e26f8ea89d93137475c4ec58392212a75fc6511e793ae62498c5a9d630d1c66f4dff8b9e07242fa8c9a9beb09cc0fc4de9805a00640ec4de7859607da175c1b303ed07a617581e89bcb195c2e24ddf8cb20ba26eec3771aa1375e06480888da30bac3684c21835630824b3c5110a32145c4b34b898a4a12ca33cc6790cde19d45c44dcb819e032c2af4dbf8d1215ac2df4d6f87520e9c4de450181da14026b5c1b503ad359628f84930a0d35861ac8357063e0c6a63acdff040231d26aec915124a072449f4d518196068c1548d498a4e3bea3c1c21f04a10fc613981f4875b100421e80b7089a0e141d683f11f561e9c23c43ad880210f402180b7099a0eb43c184789a2b3c7c0d14bd98be6162246dc66d0aca236c3484b998b56372a257c051095e2f645cc83fd07fe3602257cbd9173212bc68a83ff0aae014475f4d1597322f6402883fb1b7d3416288848f094133fe35c8ee91e9915462a886b299e70c2c77a459783a6165a676c2bd19f1) (ReplayFast.packedGroup 6 0xb5c7b251e18ada45f482d4227864e05da0e0c1c1044d477e2348d0aa3bb0e24276842ca3b714942a584b3092e401a8ecc1c11e25475e1b386b2a3ab15b431285eaa3a70efc01780faa3a3434428551cf8b4e4736338866f15a1472e09d91c9803247227d3c66f0b4d3dee156830496cf274403a898295bf098c7bd8fa69413282403a8adf021a2d9a8e4c02f077d044e5fb8be717d22fbc0898bf0a38f04645fa51c584ba0a628e1c329228547060dd827903e537de233839307d51f262d08df70e721f242ef51bf801a00440ee50c5a18a18028dec45d0c0d46ee28f853d0a0d46e614081f8a36f112c23d50dd809e43740f781d2a36b14942428f36a3673a1c83851b188d210ca3e0c533025e1c643e051af8ae6170281fd03f0c1a17a28d6c5150fc146ae32e851b201d406e192901aa353013c1c65189899646245734d8f8cee363c3f6510b837a0fac885803105ae07da8d3c06f04f202b28d2c45307120f528d1c4130131070e11381c30bd10da61b486b29ca7063472951a18ada17aa8cfc60b0c51467630585eaa33702ec02f5199865a17125d0c5730df90c5e32c83168a6f194c328813717420c8c29b519786460c5a8cac2ad0585464e1fa8eb6a323014c02886570c9e0ba28c7c2ad065e0b0a8c5c2a30c5146263ff87ad1c65171602a805300a21a242e2865705d91bae19086eaa1a71bf410f90d29f4f098c7d342ff830e0bfa0d7c52b035d1e0e19087829ce3046c7384173830205ca753c1ff1d4d431e32f90c6985319846144e1d8cbe38728c2c5130f993b5e28f8ed6a2d7013479580fca2c7124409584f0a2bb122485f5159a22e1d82796c5171e59454e0668fc88e5b068485f46178c2e1cb2896c6190d99441e29f9014a1d709dc6d750bf869202b281ac1a106f93b5e29e855c917f336408d8d4e903b207445f4b2180fe40d22e4c5eb1dc61722169c2d30cb52c6e328865301dd15be191806d00de028c71a90ea876315bc1d8859290d721ac58d8517164139a68b1859897bf14445ef4e658662295a474c4d309b623a2626c5b90cb505b6193819f02d9312e295855a8b8b1a242e24b7f8ae2073c2ca4221a2a6088233cc5710b2914b6019813521c90e6e33c8b7e844314b4263916b1cd2199462587b70736341c5f08c4d009a057c0b283b105f635942b0856d22b23b7c298822119d7183c2f54b0b9616132c26a8b0c989745ac8834b1989b243ba4d1ce2118a208bc7324987a17e44b454c486b8a22144c58c452d8a5a19948c4879186461eda296c52d20220e7455f852d22fe46146758e690a5a19943db83230ada164c34a88050f221ffc32e83b107ce261c54a85f7157a2a1c53386a30fc2312c555452da30a39a41cd86650f6e0c8c296856d14022aec532899d14ee19cc198915d0eee3b9c35d8f4f0bf214ac2f58d65042204a44d1452d8ada164c73486650f6e0c8c3358f4d10121dfc435918522d60e6c683856d07721be48aa9001085e17ac307852d2315312e76b83d1087e0bec625439b8cca1edc191856d073616528c6c993131e0e8c4c8518b8bf2183c67f87051ee146064fc851713ed45a630485eaa2b3008c029918103a645621cdd1691b520e6a8c4c56d1b2218248aa85eb1dc6433a8adc21122b52376036806f0635233619890ec90d7237425788cd10d50e36038838ca30f0cc418251858ada21cc50f51838136028c1545181813a029c1544a53865e294a8bfca870bba17444f6516d815645b28bec27104ee17aa8bdc56d1b2218246d485eaa20f19943598323220d45e61388226964b078c5924a1f8ada16548b38a1ea2ef34142509175891a2a8a8b9c6f922d245c6800916f8ada459a8b6c0a1055139a63328ba3864e1eda021c0431cd10e6e8aa8ba30735441e8b686f8836f195c0db91069747183481f8ba2a2db15b44399154867f00b419f516b8ada148c37c91692002459e0278592871b0e3401950098cba402264ed167193a047463c51698ada17ac2f7860d07370e6c2194259854609628b3c11b1a33048c68c41af88aa06ba8b2c2f70701458e1de856f0b2945861938edaa2a30e64219486b90d6454487688dca2b717e42f54ceba2a633ac8ad804703a615c42c9515f86620d828aeca0121da26728aac56d174617bc0da9154a2b733ac2cc5159895e399c42a4e598ba628726acc66b1cb22b9a670cd5919c1452634482b50cb53d661988ac0935b031c31749a3866243b47ac8306934326b44d089a29ccf45247338dfaa2af0ba4074865a99d701248a98ceb22a6455c31751558bde183c1134a1f8ada17bc8008594930f287c02e8986856b0ad48aa506180a6029c830515780921bca8a4c2072291455615b8032a2a70ca433287b6935b0ccc19b89aca2a312bc42a51058cd6441267fc66b19fd453e31a84a0a29b3c2c34182f09dbf14a476f803301ee12ca7d8c3311f620c1a6acc11b1ab1452e1988302a293399c7185147809a04028a2c75d1045233619888cca287149c7ee50e983563502830c05106aa0b927abc2fb21d12dfe3368b7e9d2f19742658e969d9b0ca42b6821f0bd63b3483081370a463d5c18c82830d8a38d2830c56d043e17ac2f7846b20c210ca766c6651d9a087c2b685ef0bd611ac0388433004a087c5b8860f01590d0e1a180aca283149c78f4b71865201fc150825489af)) (q (ReplayFast.packedGroup 6 0x2e7c22481a30a9a050c399817904862ed471a8f8b178131fe151866305f6048c2ab8ba69727198c17d8b9298d7198c15182fb024a2e4a629c46f07d530e62658b4497a73f9c23d4bd198d62f4c61c8bd707fe2f4261cc3ed18712f4e63f8c6b18a60fb4332866707762f4a63fcc7f053a007c3fd4c7f98d60fb4332866707762f5a635c66305460bec2048bca98c700c400e8d8898a710141f686650cce0eec2068bd69873199433383ba9863199c07f81a305f62e9c0918b92985709a43014c278c1246ba27cc4f91c4207fc72444f9840a082c6fd413f89f204fa5afc0f3128906de0db81d4943b082c1028db489c33334270820119852376075813a917737e470248a986663d62412c5f704791ae68be860f0c511436331850d0d66189c30688890a3e150a286cfe30c4e18347fe862f0a1a3cf445d8daf0d621582286c50d0c4e182430685f90c5e0a1c2958fe3098e22a480884df0a8a3f74617869f18561ae441088270efe23744128ebd184e28745888af706c60c8c0cb895a943b1d2c34f82870cc6295c39a832316be2c4c50e89c712ba0d8c863814f1089309e7f88a6896bf1f4433187350646309c5af8dff137e146448b4b5f9432146449348dd966e2d1433088dd16bd23962f98b2a91bb145c59548258a561ae441087d1104a239459e8b3b0e8a2372412c48d104a04345214c2f91122a1a615c67521f9309e32f90c70fc2285e2f98a1696bf2cac2f987e091bb28646ff89be91532374454450d9fc6189c304850d19e2309c46e8f0f0c5e189c304850d19e2309c1528b5e984f189c304850d184e0ffc1fd9192984f3f8c313860d0c5e33c464f88dd0e8a2d7e26f8b5f009e1be41dd4b5f87763dac37c48dd802e00ac73b84df078122a6313860d0c5e3f8c26f87451152178444c48a9943e0eea44cc873077513de27b91de9113236430590b71107152c31348478a32146c5af483b8cde3a5a251c48d0996128a41bcee11e823b72418c4dd1e4520a61d98c531bcd204e3358f68888f111c32b8fac8db713745c4401f9cee007c42685d9115102966188f7e803f007c052802b106e0faa270c205041a32e2255c22f045a3292223c31f11b90f1e32986570b7d0b4603a84468463373408e8d44828f046c667401f814601ac013801700de00a44598663003e08c4341884d040a20c461383c71cde3f7412b86991e7a07646a8817101f612ac44186db028e226465b8c8f060232f408e82d118d1051e426820504621a0c00f80a310620f1c73786990cc635440b88017004e03ec7ee8f3d005201bc035825703b212ac36d8c271cae220c0368d0709c220a40a3812b07fe23aa36dc06d1b0e048c63f44ab802e009c0b880fb0146309c038806b00c200a403681f505aa0b3c2cd8dbf10fa18942558899110620ec36d8be9191232146458c8718c6114c1c4818b04ce204a36dc83b06021b6a41dc06f1922047463546db992e047463843c7909a08c400f809b01460aa4105820d00e201ac030801700de00a403681d3078e38347098d971c2230e470381f505aa0b3c229838907fe02c42cd8d211c1e0f5c0c282670db520c6426820b041a08c4341801f0146026c00b806f005201b434c883b10620aa40e983c71b2e381c16783011c1d20c6106809b00d6009c00b806d065203ec0d18847049222244188197192630bc0a58d8a908f026c0d18889002e009c07d820b00d601b44188197185636140a58c8c907720ec42388829077028c01483c7106e07d2403c5510c5d08c6118801f05e10f1e051809b002e00a415481d31bf1007e75e8807003e029404d80a31d7a0f1c00b806f005201b418c83451ac2194c34c836b1076074c4268df9840a08341058df89e4312442784c2785662372423c06f00da0acc7904147984e051a41dc06b00de4852414c829108e175441d521586420952020c0a300820d426f2c6531bc916165f6858517f1484e28f850a9f5b01c403785ee902702dc7d6431980de01b418f83188f0f204c3c38c76a4231a143088d0ca2c314a48b042bb84ea02b209cc56d005e087c15d86fd07963c8423581390865483e10f83210f06095c906c0c71f2144ae198912b22bd445688a8a9e9fb33f64848520b833e156a7c1cf830b114816333920509b22a5a904c12b14fd481e2b28c80a40b198c5545203836a46a2675c64919d544ce332866722662a6a871c0f10d5a1abc33390e3113148068758626a3ff121c3174adf81862b7a8fec5730bd5089610f822503ad16b633d85aca3f746e46fa8628a3f339246a982bf1d1147de2b9861b0bd542661978edd06be084484c51f5865e1a8c77e51958cce0ca461e40f7868a0de2045c045006603dc04550eb88e243aa371c3370ce2174c70b86e31fad3fb61d185170be6175c7f64e3988e211a40e64e1783c64652702ce05040207fc70b4e059c0a081c71c51f3878613741df51f18cce148435951ef8a3e149c09e5169809a12c26c6c337055a0c0a0a6c57322d105160a68d8d028947b630481cc829b05340a24e859d0a169471d51eb84d607aa7b9c45b1ee547a6058805e9fa311841f44e879dba0cbc7e84c99874a2f62618ce871081308e26f8f3c828f2fec64c8147190d05166188145184536360a58d8ca3cf072455b51e5949a07244f743c7878e02b28f1c127023a353a7b2c1f903ea) (ReplayFast.packedGroup 6 0x2fcc1358bf704da301c12d8b8b209641cc1ac8f8906aa0adc5f5836b0bc6455c17191c717cd41ce1368c0708d62ff42378bfb071211c4601826517e209ac5fb809701a60bf41898be909da31dc39087990859412e136861f180d31fe1368c0708ca31fa702ce0504ca2fba816c6c121c13e56363864f0bd130c60c6818918613e2e8038be6992f060c64b4e0b8b4209b410281e70e721ea47054269805a304422880bd0b363e2c7ca8bef03762fc4033826912113e567c5802900463e54033806917e22ff413884671f93341c0564f9584da114405e81a50f123f4c7e187e903da0afc5fa8bf704ea2f6a7c5c029004606340bf818b18062fac5fb846d1c11311613684bf0b5631127c2c40d180930b65fb818b17ce061c6164f6b8402466a7acc2771f913d068338bf49e1f3e046104f07840a3012096c20504da04b275ac5730bca1702751c5e517f93a5e13182989d032f1c5fb4e6f890a157a72bc45b08a2115c5fd8bff17fa384e20b8db09c2312fc1ec4e0f801a2fc41ed859b1be138368e0806717e136be15e81f28e7f015400f80ad1a7e096c13f827517e22fbc5f981ab1b5e079c39c87750e7d382e224846117fe103405e847c9c0f16ec6294df99a0e2fca5e4c01f1bf22fdc7028bc917e137e6130826f1bf1381612e82691bf32fcc60380cf08ca40ea0f4c3ff040a16940f44dcd9816082c5f68bf505aa3dd23e4c0cb1cf110a62258387085116165f685850f9136d61f6840907ca0e2c5fc4daf803e16942d08bfb1c16301a6cac59b1b2a2ffc13c8bf104e62fcc1408c0704b637b43f486050d6e365e601854f0a962fac08f8c009b2b09e45f8806704e62fcc1408c0704b6030c22889089b17062c15f8d870f123e747e1800f03d9361e004800b1d45361612d827304ea2fbc5fb81ab057e31160f687111889355e5f382df17ed34d608e8be69a0f032c67ac11d17d5339e5fe8df717f5333e1b58bba999b04746084cbd897e304265bc785178e3bb45658bfb0b360f641ff8c04993f3f045fa4c97889e3c1a649cbff058e105c5f58c91824e3002647c6c50bca484c2a14c8d97ea3e545f64c8b803e3012644c3fb07fa2ffc2a58c00990f060413087ca990b019c13387889907023c04a844d0896113c2288bfb17fa300c60380711bee43ac16d8bf298ff097c1328bf320962fc2635c08f012a0b1c065844d0896113c2288bf317f62ff46018c0705b637da1c7c38f1a6931965fa8c6385aa2f9a618cbe7185b3e5c5f44c1d8b4a301260ac2c707f6081c01d8c0a98233fe45f34c0b817a017a604cbfd17c717945f843d3818611f2115c22b07a52f4616a8bf4979709a46044bc9a3822f1e1678bf4978736c45fd41dd8e0e07743cc8011085917fe35a861f0bfe301a5dec0671d692ed667c8be89763080c6024911818609b410083fb1ee516de4888ec28b631684101825f09ee002c60a44f784be2422096c5a102de04b21eecbff0b36097c0b7801f050e2e2c821844d08a2113c5fd8c071806015416d8beb01a21c745fb811d17ce0f746d8416f8002002c0b742db8b3611b402a85bb17de301412f8203003e185416680ad17fe10341b48bfd05b636c21b4c0690896410a16dcc0517fe10342dd8bef0406166c5c582db17ee0f745f38369057e2fe48f58f8504990f761ee801f040616c42cd805517620af48f58f8f0dce017c01a900701d2452216dcb8b0d8a1534832842309fe0da409882db022d0da62dd8bef180a015400f90eb17e6080c2d885b7171613dc61685e502260a0c362836906ae0d54159865b09fe3d9a5d8cff9183a039c0984b8d97ce0b7c7fc4ae9980a038613180c307f2113407087810f4611f21c2c5ab070a116c1ed43f587ea0fec7594a298bea17cc5144145828a320a37dc33306622b12374cee115d11abe0908125024e3192117c6af045e08ac60846af981608b4690443b924a03cc4fc424b9b32339a0dfc1bf19ea10ec5ff41bf887a10d45fe4163817a36541214103817e085a06ec031037e16541e140b18c12189a03bc66305460bec03b80dd0cce0a8c05881031726401c08d8b968207058c08140b180ee037433382a322122e9c0918b9280ef02c405e8bd1049600ec33182a5054608a417d8b8d0d5e01dc37a8fbf00be082c5e546af8cc6050c61840b197a2092c01d86630cce0a8c11482fb171a2f1c0588bcb041647a43748fb900ee050c07f8b9318fe04945e4424b97a2092c1518b8d1762092c357824118c6199472e80dd054a0a741518229176a1bec21e866317791bee05e86630cce1fdc37d82fb1aae2e4c3d4811b08f62e5c2248e7897632f4412582a317622e3633182fb17192ec65d886ae977b0bec5e14bb1806e09043248229029a17ac6f5862517622f8c5de81ab04ca081410a902d23d1040e0228102978310d412187a50f2a10a25dac6650cce2e7e02783c28d5f0a8c357424b8546092c357c66320e5090e21a91b6825b09b4102904281bb198c15182fb0486006415280dd017202c45d38e811719037601080270e8a090c06e8b970cca37a45d5803b045204b41e0c11d174d04b601780190892199433380ff025a050c5c6848300ee2f1c37d87a908fa0fb420283c11785090e151866305f62e4c6358bc918fe2f1c05e80d30042009c35686470d5e0a9414e811b02462e5c5d380e51cf2))) (q (q (ReplayFast.packedGroup 6 0x2f9c0178b8b0b7a2fdc2dd808d012a05fc0c2811317d62fa45f980eb01da03d45f7820107d607ac09882c703ba301a0f5c42b005e0fac2cd81eb0e72177e3d4847c81eb09fc07a45bb8b7a2fdc1f6805b17ce10ac0178021004e0fac2cd8d7b023a105c5f58bff180a382405e8c830b7516f61f6805b17ce10ac017802103160fac2cd8d7b023a105c5f58bff180a320c05e81130b7705f45f785b58b7618b20bec20502de1cba089c05b17ce10ac017817d04e609d41388bef17ee2fc40c5806702261e2405e8bff07c6105c6bd42978e2230820bec05b17ce00840138fc881eb009c01080ad00b62f9c0168b8b031a05fc0c28c0317d62fa407a80eb0b6a07d2073c05b17ce009c0738bf302fa2fbc14b8d0720750b66139829b805a36ba14bc0e717e605f45f7827300b62f9c0c58067085600b4224846d08de1c0c7e98c03180e1dc43f48c470d6e0af4303859b03f505f602d8be70316019c21582bf02fa1124236846f0e06300c6038771188d039e02d8be70316019c215802f052e2ff40738bef057e0b64089876f0f120a6c225845517d62ffc216c54f18050b66224846d08de37b4601842d180d039e0738be901da03ac02d8be7031600b45c585b505b202ac224846d08de07ec6f68c03180e0af4216d003188d0b665c580e717d203ac07685b508590a5e0738be901da03ac0178b8b08ce0b6414b8bee85b3119c0bec05b17ce10ac01781ab057e044c3a1821882273f0c7d98c2081cf016c5f3818b065a0844069812901ce04cc27382d902fa2fbc5d8811285b311b42338c0309da2ff20bec42b00b62f9c0c5817d1bda1fa401782d9180e10b42cd86008b0b3e7429ac2bd03ed05f6017844902fa0b662dd83ea82fb301c22b8f0517f9039e02d8be70316019c2158f930e06023c5f7817d01cd084e1268c0482fb0a046038e5700b635ea073c449005e008401380ad07d616ec603845119260f8a047c71f2006403438d8fc303560afc10981e5051e3de202dc08f00b6301c1408bef01ce09f45f8827717e6080480f904c81cf023c02d8c0705022fbc0728be905062fdc13e8bf1060206ac21585e280b7023c0738bf304e209cc5f88bef05b21cc402d859b1e0e3b0a02dc2d90e62023c0738bf304e62fbc0728be904e22fc40d5817d00ca10ac5e88fff0a6a2fec02d8b988a6b023c055842d805e0faa16cc0e517d2023c0738bf304ea2fdc1388bf1060209cc5f781ab085614d214bc5b507d5039e0738bef17ea0b5408b40e7976202ec14b8c0308ba039a096c12d18090a5e05d842b005e006401682d908a2116c5e88bff17f6166c7f791a307da2fe4602824d0b0a1bb43ab87df052e36ac2ef42d98176039e0be80e517d20194215808f015600bc16c8bfb0b56039a16cc3eb07c6166c1f6904282fb023c055809f01ca2fa42158021004e023404a818902fa061c6018beb17ee1c74704827f180e2fcc5f7820103ba2fec6448f7283bb1cfc60240e997fa166c6fb40e7a03e1cba047c08f193e2fda047c0e517d201942158187011e0894073844908de11c4235870717f6300c5fe879923b9039e047822501ca2fa40c385bd17de019407480e708562e2c16c859b02622fec60282050d7e2fc421685e518062ff422c84ed03b91afe21581ab06023b0c2f1c7310a6b3e6410c442d8bc6179432d92130d7d0b660138021015a023c11280e517d216f45f7802f05b210b43f38bfc885b00bc047853518a62fec11280e517d2019421581870b7a2fbc07380e9004e008405682d90e0e1e641c48b8b085a139c35f865b0bc61f1235fc6bf0a8514d6047822501ca2fa4032842b030e16f45f7802f004e008405682d90e0e1e646018ac317fa13b421683890a692b0e5f487e78bca1f168748bf08a6b314c5fd42d998a62fec226848917fd08960108027015e02f4056846517fd023e0728be9030e16f45f7842b0042009c6038225015e02f40568bff08c2118c5fd8c030b561adc04787e72379023e05e8bff08c6300c22f8bfd09da023c3e28534844b301c56180e517d2019421581870b7a2fbc5e88fd30fd2089460182d90ee7168460242d98d6e10ac8de422597a200bc3b98bfb17ea045c2de8bef0b5603945f480650856061c7e98f8101d2039c00c8b8b057a0b6461081ed0e5e196c5f881a717622fb45f9856d044a36a25e8c45b08ae339a561cac30d12045a561c0e901ce2e2c2b9865a8b7b2f4464745b58b6a16f432d442b84b600b42158ac303e532461638cf4958736646038c9117f610ac04b80d3004e2e2c15e82b71e26166c30d861d15863014074849b17ce150c6018e5305921c545fe878f0bca38445f883f91c0a2ffa789c42b04b6381e01681f49b3310ac12d802d03e609bc6cc8bf6992310ac6488e81085600bc1378e07180d36665e3842a992310ac12d8c8f805a07ca63bcc7717f931361648be6958716cc626442b97de09945f8826b17ee2b0c1898f8904da301c2158c0318ff1b14647849b0a8510ae5f7826517e209b460385e517fa09ac5fb8ac306262fa417e825f17e6009c7c480211c122fac63f8bff012e034c2768c770e421e64216842b071236645fd833b19212b0e5f7825f17e6009c12d8f8904d62fdc0108e0917d602b41328bf104da301c0168b8b1e260a841a88ac3056e40b40748d349f132fbc1328bf104be) (ReplayFast.packedGroup 6 0x10ca076c00d1806016c5f38021004e2ffc1668cf481d7008401380af017a02b42318bfe801b00b40998bef044a09fc6d7813317de089413f805b17ce06340738bfb097e00445f480ed01d610ac069802d1716394c38a878f052e3e740338069001a2fc45fe83db0b3607ec2f382e10cb50a5e0168298844b04cc5f7802d17ee089414b80bb17e609cc14cc29b0b3607d214bcbf7052e039c5fd80d300b62f9c1128e530e2a1e3c7cf813317de063425f801117d203ac215802d1f3a32140068bf107b609e42cd817303f6301c17386870d6e243214bc0e717f6034c02d8be7044a394c38a878f1f3e04cc5f7818d097e10ac14b8f9d190a383a14bc01117d203b45c580bb17e609cc7b2859b053508960998bef05b22fcc05d82bd00b62f9c0c6802d03ee36540f9413380b62f9c09982bf05322fda099c13317e6039c5fd8225180e16ac14b805b17ce063425f842b01a60a6c6c38f9c853304cc5f980e717f6089460385ab052e14ac15e8bf506d60d5c85b82f8852f039c5fd805b17ce034c138827517e22fdc15f82971ca508960998bf300b62f9c0c680e717f612fc0088be90856034c13b822502e63e740f682bd057e2fac5fb836f01960d4409a81a283db016c69a417380ce01a460441338176016c5f3818d01ce2fec25f842b040203be60e808f88ea46fc1ed4011811e0044603805b17ce00840138277044a3f240088c0700b62f9c0c2806501ce2fec215844908d611c4232870717fa300c5ff878f01dd023e0088c0700b62f9c0c2806501ce2fec2158bf3017607b4383878f011e11ac238846517fa300c5ff80ef871212fc1fd83d4811f2fcc05d805b17ce0614215806503da1c1c3e380ef17de04cc5fa82bf17ee0af40478011180e04a401780190042009c14c8c03059205cc0738bfb00b62f9c25f8185005e1ad429c84e709da10cc5fe42c981ce2fec02d8be7025200446038bf3011e04cc15e80ef17de0afc5fb8bf50532300c25f80bb030a10ac03281ed0e0e1f1c7ff871901a60b2435a853909da3a8a164c3590bca0bf463b4299804e008401780190d8a2eec1ac8365057231fc18d41ed80b62f9c0778bef02660afc5fb82bd17e6023c0088c070252039c5fd802f00320084013845908a6300c5fe86c50bca05ce1ac82b91ac104ce5f9808f01ce2fec02d8be70042009c14c8bf30176016c5f3818500ca039c5fd842b01a63e7425f84bb180630042a5862e811f02ec0088c0701de2fbc02d8be7030a039c5fd842b01a602ac141827d17ee2fc415f8301011e05cc099845909ce300c3108542802303bc5f7805b17ce06140738bfb085616ac22d801105922fcc05d81ed057e181c5fb42c98022039c5fd80ef17de16ac02d8be704e209d45f88bf70356361415f8c45097607b46018c01017a152c5ff401181ce2fec0778bef0b56016c5f380d30042009c1648011015e02f405d829b015a2ffc5f982bf08c6117c5fb8bf518062ff41b583cd0f0d00460738bfb08b603bc5f785ab00b62f9c0c2806508563f4c3838f810f1e07b417f8bf317622e64008810d07b50bfe02d8be701de2fbc0f68bf5057e2fdc0738bfb08b6061421580651fa61fa416485ab17b507b60738bfb08b6016c5f3818508560194383878f1fa63e040778bef0b5607b439742c981ce2fec22d80ef17de16ac02d8be7030a019421582bd05363f4c383872f1f021e3c0f6c1ed002201741eb429b81ce2fec02d8be701a6008401380af017a02b45ff846308be300c1648bfc81df00b4077829b01760fc45f9429b81de0a6c01682ff04f209fc1398bf117ee2fcc29a817285ff03bc703429b81ce2fec02d8be70042009c22d844d180e2ffc140915319e903be01680ef04fe2f1c0f940ef81de30120b9c0e717f6016c5f38065030a034c2158f9d0976300425f8c03060205cc0f5c54d17d503be5fb812901ce2fec02d8be70042009c077828103d60a66224844d192202b20f5c05b01ce04a40778281044a16cc2cd8be7030a01945fd842b01a600bc00c8021004e00b45c58fd30e0e1c0c801878f1e360a6c7298c0308e202b464883f907ae0e245fe81eb0d6a150c24d914903e507ae17f8be281df2c6c1e385bf0caa03ba07ac46117fd039e07a805b17ce04240738bef1e0e00bc013805b17ce03d415f8bf7085607ac2cd85e30c0e0af45fa829917e60dac3fd8bff017a0d5c5de8bf119f22fa403290431fa60fb43f485ff07c50a662f181eb0b3610ac01780bb04020a6423783e307da05bc8214299885602ec2f181eb0b3608045de8bf100b62f9c07a82bf17ee0af460384f7053201941ad8bb4853302ec27b82990016376c3aa460784ea09ec5f98bf1017608045de40e78bc603d415e805b17ce00b479791c103e630145f98bf104fe02ec1068bf70316039c6f6832f0eae47122f1c44901ea0af402d8be70042009c0168d7b023a395c5f58c071a962fbc15f8bf7050631ac05645bd97ee34fc5f845bb80b62f9c01080270b7507ae01781eb07d516ee6e480cf17ee40ec15f8bee83d703d415e805b17ce00bc01680ab089211b4230846f03f6300c5ff8c0717de063405e83e707da04b207ac0f508da300c02d8be7089206342308bff017a10ac2338bfd00d21c1c3d48c05081a11f207ac02f01ea0f8a098c21317f1044e1008f6b000a079207ac3ed00b6)) (q (ReplayFast.packedGroup 6 0x340d9805b23522fe4204814d078a271c2cf8bfa80b706cc001808f04f20a0412d80ab0146014c0068bfd00b609345fc804f00660e442f8408f80a6023c5ff8fa117fa02f405c8bfa81c3083460240bd811e2ffc0298461017902e60478bff00a602e46018463017b322c05640b9811e2ffc0298c050006007c0568465180e167c1318c311e21023e0298003050e301400f80ad041230140018473050e023c2da8bfa811f000c070861d180d000e5f98003180902361fd8c0a806b33345f54003801a007c001859b059200d45f782251bd60b845f6803b011a2fec2cf83ff180e017c23584710dce2ff46018785234a2fd425f8c63197902360b180f4806b000c00f85a10b4a301c5fd82771c01000e001805317de081442c800300aa014c0288de5006a1a24174805117ce029c5c5829a806b2fd4001803500aa014c2e180a7199e0dac4658356806b014c5f7820500aa2fec028808f001a2fdc2e2826b1af607a42268ccd17fe155c5f540039716000c102820b17de2fb45fa82731eea07ac6ee8bea8007000c603801f05b200d45f785c304da0b3482380ad17e203ac13a80671d862fdc7e1808d01ce2f9c6bd818b057e395c0be408d8812103c5fc8c011e92395c6e18c02806b0b640018c07003e003481d8449006a2fec1e380bd17fe117c2318bc917fa300c0468f7517da0b747fc808e811b0e24046878b0ee201a41ff827317160af414b86d70172023c5f582df01da354205ec3ff003e00345c580bd05ba2fb47ba81b30d120e3c5fc8299007a1e3c3778c0a806b1124139801f001a1fec1f08bff04e200d478c81ef04d109c6139801f0ff62ffc20680bd04e10b6600f82d917de08941398deb17da0b8416e8bfb0ff6058c5ff42e1801a3d0404742dd87fe00ec224800d05ea017c5fe86e708d21e1460183d91c22319465e42d98006301c13682cd208e2fc40758ec31f1e1b9c16c8bfb08b607a216ccdb500be00f40738bf91af60e2c20a83e4859b09b400f80ab089203ac0f48bfb0ff611b42338bff18062ff420683691c1606240c781ab17d22fdc5f883131b52069c5f641e987fe1b42001c01f002209dc5ff80ad017a1124237846b08e22fec5fe8c03205601a43c68fab1f02000c16482f500762fb46f58bef0c3e07a2164c20504162fbc6f58bec8007007c0088bff08d62ff42378bfb20561e3c377878d1f023eac03484711806112420680bd04ee2e2c31181e917de16e40018dcd17ce2fd414dcddd19e9000e0068b8b000600f401d8bf917da3dd40d9838f057a0b7462641e9801a370c0f48bf7057a33341ab836f17d5090e1c5839317f22ff42018242853311341f78f7c84132fcc05d81f5036606ec5f68bf10412085a14bc18d031e355a0b1c1631806113c05e8deb17da00ec602840d041609c602f85df0ddd058e23683eb02c6300420580bd07060e2c1c98bf917fa112c5e0416388da3d247c28bf907d637dc01e802b17fa30141128bf3041a058a112d03b1bea07b60658beb03d72fd416a8d3482e7003425d8b8c8267097c0068fbf1f86044c81c8d7a822311cc100825f0176166c1b48bfd07ba3012076cbf706b6404a075c08f01cf0034803408f81722fac05e8bff0aae35ea046c3ff1a1d016e02991a717e21bb43ab86e70f02007c056903b050209fc5f98c0717ee02ec106845707923a5c19a8c2a8023033c7ac400d805e039c5fd801117d20034224845908a604cc601400d80b62f9c0108027001a300c046808f180e11c40568c9101d607b45f540eb822202340478c0702e6003460180eb03d603b45f780e717f6016c5f3842b0042009c87583fb17e63f34112878d0f1e3e043778109022508960738bfb07f6023c603800d180607ac238801117d200bc8d2813382662ff2088c08f180e03b45f7800d1806008401381ed17d643ac1008bf2811f02340068c03004200445f4808f17e641a45ff81eb01da2fbc21580e717f616ac1fd90c51ba9023e0738bfb01da2fbc2d5800d1806023407581eb00b62f9c2158021004e2ec4047817f17d60b344888bfe811b07ac0768bef01ce2fec02d8be7085608940468297180e16ac6c58bf704ea09ec5f98bf117622ba47618bff0e721e3c6ec838517fa3bfc5fc408d815607ac0768bef001a300c0738bfb00b62f9c069808d017a02ec5ff8bf30b7609dc1388111180e2fc438985ab1e1d0a5e0f580ed17de016c5f3842b01a60a0c13e8bf717e2062c15f9056844b07ac0768bef001a300c0088be900b62f9c21580d30a062ff40348225052e301c1418bf7031640ca14bc01117d20034601850317fa139c0f580ed17de039c5fd85ab1bc1089605581eb001a300c02d8be701a6023405e80bb17fe2fcc2dd81110e1a1e5414b40ed81da08941398bf30176016c5f3827f17ee062c6ca4225801a300c076827917e2019c215827317e602ec02d8be704fe2fdc0c587070f320a5c7e990030156034c016822517d60d742c2818b0a861ad4086833c852f00445f480e717f6139c281881517f9089602d8be7001a300c0738bfb044a12ec2a68c00844b03b41398bf30176016c5f3827f17ee062c13c8bf100ce10ac069802d0b0903b60f580ed01ce2fec02d8be701a600b41fd8e070b360f643c58f1b03e60af460c8e8083d7003460180e717f6016c5f384bb180204740f541338a06) (ReplayFast.packedGroup 6 0x3607f8c9480130c9c1be4007889e02dc21b84ed025e1c847c987990dee109c0038078800b13b45b14003818240a2000c0e717ce33d4000800301962fcc1308bf704ba2fc41318c0704be2fbc04b80e717ce00145fd80090dce32dc0b984bf01d23002004c00301962fcc0028bfb000209845fb825f17de30546464005800209845fb825d17e2098c603825f17de2f1c776400181ce2f9c0018d07000202e42398003013a320c0684001800a2fbc00080e717ce04745fa8beb059e3c92002c0e717ce00145f681a71e0e00243738f8f03ca2fd40008003015e047407a8beb0f960db401a4009800a2fb401d8f0701ce2f9c00180a11af604745f582c7017a02340048bf8800b3c1c0738be700060274006811d17d60b1c01e86e7017a2fe400287391f863e043c7805900ce01a45f8920317f9016600180e717ce04745f582c7017a2fe46bd80af0f1231040768c031e922fec1fd903d01190016783800301ce2f9c08e8beb058e00f437380bd17f2013c00287a301962fcc6bd80af03ce07942cd80f5021a016c6028bfb0b62090c20a8d47180d001605e8bf90006027404d800d034a0014019808d07162fea01ec00101ce2f9c5fa811d17d60db47838003015e00345c58f8f006a1f2c07a8185209a2fa45f88db319e60574359403580ce01940058bf117d233b40f2400986762fea000c0e717ce000c6fc80010012081c100803d17da06cc5f74009800602bc0738be717ee062c00487891f861f2c3738001014200d45fc808f17de0afc39781130172166c02c808d18c22fea047c001011e00ec5f681b30006027c0f9408f8002039c5f38bf70316000c05780090f961b9c04f800d199a2fac1638ef501c22fb2004c00117ee039c5f38003013e0274006806700d2002c5f88bfd00122fb40da91a917f200f401a86e71f1e023c77a8bee811f0afc0f2403d8006027c10081f317dd00d6001800d017a0b1c01a40098002039c5f38bf7040e00245f782bf109d0026706800181ce2f9c5fb8003007a2fbc04a80bb17f23244006806717e206ec0348bfd000602748d48bed0012000415e80e717ce0284239808f17e603446bd80e10dce1c2c19d8bfb1ca603a62a68c0281c3081c00180af1f0a017a05dc0e717ce000c6fc80e717ce000c648840504261bbc3d483d2812b039c5f3818b000602bc3e586e70172023c04a813117e502e60738be71922000a04ac0e717ce062c00180af013a026c0068b8b011e2fcc5fa82cb05ae02545f6803b040e3e14380409583660e3a047c1ed000500f615e80e717ce2fdc0c58003015e02846bd811d17d60b1c0658bf3040200f45fc833b17f60fec05c8001001640bc7b5403d807a02f420287010dce002c7c781e480b7000c05780ee8007000c0738be7031a05fc6018beb0a9a35ea001c08f17fe02540708bfb0006016c5f7825f040202ec0758bf9007a1014380816f00d203a2075c10b17e201bc04a80e117f60154001805b17de097c10080bb071603ac3c4806917fa119c056827d180e04442cd816f07da36c2088c05b17de1dcc45540eb81c22fec07583e301d602540708bfb0006016c5f780bb08de119c6038bfd00d20f9c2cd84f68217023c5ff809501c22fec001805b17de097c10080bb00ce06ac5de8ded0f12166c80687e91f7e02f45fc838b01d6351c1f28c0701562b7c10c860306b60cc47cd8bf681d7000c02d8bef0402023c5ff8fbf017a2fe40708bfb07da105409940bd807a1014605408f812a03845fd80550006016c5f7825f040202ec230808f180a007c056827d17e2019c05e8789177a3efc2cd824d1e022fe205ec08f01c22fec02a8461180a007c05682831859023e08580e117f6044460380e117f6118402a808f017a34fc5f8805b17de0254001825f040216da047c0eb17fa01a40708bfb08c2025402a800300b62fbc12f8201017604b45de808f0b7904b60708bfb021604462cd8fd0811f0254001805b17de097c10080bb001a023c39740bd97ee063c0c080bc8217301c0708bfb08c20254001805b17de097c10080bb07da105c099812d180a1d543f285a10e7e3a5c302833517ed03ae0708bfb1bee016c0708bfb00aa3e840018287180e03ac142800d02163eec6bd8ff90d123ad2085c0e1178503ae0708bfb08c20254001805b17de08040ee409581ce35ec0708bfb00aa395c60380951806113c22a8bff17fa105c7d086150789025672b8c0701ce2f9c04a80e117f6000c05d8f4917f203ac5ff841719ea0b6c6d640eb812a03845fd800300b62fbc225840517fa04446fb40e1801a03ac04a80e081eb0af40068109182103b6006810b1f1503ae02d8bef183a000c100825f017607a460240e1a00e03845ff800300b62fbc12f820101762f9c075859b180a07a422c8d9681d72f9c0708bff0006016c5f78c050b4a22ac7758d9681c3000c02d8bef04be080405d83fb089a307436840b98f121c047e68fc3000a04340f2408f857e3e2a02dc08f0502000c855808f0006016c070825b04f22fc413f8bf7001a02e40758751102e2fd45f5855720ce35ea075c06701761f2c643818f017b10b45f540b98502301c13f8bf708b611745fd8c03082630145fc824d0dda1d5c40b854f17d5016e047827917e2000c05d8c05041a016c10b8bec80b7000c0478281180e3014106827900a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40464a819100a61c3a34cc051002a008424e810101de32542a98191113604345cb8e2f174a21fa1c7c8950d323f8c442805109ba1cfc1c7889a8e7f01448f1805300a21c3e43c889b05ca3b94196870e8d330fd4457468189ca3a3a1fac4af11161a04028805307ea4644864906109c63c22340c69d014e20f41ab8885107a015402984af117223dc199873f0d321a0474288f08e9b121431547438a4a3cda3a0c5250ab11cfe029805123f11ce629288308e631cc439c8b850bb62d6239cc5d50b9e2d52398c9c913ce17344f541c18bd217bc13e81c08e5f173c76c45718ae206cc2ca4721869616a238fc06d01591ab6356855886b31b1c1ac471b929e04ac58744ff89fe11a48a84715825635e203dc44b086e11e47f3807a8e27137429284b68e23126c24c803284d7210c1358c17087a35ca386c96312d625944b384748e17114423e4709890a106a380c6cb0ab60adc2ac46ff80b211ac37e46f7808e0762376c4890c551b8634f86a3160d09960d5826504291b5e2bc821d0bd51b46190821f04a9044e089831c89530194254431186222372362c3450d7f0c7c18a46b79dc23ba48384679933e19160e48a028c73146c28b89548c472aac2658aa08c43141c32a85ea895712ac00042d3856a0b4a2d6c06704ba1e22280c1972255129e2d68b7f10d1079610f91a082c717d414781c903c904fe28b83a9094e058a082c501020a04fc259461f8c3e2db42fb8a3a8c3f17d42f98a268c2b17d42f989f68c270ca44a146078142068a302c5cd0aca326215fc2bf06c1180e35086a314bd17fe095856e8be30cbc3b1856e8bcf22a457d45e38cda174c34845df866216d22e2c95d0ba6245a2ddc6b10ab2158429585ba8b7b11ac21945bb832202922dcc12118e116de14183548b6b0d847ef8fd68b5b16b42c945b396be2a822d8c5b10bb2177458845b1936a26da2d6c75303a21662138c12b0a2a09c22d5c1911895165e4a180f3153d162e5298a668b0b3ef431b91868adf0cbc7bd454f8236346a1aec35d15cd15062b6859510e6228a29cc3370fd90f262f983c8856f03344d44185856e061229ac451223114b61938b2088b311643b044f78402373a1b3c43508510c361b3830c89e30a8c3a04457806e47a2015c02b08ad0e6e346839a89db14843a644d781920ce225fc69f213511d633086fe88c31984322445b864614b222cce63222d115e00b856e873719ac1cd4259864a096222ac2db09ad10b62eb9084872b0e2c1ca84b4885717a42f7846f1ea5109e0628338882f012c7ad43fd86460ca48bc43f58ca2377a1efc4810c260f7c8544305860a0ff41fa4305860a101c2058eaa860b0c14756427f84fe07e21c1c5650b96132c1c1430d861a3fd2209c67b1c2d07d60fa8deb0cf10fc615391fe87df3c3484b43e58bb6326213cc2a304f209621c1c3831c650f862118c6108410f766ff90c11fe50f6e2938327197e03b21ecc515025644021ebc5271e750f5624788ad09e203c488943cd832e457a1e4c517146d042e330810a878b197480743978a4e482a1c9c4d521e50e462b285ac871f134c89b43858cbe17342b285f31e2e32621c1d06d0b110dfe28c80f30dc2128a1bdc66718bd0da60cb8ee506bb3f7c8af434189aa3fb219ec10d18250cd629f8f330d8a185c0d0837e860b101476042ffa1963eba075c32501d50bd63e887ad0b161aa473642ed8306060440e42e9815a150430f8f9485cf02b42a09014847f01d428d8eef047d0b8630d81cc85bf197c3308b3a85bb121427242db89b6134c26c8b3685b34804317422f80ce3f1a039c073045e303a16bc5270ac10b366e0811d1a590b2e26f8f0a859315940b142c78cc22e5215fcf5105850a6e33882998cba3f6a07bc31f01ed0a5e35182ad0fe50a062b186331cfa17aa13cc1d52016076211ac2350bdd09ce23882830d8a149c13c806d05020a5c1398f330a62034214bc28105061b142938279064e05ec362828308e20a5c75e8543026e0d6214bc527002a037c362832d0a560a5c4188100852f12bc47988f720620a1626988e685030a0c362852704f211c41aa81370a8509e60bb82271da109ce362828308e21c7469f806d11fe38d2138cf6110421d943dd911d060909ae4218d5e849b093412b89ce80e701cc1178d1f046634f2134c39707c5097e53c825b875229ea12bcdef049a0e8c4e2424d9ade37ba121c94101e62a72112c0c5011108668a78f4c8427182c758420b865e0cdc58b420982ee01140ba42058f9a18e42c441fd843e04e4766908a83e70c948f841ef808a1c220f6c5f70be628e20f5c46b1a1507a609b8e751b72089a0f2d10f0b15077635185a68377087c1908256836b45bc37c41a7955a265c4fe8dff155d061684f88fd068203946f882ec82ff47b40a68f051c9905f63048ba082e70a8c317416f8c1e07f20b1c3a917b1057631c8ef28267065c62e41318cde2a8a096c197120d042e28c810a8227338c18a41118a322562085c0f3172903d6017801d01f503be45f8121024a31ba076c32706f503ae151837881d309945de40e78bee165a070c5f700ea146c84e40bd8c9e2e7205dd1c11e0a170a05cc2c509721fb204bc337055a04342698d58812b0ccc876408f8996016e24683a90a2e128202cc21f0bdd00f61918667187900d6227818f0f95) (ReplayFast.packedGroup 6 0x3a6410c8a810c6a2a1229bc0050a7a14dc399463589b22a0c2e5866d05bf151453c4219800a149c34288cb224614c4272857e82172a0408585f31666254c1bf8b2a82171a6416f80a90ff21f3439487b31002042c084895f01e6065c25281530916123c09491bb16a1042e34c80a909b208642d383a90c6a042c4a946438a7a42322bfc005227501564448054822709ec2d440558afe015461981130c851d566eb90d701111bc6305918a8c870014619853d0a3e41dc8ae86428b070c9c29185830d651b662f98a788227001405580a102251b162fa8a168d33146428b89528cf7001434387328b070014612853d0c8e1cca2c0c3a9070515fe02a857d8c1614f40eb82e920ee1944343919d19f246ea043c0870a111186337848d055a16042bf857d0b0611822c0c66f091a1bc434787ff0f5a0a5c2c08e328c8714f427285588c7b38ac31a85a68b9317644d7454587923f5229fc4d90d891446108919c87b343d41ec44418ae61722088c5110221042e26c810a869308442f542e189962b4202ac05514f1070e00291070a6241ba0c7c27b03861a648ec405594f601545408a7f075217cc29f409da00a063c8ce405585be01545948b2d15de0b840548b33165e123c598809d159a238c0d6c60b233e1b64313409d8cda1594156863c80ab027402a81ad0d0a184446587611d620d2421cc57323da38e47828439086506b60d685f308822ce45a8911f169e145c1c18b42888306b42f982df088215142488b368a8b084c56782ad167e2cf42e5856515c2182c16f80a90f7e1f5464d89bf2316072450c4441842617cc05483a9091e11045ac8ad90aca0ab433d87311f051106109860b088213be2ec85cb138d110624783a90a2617cc05484ef15ae0ab43388f830ac617a42128b47011e132c3d887ab1e8a1e747a1812b088243642a2895c89df0ea42f980a90aca19b41c18f83055a2b420d6c60b042606b43428573119647b43b091b11e0a0d2421cc0311ded06b65aa8b530eaa2d4c1098ad51676182c2778b55138a47ec8cf862703c620ac5d98c351cbd015616f80a900aa2d3459c8b510be6145c3e687af011e2d0a02ac4390be6144c04e82df015206b459f86ab0ed61dcc59e88cb23da1d840a6852b084a0cb410880550c860c0a3b9c0a91fb106b621c83a90c1617cc28982df0152189c23986dd084a06b236ec0050c16189c8cf8c331f2a17a46e4864f0b5110e604e82df16762c445aa84ef08720b845a944398a261b7421c87558ba62712277cc3916a910e6305848f0a2623143ff87650f5a1eec682843909de14ac363864f0d0e46747578ad48dbb182c477919f0c4e0a1c36c91f515a91b66002868719be3724363409d95ee2be457a8af1075217cc04e8bde8d8b0f2482942e1a4223c1417046998ca2454427f90148c7b1b643fe90908a8b11cc2958f1c8a7f42f45ef434d8cae0acc5dd85ea81531a7c0548a868617132c5a54109967e449c5aa40a9821202a4174c51f0a7a195432785050bc2075a054c1090152147c29e860b0d9a46740eb830b20810b1e2b6919c8447186c5d041d78a7a1b1a089c42f05d1042630581d70c9e194c054810901560d341118d77005e044a084c00502121a8447580ad0912189a084c0a903ae193c37e810901420aa481f41d78152448c88380050d42042458788eb015218f4318860b0b5245644e1832d06962d3c56980ad03c61bb416182872039063e2bb91b0821302a41a285a9000a042429f80a9068a0c6418f86530d8a088c05681a11e690426054834520ed03f686f8651068a1b3418f8f390a3e179428240a98d46295a04ecaf309962bc202ac6a11df1014e1b78d5080230014368821f002217b2028c48d058d00160028848804b17cc3874023864e1b72002c0051fc500862958396802b04240c78df2800b02742428173002a008c00281d30df100160108053090a149434c85450a4e147c63d91ef002a00941e1802303ae008407e80a908660154028882d10c6319c6558ca9195e32b463e8001196610f40024053890a027402a8053004a005401181d31cb61d5427c841d06e23b6c8f9477189b203cc09f476f997207fc652473f81e631a22a7c5cf0b8d12be28f86b2852b14845e742859a86332a053c1ff1a5502760118015052a0a14029809d014e0aa40e988ba871f308c26f865117110a5614a84af00ee1edc2578077052a0dec1c780a7050a3544010801501fa20b47354295871e029c257828500ee354402980511d8e0a547358a1d0a9d0e3e05384af00ee35441c78885032e1cfc35883291f8a44c417d473f910a065c2578077071e1edc7e28baf0ea912be14284af110a014c00a80231176093c72d862f0e7e22940cb8d4910711cfe04e81a306523c0a142c4af10aa1cfc14284e310b91d8e0cb90188eaf199478142858eae12bc1428e630ec50a163ab876f10be1d5c257875511e623c4142805300aa170c2fc84af110a1adc882919911711dbe2578ea90ec71d5447847578eae236442f80a70eae236479e868306ae12bc442805500a601443aa88b911ce0ccc0868d2f1aaa16946ad47578e7e21723aac05522711cfe7fb838e8e1f1a848c2469980aa10822bfc57f1c550fd62f9829887ab14441ea438f87ea221404e8051004200541c7849d020232540d188af0d32014400a8021093a)) (q (ReplayFast.packedGroup 6 0x131c0ee81910ab614ac08f8d8e83bb029471784b912ad0416292895b03ba06442ad852b020a09c45a6849323a107762f883ef0415042e29280a915ee2bb44a5810b0322156c2958aef1e9e17cc28d86e482172bdc05282e10a56042c3c0401595ce1ffc3fe876503ba0f6c7bd820b0e3641e40cb8014804301545ab89610ce202a459a85f30a36008414c410f80aa056c56d8ad51582251c563810f098e19ac32e852505be457c0c8855b159a14ac2f9851b0d790b7e32e8779159a17cc28d8e54821f065c1ae41078026041c08782df00aa056c1d083ab161602a42338b290be618e418544678152132c28c88e506150afe156867106c216d4052912b1c5e17c415f87790b96176422e84b9103e04ac3b285331b1a1f0c7e18ec2875730e459d43a1815225544ad894f12a61a642f9830b8cba1f8477e8821050e3d5483842e1815214c41e742df820e01541858b40821f041c1708ace820f004c08380550ce2056c0878ae70ffa1d640ee82ad058a44fc83c81970bce25520eecaed20fe252a087c9610ec62c5a083c05515b62b545608947159e19ac28c846703b9016e0118cc701d900862ec89ca8027041c19385271ec6041c521861d14ae0cdc009805b098e00841cb85d90a5626fc4de85f30a2e204202dc67114f62b9c3ff87ad00b6176416f405b9382016c4de4013967630e44e286e311da0cdc15686710cba02a45738d590ffe1ff43ac8b2f05862d1428b81e1091a462408787f307560e842b48012820f290c52b805502b6187408380971619041e0a1869309da0056156865d1dc2335435b8df30ffe200400a845d012e041c3b29187165600943e04693812e2d1230ec055150d179e15686711dc2335435b835d1be61ffc22e81830232025c08387650d261f048c345318be62bba233c5f315990f6e19b8ee71f7a1fb429583db1ef50fbe05285f10a560f6e0948d6487b3470486740e9866e0ab433586b71dc241ec3ff87fd101233540c187650eb21dfc22e8d8d05863fc405f80e886cb067c47f83db072d00860108de28417420c5a641118222082c4aa433d8f1e2552105c5190a2a2ce20adc15b158e056c1058aec839b187468884670399056e2f3832f11522b6a02ac889150a063c0ad8055063e0dea0adca8102b61b14378818e82b7063c3da83d902b623043d583ee82b701542988935148629f429286670d66182c78f8a7f092614f48dd907702b61d5453c836500ea0cf2298c6670a4a3c7c4fa43d9831e084c1ec43ef9d6218644608687220e0864298862e87b3295c54087b51486473449a83d9092229f21ecc65d01520f64156865d015213b4541856507dd1ed602a8e7f031d1d862948ba486fb174c5a9418f831e0df428d8a788cf7182c313437d950a2a040c78a690db20df2261c7b909e90df632f80a9032e1f841e787ff065a3b948488761168d063e1be893500aa199c3c88a8509da19ec33880550cce35247708a570ffe1ff43b287b5055a0af402a86670c1615f40c7864f0bd6084476e8309161a44fc2618b0e8cf701543338d490f22290c343818e8aff1b14540437d815215fc15e837d12be256c4ab91cd0cf50df602a86671a920df427686c5057a1edc05491cf169115fe054857f12be256c4ab866f0cf7134c2d385f312a515fe02a86671a920df4362857f15b22b4426987be8aff1a1c33d86c90c3215fa33dc34f0aff1f14263857f11d223d22bfc67b0a6215fa3e2ca7d0f6f02a47d38a84831f182c2be809d8b521b1c0c7809c86fb01543338d4906fa286c3db85f7165d1efe05491cf15b11ede0548b551f4e2d123d5c53d11d51c0638086c681b714942498be1237614f406d44c3892213a426147819296145457a4041868e01043c04179828205e23ccc141044d13b654284d314f90df65aa84d31689042e86884ec81ef3f3c5414055821601541a280f70cfe16a20c2c799206a185a07bc055021603dc1a2876106fa061417b40f7868a0c6407b8799854e1e620c2c0fd0d0e427c0c2813c8707406c781817286fb0d1418c831f033e0df414f84e507051e6610c861722411e3e4af84cb12ad0e0e1cb83830afd03f629e80fc8aff149c2bf473d8cde0a62085c10b14f51cbe06380888e3f07246ff828f0fb21cf43974005800a1c7a388c0050e211c060028700882f001420b44a7800a129a169c00505a510ae002842a856f001415b43db800a0f6a19ac00506690b9e00282e685b3001416c4235800a08d23c6c005120505be002816e8f1700147d04787800a46a215dc00505751d4e00287528f0b00148f0408b800a022a3c0c005217d1cb6002872c8c2f001430b4773800a43aa22dc00508b50e36002838c868700141a14745800a3b7a399c0051b390ad600282b48573001415c4729800a4392390c00510d11c7600290468e0b00147044635800a1d12308c0050e0914c600285308a6f001438e4439800a37221c1c00520b508660028f32815b00140564033800a00ca085c38300aa042c5408a79043219fc1d4872101e6146433f80a91aea131c614438380aa042c49a86630f21042e02a810b16222c5429b894f0a322c2410c83a9161a0e0c58986850c22232c3b0912303ae0d2c21c453791be2c5429b886b161208641d48b0d0706116458942198d8a182c2be821f0dfa027432786c68217042c02a85270646) (ReplayFast.packedGroup 6 0x147c138910515ce0cb43ff82e50f5a03940a2917712710aa60bb8011030a12141ef82de84e309c415485d3170641245bc42a993b641244f142719246174c4ba418582ee00442428ffd1cb620a41548f3f05ae15b437c8a1f067e37dc0c28baf200e09c216bc48501610aa600880eba14612141f8860d05ad00460bb868d04420044075834702e618bc31382a5020e0aa21a3c0eb0912120c00f82a9056b05bc31442a9803e18d2083c52508e2421a075c17701d6189c2fc8ffd0c5e007c00883b10a4a041c15a834705523cfc2ae85610a56131c832849319fe345c8bf43478c4e18bc2928665068e11c4170d05d0ab90b5e7fe801f0159041e00c83b9020e0b5a075c68d02ee088423980110a4a03ac8bf869f05c20e742cc833f020d0b8632e85c90b8a0b844388e5912f50b864de82b78ba62cc2083c3b10cca007c2c986550c9e0b82075c3b10d1221f46c8856b21b90046346817704420f84215917f21de041c33580110c5e15a412480eb073a3b6c28f836a81d740440bb401187c21a340bb8221085645fc87780eb16fe199400f84890df207445e290111e5645ac1c680110a821d5c2a88b19056d0dae58c84c0856f0bec15b40eb82ee199419280eb09b20dac1c1442b82ee21f42b5842b071618246df43e182ee0f842df45c98cba17742e88983123e21c44e845bf82ee15b42154107820e17742e88847123d0f86018801d03a639a20c2c01f07c2108405081848917122c21045b188de10822b4c6f902ed13be04f8f9089831304247917489832e6c250448b98a6189a215c593199216521b8cbc504a90dae196836b1eaa441216bc01f0b3216541dc8752856f33640918dd081d70e0400f918b02e60adc07541ad866242020cec01f035906166fb842a82ef0b5c1a581770ad213bc2b484c10ba605dc245866b030a0dc42d8897306fa12140ce8527090a157429590b319fd16c61be85d30b56121400f81971ff613645b985758e86140616c8738898305dc0c2856909160df424285b10a4e13040cec19d0a0113064f2837d090a1ce42b0855d13ae131c295857519fe12342cf84c08b630dc4245837d123a065c277866b1ff616ae1438e5a8ad305dc2d54501803e10b60b7862686970d2c1ebc6870b510b5e0bb818507ae17e416b842c89df134c2ba42d786fa1214335856909de174c5938b03066244ac2809105032225cc26382d689df19ac4d889b706621aec27788268ad319ac2e585d9136626e41989105225613640c8873913b113be3bf82fe885b182c24543d782ee428c1be4371964e174c4db4347803e086431741cd8a362d720c2c18502ee0df424281cd068e007c21683711e3a067c13989ad0a6d0dc61be848502e613ba19ec0191f4506160bb837d090a06143a184dd066b10842368c61084506160bb837d090a007c216833d11820cd40c283710c5d0cf62fc837d090a05cc24584ef1e3a0f5c295833c89df122c2d584ef127e15a426c8b730ba6275a2b4c51b0cd61a7c2d385f713fd122e24585688b57172c86a457593ba174c5be456993d2174c5c3442d885a189a277cb6b0ba6273a245c5cb0bb227b2216c17706fa120400f848a86fb10b4277842d06fa2712298c295239635921b7c8b7044d073600f873906de1d0a0bbc1770d12007c0e686090917086431444678caa1412230c51312d909e6192827887df133c4ee43c78c12462a1b7c1a106de14dc31643bf8cce124c32d41778c1205da16fc01f03e318d431741778c4e05dc16f81f1003e0d76240835c87430a1c314435d890e02b219ec4c719fd0b7e3448c2684e310748a38c9484d310e431341778c120efc441868907de07c4230833d077e131c29286670b62007c465827115ce1ffc3b2826905560acc1e383a1003a0e5407a878d0c2235241ae86f302ee04a48c382de88c3120c31342698d120cf433382691a190efe19e83bf0c121a242df83a1092a0e2c62d43bf8a4a19542ba830b077e316a20bc2510dee09521f7c5c30b8215d41d0cfef0c4d0cf6346845509ca0cf21aec32921490cf61dd868d05f63a3c12685d90bba2a02185d16909650bfe1af82870c5d0b8620b84b485bf295c2eb8a60857f13642698a9684e32a1c2eb8ab882b7124c0ad42658a52196415a83b5103108fe2fb823e8417145438a41dd8a7610bc282415b8cce0bfa088c69f1ed1043e19090d2821741c48569134820f1a6431c8b28820b067c73a4097850e44d2010c013150900561e785ab0d79004e0098a43004200542768ae70ffe1ff43b2809714ae0cdc7bd83db2411025e4a5809712ad00560108a430026005419e81050756041c31c85191651041e15683370ce21974083810b0eb6208405c8b36821739542f98b28820f132c53e410595ee2bc428c8aef0be617241e240158042290c00a8013020a295c57387ff0eca363410887ef025604a415687fd0eb219c419b82c319aa441422e8df3031a14ac773865d1502041c28f850709160a0414b41078cba02a40888b39218e118413285330f8e1d22082cae70ffe256c4a58337220a17e48c589550152249c34c90c68043290c0098020802b004c083810f0042043c338805502b6197400a84c7021629a415684c70a4a19c4054810503ba0afc0c8855b0a56378c7a785cb0bb2208441187650eba36347bd82c30292431c3fa41dd855a))) (q (q (ReplayFast.packedGroup 6 0x41d46b082090571035615f868d0df2015c17b841b01d6045c07f851f02a203542a68dd319ba04646a940d580ae147c34686f905ee106c242811701d603fc1f6855d020a068411281ed039a02ac224842f03f23a4466e86111d3e354c7108da118a23a6c72480d508ee018c1c386cf0f4507b628f868d05ee106c2428087085e147c2ae81a1020a0864056860f0c55073618f821906860de20a8c0ff0d1a0bdc37c86cd1d1e387c6278cd91a9e35740a888fb1412161c1e2410580da01c428440dd803607da02dc0ff06fa388466e8e9111f610ec0e4824c80af1be442983bb073a1a3402d914700ae118407580dc80af0b7c0b6906500ad037606e8105039a1cfc3ff8fd70c45073635b87090bea17cc8c48a22820b07342b4841d0d6e17dc8c48a3281bb2bac34781ed0ffe1cfc0e6405b8df2214c346914705ee0eec57580dd01d60cf4082805a867b0afc19e41cd839a14a23c6c4d90d6d037606e81f68e7f1f442e383c5157914a61e28ab883db1a3c3ff87ad0d6e34140f685f50e7d0cf637c8853228e0e7434787ff0fa21eb466e84f911f6090c3c685c680f702dc03d41798ada17bc0f591a081f314a400c80f902f1037e19e80de86df067c293832706dd0d3e292834e81bf067c29380df0f311f0e32e88128f830f144cf47bfa1ce0a623dccaa3025624ea3dbc62b0ac21ed60d0816e8f5743dc853447188ca11c42ac478fa41e01240dd44458a3611123c6c6a90f1a38cc4ca478d92fe17dc4e647718a36429a2c7c77109b218cc2a243b18be617d450242a99fae1ff4335869f05520a643c681e1140e17dc56e41e1866e0782154c2a90b1e07341ed83b083c33f5c3fe87590ffe1d944068de308ba19ac37182ad1b1a0b0c10881e1029a2f2c2fb8b6a8f1b2bf42fb8a0e8f0318543c047858cd61a7c7eb82990ffe1e0486385f312f916064f689db13aa16044ef46c5850e1b123c0c9810bee273a20dc4e508aa106a3b1cb7916ee1d8c4ed40bb8c12053405d91ec8ec737fc51846cd844a375c2b0446388ca118c36647579242274c03a8984847308e488d90ec801337d4004427b813e0a7413d83708aa3124c17485508eab072434c475386ba1b0a2b8c57103ed1d266de811d1a511cfe512854514591a9630590050bd2193c08945ed83c6043439f441b86fa3a821a8c61b23fa440c10d83508227044c20d41098d4a04222bbc65f176d106e1a885a883df17ac2f685770865011690780450375023673081ef0142106a01dc03b01191cc62558ca28e37146c1c2470994521c2238ac6330d310276305809c8e1b0ab41978df282a7065c0a9470b850e3d52260c5f30d55036606c84c08e132dbc2fb8a3c83db07b45b446f78be617d4508450b8cbe481a1abc51721850c5628d80751d9d09ae1ab8314837f06fc08d826a83f702ac0fd4073823601ca24cc1370a461264218850a8de702ac1ab46e58d3e43e2362cf551ed11ade36285f30bea2882352c6a50d6e2dd2362ca2f0bee2d7235bc3a3074e2db2352c3a5074e2d8234cc65f2111106e1f5841a8d27374c08e8d528cb31a8c5824147828e35122f3c4ad22d5102e6788feb0497102c20785e6837f06fc1258ce48817179c203840b1d6d18fe6b48d7c8bcf179c20284091da90f6630491ed07b2053231ec609088118ee6bf84051acd18e628d90c68c33149478f46179c8a0484696459f8b3e16842d28e928b3f38fc2cf8e4a8c233a7c748843d18a1181e71f83fb1c85179e75d840d1d6507fe2f381ff040238522f3ce37040e380a2e4c1a10c2d0a162e4820105091726660811b1a7100e601c803700011716495851b144116fe8da8f670e1115a65b284cb16b90f0e2b4851b0785163e57e851b129915ae2f983c4840b1a443ff88010fa20812230c6a908c115a649b851312790eae26d83aa8aa31a142a0c3110cb514066fa91b90c550d164c681c913e506762fb851707460672009c68d002501061a2804086fb0df439841b381861c2a0aec63102b903760d980dc8623194c18840b98cea02e2102c65f040907a629181e881cf146c07342bb80d60aea260c1890f810576352815c896f02fc64340038306000a06ec01b01b908ae12e822a800f0624003408b80d6022a253ce770f090f0e28a8a8c8623196418891ba844f01341e140df833e149c0b680df044d0e5e548851715390b7e78e8419072d0aa616f851b055111864b384610a3614545ad44618d4e259c230870c8943134c57144398cde19c4571442b88721b1a1dac3b5009612da1efcaff0a2e2bf20e6c3df0399107626c8b7687e312143a1801f0a0107360e6896e87c32dbc28b8b7687bf146428b8968877318fc2c74173a15e428449c414582e614640a243b19292146c56e437186e209421cdc6670e690e360628254870729e428d893486d7258428d8b34862314f4188434fa0ca1572188c3110d950d1e4d0899e85cb032412a42df92e2144c4b442a98a2a2da2152c66b0d7506760ce863c84e303fc000419d8c761282008c19d002107d6337866d154d06163378a9682f7011c025817a82ef0d3c30c8cde82e7273428d891a828b145c48c40118022061424282df02ee004441481850cca007c25380191cb60a94346848502e60bec6a480ff1f22428c01782a918a610741ce848b098e0e6c7fe81f50bf211c4303855d0a1e) (ReplayFast.packedGroup 6 0xf140d3429b844608ac0c980110df20a6c1cb83d501b70f0c1bd80db0a7a137415f43d5832608ac111829b00220e5c4c586a30be6197410282990d563e341ce86370ed6131c75c81f50c3647f41088309122a04ac4cb43879d92180a14dc2290be6004414a829b0a3620bc4a28fd70662177c4048de3101a1dfc22e81831fe202fc7db429b8be600443e0422383260044011832b070e0a6c34382230be605cc02b820503920ea44fc429b8be6096c333829b128a191428d8056870f008c195819300220e1c3438223072f17cc0b982050752264a1c3c01104b6199c4cf829b8be60f1428786b284b717cc0b983c504b6081214ac9312356299a115c193004617cc008893314aa146c35182990cde29ba0e1c60b02ef05dc0e186c68447199c8f8809c83270a540c983870536176401181730786291433886910ffa20243bf82230afa2a52111c3db06662964876804513ed064e14d82950bb2008c346819305e6291433886910ffe08ac0f68783044637d427c41ed8bb227dc30a81ec84571d94011857d069d064e14d8a9500461a3414a82f3070e0a6c2ec866b1fae0f143ff87fd101218543b28ee70eb21dfc52283331efe41c489a8361126e224422e828705260a340c987830f9629641a987511dba463c1158e18870f0a6c0118a6a8537008c14d83870afa0f0a1c3c29b0a360a541c385d902e60f0c49789451fae0ccc3fe880907b61dfc49890ed008a249214dc5f3052a176410283a900ae008c34682f3072e2f3414d435184460d421cbc6f923ca291c0228a3f0d461efa1c3c023070e146c4994387870e19c414a85f30bb2008c02b8205053207241d486a313e629b40228a54870f008c52043798422452a14ac9910be60de42e585d700460e1c14a898c870f146c1c343918ce219743f0877906661b1489a4387923e0b5c48b4295803e262448a884b13360a5422c899e86f31be41bc851b12290de62f98205073a0ea41d283c5131218744c9829b0d423b244cb42958cba1a7c25f83331dfa064c0cc87c31022098c22e8908840b197410286330c6232020a9ca6b126e2a54546853d1aca0a5409480f102a50d9626e8eb907850d3e5358a45126e29642ff8a8c869b2a4428d8940867b171428b851912510c2e259830b23a612c2187c5cf072102f605e8696802b1a7c00a41078142041a16fc51509850b3e0608c9684eb0c3c1a6405384ea014a15dc0c705750afe6b289050a61008e011829f8dba467c305829f054e1e2c31342b5803e182c22c82a9a1460df2104cdfd231617248b241ed8392015a0eec8ff0a4e07740564045a41e1e3c0228019003a0a5402d8657027a2ea202dc0590dfe10ca011c1ed00b6267c011868d0411096e1d48aa08413067c151838120360bdc16788ba83db016c37c8ab9133e17640118945152a1be455c858f01d62a820d3d0270531016e02d8023034e172c2ec918b0c12266a0d3c02300b6069c151852d1bfa0ad20d3c0eb02e63f5c3ff87ad0ad624dc544888f15150516187873280b7008c37c814500b505461518e5a828b26642e9918b0c122ad202dc02300b603ae333861880b703ac37c899900b6017454040eb8df22a3c54d85171fae1ffc3d688fb09462a9202dc52711fe067c242901b0aba14b429b86c280af057438a82988047015c011805b01d639fc37c802300b6015c008899f0c8a057454a8a030e1219744a2851b1e2e326c8928abd05ae2a1a075c011133e2a845018a950752219c3eb87b3011e2aaa02bc0570cce1494798802300b6015c07580111fae1ffc3e8869f028a264443390c7073a0f0c2498de700ba29e20a2cfd70ffe1f4434f8639122a219c892839d034e24d2075c6670a4a3cc44fb85f3002203aa02bc02300b61be402b8011028a3f5c3ff87d10bea07240a88dff0d3e431c16b839680af004402b405b8df2016c55c4089907e375c11285a301120a541a741199b6218f202dc0230df227fc08c805a83d3067c79141199cfe046202dc6f9004627fc008866b0d3e016c86682988233004437c81188047008c0e6c2d707b1036622e80d8828b3f5c3ff87ad028a0c9c29381cd132626441e4808f240a1aca0e6c9cf13ae145c3c24145828a1e120a8c7d102a216420d3c4dd1d720f0c863415182a244345444151a24a096a08cca8f0bee0f1454785171535015e30a8056820b0ea42c840ed89aa22f202bd1810789008e37c868d0046015c1f8837c80b717dc547405780ae267c37c80570d1a0bdc55c86451c41015e02d86f90d1a0bdc02b819f022e1a4a02bc7811fae1ffc34f805712ee264431c891481d70f14492851b13ed035675c85be80b7008c06a86f90d1a185417b805b1c4235740e491ab13ed035629286670df21a3417b805b11a20aa202dc0ed04fe13e202bd0cd0789008e02b8aeb0df21a3406a82f700b6008c6fa810501d60df2082c0ed065a0d942638527033e0c9c37c868f0ffe041408c852b090a3c7208cc7bb0f5a1f446f1876307aa069a082ce9109f2093202dc68d0df2015c17b805b01d61a3437c805705ee03541e180ff023204140a88df51c42337472491e503c6090a0a8d1fb1ccd046634682f70df21e341e2841d0cf203fc70d8ca7093e2a82082c781020a16044f441058f02402206ac68d0a3e0bdc06a832711fe067c076802304ea331c0f48e75026e)) (q (ReplayFast.packedGroup 6 0x189c33284af0492147c235855d0a06143410c8221065606dc18e43878ada122435c878a86f336a4314436fa0ee182c31384a70c51099680d8325055d073603484530f11070601e81cd0d1218248f6866704ca0e6421891950381099634485731f5a0dbc13283bf01750dbe8ca868901f102ee0bf868901750da68b881d4819f182c61986dd233e19ec067845f0e3a4674327842b0b510a06320837905010d962b985eb0482075205ac0b50b590d4622584351035029e0538c75040e080468e434f824a3a9c0908c68869b1abc64e40a798ea12ec0538d2084730a3c11c434b99c204942dc432f89c204941424253a38237d4129431184fe46e47a341bf837e2b344de895316522cc42f68b2a85ff078c0868c6885d31a0c34d42bf84d60f9a15dc01110190ad61e8807518ad0abe1c68370853717dc28c8f2d07461eaa14cc35d08590a562428574851b1494333828c85271a240a68ee3184d0a3624284dd0e7241743db413f827e29e213cc001095608cc662426b81ea0e5212dc12b156107062b981c11e0a1102127c4df1eb9088e1d38a8884130acc37541078906041c31541198a5e458a07cc11923d9020604080f883c305bc3a940ed8ca219540764193806241120bdc52f1515037e1b780df0281054e378810a80ff15ec02b8113004637a41938c1f0546149c0cf8d4902f6192c324824f04f240fc01886d7043a01fc307823503ba10ca089c57b0217075401140ed8226467206dc5f50ea9035610f826a80af15ec02b409789ba035202bc05701b6015c04b8a6b148a19c402286910ffe1d94076814d04223b7452c817d03a903b65358a450ce21a44404877f0ffa3b9c402873b0ffe1f4402281c5152207842b286a90c2a163407684850216264454a8ed9050e388a076c39d0ffe1d9439287fd148a29e41d38a892266149439a8a59069e139c1ed8152812f015c04b80db8bb2264204bc209012e015c02280db0ffe0b5c0c98a7902e603b45444209812e015c02281c51f9e2a4206dc68d1fae2a5410481d4812f015c5228045038a025c0e68a90812f172c84885650c2a03ac54487ff100a1f443ee858d074e29e424289910d8617e4187405780ae17642f98045038a3f3c0e6899a80af17cc02281c500ae146c0b9809701b625120f0c045038a3f3c1a680568357182c85141a7896a012c0ccc8c701f5064e07581d481b7199c02281c51f9e015c4a085510785025e02281c50be63f5c3ff87d10b220e941ce86b51c3a096c1b28934808b1be406d8a8f01b61be486686f901b6025c0088045078a2a9433782990d421a8c55c8aad0c86298204bc0970526146c37c802301b610e40228aa5157215f43058aad0d42169c26790a31501025e149851b0df2036c11180451f521a7c1c884a0808b011400881a70445011604b86f901b6088c2fb8193008a27fa0c9c19303321be406d81aa8333064c37c80db0526066437d843906f6070c77084c70b76121400985dd07dd070e3fe88091dce1dfc35d870b06bd066657183691589064e37c80db0526064c52680230df2036c21c86910ffe1d9455c857d14c215bc0958aac83271be437d81970b69025e37c80db0bee088c0c9829303320a5404b81ab8d1a0ad455c4097949a10e437d80970756121485182ff0bf246ca04bcf4d220a20242fc86290efe025a0ccc19300461be406d81e115720d440cc81c306220a320ccc4390d2220243bf87fd0eb21ffc3b28a4d14c20cbc76e918f06c20d7c0d581990eda078c55a41e18326078414ac32100ed078637c80db08721a44404877f0ffa1d643ff876503261bec1b08de306be06440cc852b149a298484c918f0d623fa406d86f9106e07843f542938df2036c49f422380461be406d8a7283db1a7c32c40778f06070c03b84ae83870a349078657003a016a0d3c6f901b624fc2fb8193044629840bb81970bbe2ae20c9c6f901b627fa0c2c3a90949036e0d380db032606141a58a94830b036c0f681a70386064c0088a59152a1a8c343818515160f0c39e41c38386064a115c5250735069e0c981ed01b6008c49b81a7008a29ac00889f71fae20243bf81971fe626420f6c17303d9088e159828c83db036c0c9822304560acc14681ed13210a360dd920f17521bac3c182bb003204f48f786ff0a7610bc233422b83862a2452c86a308ea2a2a0e1c5f5038627da0bbc6870c1630cc0bb41c391262a5434381c28447036c0c9801100460f147eb85f510121dfc0d382b314d627dc3758f5f0f05069e0c9801101b6008c49b8a6b14b2065c2ef418f80ea211206dc0db03260d2c0c980db0566063c0b9851b0be600444a283c31fae124c3ff87d1034e236c2c4834d0ac61a241df41a7873a0e946f38934831f064c00886f9031e17cc1e28205073a0e9430e81a70d423b24559418f8326004412d41858cce124c174854081b7088c114822b0326004437c829b051a061406d8172830b064c008822b044608a414d828d0be6008c37c868d0cba08141ce83a9074a063c0c282930d460a643558f8d0c6e19bc3b584c71d7207d48fb82110f720c22149c38700220a643378a5c830b296c351818505310a362f9829504b60afc287851b078620bc4a284931fae0cc42ef87ff1012378c40687650efe14ac22e81831fe2141c149828d02523ffc8c38bb91f320abc10a42bf8d46) (ReplayFast.packedGroup 6 0x3fc07d80e30961000e01d8035000e013c6e080030aa639147308312807700d4003804f1b8200ec7e580831976006408d90071a5900ee5d68003009e370468a8035800e013c6e0816902d62eb43594007809e37040038d2d006a38f430b811b197612b45d6873701fd001e029806d000e11cc303804f1b82045465d8c3f1f2e366c0a59007004e00ec01f81170006392400880431c82017c2cf85c318b22d62036c3ed000e013c6e08115197630fc7cb8d9b0296014c8038027007600fc08b80031c9200440218e4100be167c2e1869d1575010e21b8042800f045465d8c3f1f2e366c0a5900701a600d471e8007082a04947224007813236c472380071c81017e13b846b1cf1014e724800308e618b400f816e808702dc5e98078806b101461f843d009e37045d6805f006a028c029806d1aa100d60278dc1007610f405b803502862f4c0214035809e37045d680531c7600ec21e80b7217611ec3d18375007602dc0318473175a086403d8e4b04de1f2c01a818b030e391c6968d9b0a76415203dc7730d66154c002406d9c7601b403783191b3638b418088d480bf38c461f805f087a1bd43cb87a70fee14d41168e4b1c5a17942148e4080bf017c718403b88a2113c72587731c8d000e00180379c8a185c09282b68007000c027854d1b81000e0668e431c8e113c1df8003187e013c6e080cb1c6200dc01d8e41086e049c03d82891b3d00ee0658e3100760334721844f077e02bc05984790f4a3ee41de87f68167032c7188063019a390c22783bf015e10f42f28e3d1c5a09740598f99201a3ffc6208189049502ce116825d042a06a40d28dfb0f0e017c05a8189031a366c0728d2c80bf3efc1e5404f83220e2a01dce4b059e018c0668e43089e0efc057826303661e8c3e584a9031a092a001c0031c7e391c02f8e41019a390c723804f007638f2027c3510f4a1e541b3403b9c8201a40628dc1018e38c40668e43077e00ec0278e2c8077012406380cd1c8602cc01d8247143e35aa01dce67007637ea059c6ef0f5202ca02fc0cd1c86113c1df80af00be11f2059c3bf019a390c22780af08f9017e06280cd1c86113c05787a3059a031c05940039c8e017c00140b3816638c202fc05f1c8202cc167ce3101960e8a059c26304ba0eac725405f819a390c227805f0f4e1e947df8fb9067638c406380cb187e370421b80b3059d0cee1df833b187e0f2e27b8456867703141d1405f877e033472180af08f210dc61f80c707a638c2001c0cd1c86391c2278003187e031c0628e3100be0334721844f015e1e8c166c4a907960b3202fc3bf019a0f4c7214003819a390c723844f077e02bc0508063000634b40c687cb0e0e1e8c3e38479087a10dc71e8e411e0a139c29984b906763912001c0cd1c86391c22780af0142027c04d80031b821f24718805f09520f2e7cb8d9a8627049465d405f806e0efc05786e709ee017a093c0371c62018c0668e43089e0efc057809f086e01ec23c8d9f045208b43d18e671c5a12a401a8da51b360c4c71d400380c603347218e47089e000c1df80cd1c8602bc05087a308f210f471e833b024e39121dfc0cd1c8602841f683bf1c8a10041fb8e3d1fca38fa1dfc0cd1c8602841df8e4908060cec71e43bf819a181a1dec22d0757179471640cd819a0e8e6e0838b859a048c15b42cf859a0ade08a8cba8497366c7cb8d2c835f43046ff41518022378a027c25d059d00e61b4814c800b1564293855f000a0544022808504960e8c01c81af0002013c6748cfd087a29e20d7c5590a4e1d0407f404f82a21a34002874108a900e612583a30abe15642938151008a0214002868d0a3e1d048b5804f03d60ef41c584550002340467e8d0319ee06bc01c84371b3e182415b424b8ab200142938151008a1d04125804f08150e8e3a085590a4e00141cac93501e629ea0a8c3ab02a200142ac851f0a1e1d045588a93153e2a141ca848f030a1ec43ea86090c0a2aea0a8c151000a156428f85270e82157c0c88ab712862ac45498a9f150a123c1d1839510b628040e8840a872b1d042ac85270b2d05462af87410ab2149c0028151075622cc3da82fb07290eae2af862f1e7a3c2c341905e814f029c0ff4151986e00146c885991f4a33c45424005884616c472d85590abe149c2138005008a1ab413b8dcb08420e2c4058d51015a1c746ee8151003e268c43b40058ab2147c35887410abe1ab472d8dcb0846013c0f5842107162e7c13b846f000a014c3948da9079508261048a6087330af4086839887370fb47b783e71fa200bc7fc863e87330fb41cc8f6f07ce3f440178ff90c750e6608b8d7080e701cc13cc2790e610e5e00d9022872b03fc1dd80450212165c668439186d216521c6c99d23ce280200ac5f300290b0e33b82c3228a1fb21c3c33708250c7e33283271ce645ca0dcc31f043e0a8c27886d1082e37a40c9804703723ca411a86ff09f90dbe2b991ed1b624142195c65f15010c768ef8eff0ab10b86190821f1ca1074e7328a68836f0bc434182fa80e30e1c31385e106de11ac2c98d0b0c5e16542f280b1036e21cc6fb80710cca12bc21084e31bd609240278ffd05c213fc10c81d30cca00b478a8f570d150b8633284af0492147c2ae82e11e7d06de313846b1ffa18bc03881b701960b640028d64836f18bc2ca8071052a)))) (q (q (q (ReplayFast.packedGroup 6 0x3fc0168f5d009243c40fb8f0b00120d341bb832e809300b4024804a80a701cc12540499e1603fc004803f1eba0bac182834d00920bfc1bb8acf099a0a12025cf0b01fe00b40048f5d060a02341ca91c11bea069413c89f48093020c12181e3021a34e46998d31181a0eb469b402d9e1600b4024837701c501260168e6f2252151c19a402d9e46034c016819f1e160ddc7ae912900120e5c40181f7117500b67858f5d022e44a433180490096014c01683eb08fe1562029c0091e16064c046404b83f202ac88540498342067c78583771eba00fc08b9129001201245e28f9101ba029a024c38f0092096489482148093067c78583771eba00fc08b80090d9a0e3c0ea804911f2020c08681251a4901268f2810d009600040248c6d099a08cc4fc404b8876072447d402fa38237d4128402d88da202a004c02d007e0024268898f109a0a32004c00901d600b2004cf5d13123d7401f8009009600bc08b810d12ee0d3402982251835014e03a8990805f0d6c7ae8f0b007e00b40258f8700120e5c07a8053016600bc4c78ea9035100be793899b1f0e04341cb8f2703ee34e407a80f1005e16942d08d6d18a6360a029c0f11d5202f44c783e70116014c4d28979056a26aa029c10d04022d9c60d404b80122452016c00903ae03fc01f8f5d005a2624086811718f100b601f84cd1325002601f800909a2263c29381e8801300b48b08ea9007e3d744c4899b021a067c004804b1b02346469c8c790b4a168483a8d6d1b0611bc405404b9eba045a017cd811f0e340a016c991064e198c61e802d1eba045c029819f005e095c1dd8d62805f3d7408b8ea91e7a193c1a6804b044100b60168f5d022e067c017811b228e0d3208dc3270cc630f2017c02d1eba045c0cf802f1d7e369a017c101069900b67ae81171d52014c193819f02e200b400c802f0e8a214c6b1841f049902ce7ae898880a73d7401f810d131101260ea8c7919620434059403f932a3aa409a8f0b1eba014c01f880305d637a47fc8aa71492078c1a6836d06ee39c47528284807f2a9c7ae813502360e5c0fb804900a6045c52481e304b22a9401f8d131c05046e7ae81350092014c08b8aa714922a2c55281e30b9e07fc103803f0446046c69242079eba069410341ff9276000403a89fb034a330a029cf3d0c9e16547ae8053067e3fe47b682eb045a3cf43278135017a122c06f900123aa03fc1974053845a012419282a30c5e37f48c58255090209f40294049826a3d7402481f704a607e2024c13500923f84849408d869a0ddc0ff4049826a023426b8049241a18ba046cf0b045a04d47ae808d06ee22ea046c08d083e00bc7fc834c811b03d4046425d83d607dc0fc81a504a7006c27741bd959606f413f86be8107020c497424b93de27c419b8a02845b017453e4135826a3aa455342238242049463341ff869e07fa004c27f0011088683a841f0b2a089a10ac193173e107a09ac59b1eba47ec7858f5d1492078c09a836d1f82085472f8d3b023e371209ac8d915563d7452481e3026a297419b8e4f042b173c0698aa4826b3cf432786531eba29240f1889f0d7e465c67d8135040e17542e78a7d154a164c82c8720840f397c0908d3a840304341e884d1073635b47c38cee83f70f9c1f4803103f507f613583e283e314948da86db09ba11c4249854283d71dbc1038201194107760088690835f06bc87640e38aa6038a0ebc99301e624520dac3a5044506ce0698998835326344cc899b05de17341e883991311013e33b804e834b0bac1294081865202020c2c5170309062e28d818a833b17dc3b8418d89aa06720c5c5f705a10626199904e82f30cc4140416f856601640fe416b80223f5a0b4c21f0c9a33ac06a413d9bd204f205bc0b70df102d60be80b481ab0c8406a413b8556196a07ec2c706d21be2056c8290441021e280800280f70714022404185e6000a01bc57d184a14f403d80370e5a068489680ac806f3b5c244807b006e010429e907680f700dc29e88c101fa147c05580a102763b5c22f846308ca01ec043413b8a7a03f428f819f085e021a01bc53d01fa147c0b4858302761414217851f0a7a03f40b485830276141461283250d66191c365803703ae0b9c39685e505420b9476b413b893604ea0b4c51f2376192c78f414b8a2e40948368604827318241b74127a16206dc34e40fb861e1f6c2e34005800a189a072c5f70f99038e2aa8549000a18aa069c0d31cee18a4317848902dd034e2b68e770cca034c07190a3052a1be42c98485075e0edc038860d03d6368c382851f0aba475c27f8bbb04e60b4c5df800c81c7038c069856d0cca164c03888990a4a475a071c1b501a615b48be8e770cca1be42c9807120d622646d1852506f633cc8ce91a102f20c34306862509263594382835504ea2eec13985610cb60b4c17185e71929037e8b386f881a71be42b685ef0482287a066d16d207d03160e08044816f0de48d040b5a2f639ea059d1e5131102be1c68baa814715cc1a440998b2e09c2041c0f3148d01ee1ac80df0ca2077202cc56d00b2073c0e88139086200ca03cc3a11fe101b60a6860923160da202fc3310575014e1ae81f0809f0a3c021c3331d2900fe4ca81c913f500ee2938044806f14f40eb82830d9500d640b84b70ea1000e01b80031c86013c2ab8dc0800f) (ReplayFast.packedGroup 6 0x4e434386690c8e015416d80870f22180c09d85450c2a364c522413b94e6293441b8a60810f015c49f8a8f154a0a6c4ff405b8ba206ac02a4003853e19fc343868500b6000c55b405b8cfe2a4c5548685157604e4343814b00b62a12001cabb0ae2000a02dc48515760bcc02d80868273034c33f8a9f15361a1c01b864700ae06ac2938efb00aa1adc2eb8987036a081209ac64f0ca61bac36086fc80c7182c07e81e500c504b6069815282371a848d640f7926e03cc54440f586a601c48aa40e38c521b2413486c680070bcc001805b80b6267206ec57323da182475490511c2602c206dc0c90ffe004432e87e1078a1a8455940c9819200440ee866f1fae2aaa064c1dd186611640fa403583aa0112002c0050069031600290fa817b001436940b7800a1c1a059c0050e0502ae0028ffe814f00143e5409b800a3f4a04ac0050da9024e049857b00aa00444c781c9012a02ac1bd40938136199c049803b0af6015435980ab018a029a049c093038a026c1bd80a70af60154055c5250cce00443468a8713ea0ca40758735126a29a427681d30259029e2fa80f68137004404aca7b0a7e29e2049c57b029a47b430481d50436090431586ed0f1500be175802e812306d412f407b90662aba03cc6b511122aca036c4df001101a60678ab280cb034c55640638c1602da030cc23036e0b2a02dc1e314a1016633b8fb480a70c8c09b84990ada037c1c8809a80831984621400b9526250c03a8a00800b001402987ff00b20184427806100a620843ff800500b60d6c34686710d22018c19990710bf2002c2cd85a100ca468456580408017014c3ff805b000a3b843bc875b0016024c04886010fca3f0c0f382c100cf047c1b04065800a014c3ff909110ad018e03080cf10c1018602987ff000a018403286710d22176403180d31225018e002805b00a61ffc03286710d2217742f188ab0ae6018c410877920e202542fc86fd05ae21b2032c061000a014c3ff85e31156232416b806c80c3001402987ff0bc622ac030845880c7018c44080530ffe1d6c002805b00ce21ec338918f1d0e1a441018287233e2182031c06300ca019c02d80050cd63ec42fc80530ef201e2031c0b300a61ffc0028fd70bb2214202cc1dd0cde2272029c06900b2014c333874b000a018c03388650f22034c45385f500f608f2034c0590456014e029889080b31d9402d806500ce22045dc856f060e22d443d832d07ad014e3cd874b000a1974034806300ce029c44b851700a6016437c88750bee08ec22187e1050e11cc34f8e23122501663a581c501562192029c0530df2229a029c0bd0f761d9402d806100ce229c43d80531dba016444040bd8f761d9402d806100ca019c45380530cca15b40e881cf02de1c444408bb9116a0c24343813a8157018c0338824814f1e6c053889680db00140b580050bc60f64455405b90960014443805b0046178c03688aa80b7221c3ff80d300b602ac0f988a70e96018c03388650bea3b1411e40ab914e225c3cd8891014f01a403185f317b9016e3ff80a71cfe02ac10988a700b60dea055c00500fe229a053c7bb00a5016e0028011064a21942fa88b5017a0f12029c06500d2225c26288a0800b014c443800510ca212c02d81c90165016e14780ab00c6019c11b81970e8e1df47f94005800a016c05380bd9142145441740a7916202f433f800500c2019403480a70a4a137c380852b01921ef427988a08193016c029806500c61cac06d8886814f019403480a70e463d0c06480051141029e053805b00ca018c06dc0db105d032626284f50922240205ec0d3000a22840558005121e224406480bd12161454032806301021cac06dc19702a9032603280690922014c03182df032e221a05ec05311c1001601b80051169020632f84c0800b014c44388b1000a0c8428f8fdc800b1a7c458805b010220d428f806101a6001446b88cf0272234c38d88aa810301940338bb90ece1f4c45880610a3e00140598139111a020444840b381a6229a055c05b105d029e029888680b7016c45840a18f3e1da202dd1c300a6016c2938061000b138c791848505b2001202dc05b110e2234432806301a6229c75488ab0aca17340b1884a81031814455405b898e137c8a18323112e2274440848d0d46034c45383571121014e458800909be225c3318053174620ba029c0530e4e1ebc447889c80a71464032806301e6055a019c655092e124c24a805300b60204019409f89a60434386408f8cde023c2658b9a81370ae418d408d80a60762045c2a3055e0e02042c25b14c901ce0e2857680a700c42bc8052809301bc0244053843a0122025c2a304c901262f585bd0bdd00fe0f5899c805b15942e780da803b027c04d82a706ba388a00dc8fb087607240eb400980360024292802d01a63afc18540098012006e3318ba280133d7408b8ea9005a00247ae801b1b620fa40fd8f6f07ce3f44050801d1f2203fc02e81be803703fc016803f1eba006c1218a8309a231e40868a4e80373c2c07f80091eba0d341bb801b05d60cba00dcf0b01fe01241a6836d06960ddc00d80091eba02348e081bd06220694029401b9e1603fc0048f5d0e2e03247c8801b03ee0232024cf0b01fe00b40048f5d0092012c1828395069a0ddc042825d0449012e07f90f1067207dc063832e8093)) (q (ReplayFast.packedGroup 6 0x1d64773876500f6015c64c8641007a05e451f83330cfa297204fc01700f201ec02b8d490152015c2fa85f3076200f4505809f144502a600b8079006e003c02b807b002602a43c88a59148a027c54540a98bae0e9428982048147019403c8057007a0d4c34682f900f6004c2eb858b1d11021e17c868080f701e400985d700ca01fc26d8ac900f501fe00b80791a92015a03dc68f0dee1ffc3e88a6b074a0d142c8407980ca29cc5268aa5013e298400b806500f21d840134079949a004c26d803100f21ffc3d6807b153627fc0c68a8e80f7005c0328d49004d01e657386e880df124c290804503b6069a032c01300fe26642ee810b025a01fc55c8fd70ffe1eb400b8325095e003c03f80eb151e0e4c54d404f8666013c8ad8238805f0d1c118400f805e29c4057800e805f0194017800f1496265c897806980ba004a017c99700d20af4054832900de166c01785cf03c6003c03c8ab306660d6c8ca8e4f06a61bcc10f8a99151a07bc2f983a90bf203ea037caaf001e371c419406993fa0af44cb871f06b6003c178807a801f01a4558800f00de028c114917315ca038c580808717021b8c4f04087956201bc06a800f014608a48b980e315ca2c041568b230666053410880870605028e00b80a91a9201bc8b98a3880df005c0548d4913fa2ac406a800f015a292c53889970bb20a3c0e480a300dd02b600b80a90f22297a007cab1019220243bf87fd1dce1ffc3b2801101aa02a40a180d901c602b45098a0d0bbe3fc402f8ed30306098c05f845d016602ac1178719001e06c40979186815b2ac406480d922e62ab405687ff0d3e261c86340e3802e1e4405440ad81c6035453880d913fa2ac405480ad03820324404877f0ffa3b9c3ff87650022050c2fa8a5f155e23342ef8ff100be3b4c2fd8fcf0336085c0c1828b016502b635a8aad015a02a2071c0170ec202a206cc0171a9202a2059c33122960c1c158812f1f2602ca06acab100ca035403f811301921ffc3e880110152465454c82c915190356558806500fe00440548aaf03822a6429f8a8c819b005c0dc88d081473f5c3ff87651a12028c6c640cb873a0e9404b8012802b19dc19b8539002a1fbc35d80d9058902de404877f0ffe1d948af8ff10206452a054c0650152015c008806902621a7c1e183f5151902a60548013156202dc09340c7802e1cd205bc0d3155a02bc558812d016e0f0c54685f301b5028e2fc80a281730ea41dc8184816f02bc558805700c902be0358013015301744cb4093802e1aca043c337055a1d9c3b588010eba209c57380b916f501be7eb88090efe083c89a8b2480d7138c0044027857a015c5398027008700c402280350c1600dc1bd8249048a041c0f74027804e0af402b8ab8804f009c02182870c52009c02182870d1a182472d837c808719c402185f90d1a0aa415e90a307b1009e01383330ce21a444068de310121dfc1af826308ba21040c18029817e18043ba80b6804f0ccc0148287004e3d544064029866619c436f80278b361a341be90a30bf2174400983330ce216ac74a40178052005c33286670776004c0358026802f121400b4029802e198c33382dc802f18bc33380170cca0eec014406b881e101c5eb4029802e004c331866708aa1394013cbd508122f9200bc09300d6009c00b806f0052199c6c49183010e0ddc871900702022e4408e8b8e810f005c037802900d636248c186651cba008c043409381520a9c065866305f62e9c0918093022a2e4a054c64922fa0a62049c3c1172d021e332866303aa02ba02dc7090fc1015619883ce802b19d419b8f4a8027004c53d80a914fa123426680d315020d5c53c4013802a2a0c7658012804336ec08e8d26802b0084066898f002a024c2cd8a69054613c46f888ba802b263c069832b15020d6c339809300b629f4043805501c61ac419081d3002a29e2043ca7d098e004c0698a810b9e1594049805501c60ca426f8395027e29ea02ac0d306562a041ad86730126016c02a8a43010e074c36c86bc810f004c3318735056606ec3c18ba9018e059a02ac0d306562a041ad809300aa0af40f18333010e0b0c52b82ab0f060a7406a40e38026198c29784af14fd0336069898f1502173c2b2805b01a62a040e280a90db21a62049c0d300b602a4540898f005a27d202dc05b0126015428780131fba0ca41b5405581a60152049c05b150e03f402a405b80b627d428780130cc63bec1c140878aca0cdc156867303c6173c1c382c30eb61d7c14b87dd097a16ba02dc50f0026034c5408565131e173c02d90b91fba29a419183dd02c6053c49a405b80b6263c0698a81010e0d6c0e981ae810f290c009850f0cc629a43598327126a14641278a7a80b7263c02d80d31501016e28780131bfe1c7c3e78759070e29a485c8a56804330bc009c0d315020154542805b00fe0084009866702d215fc53c8a7b015220ec53e405b950a034c0498a8080272a04009879100ad00ee004866305460c9440340318006182c61980e28007191c32786870272000c01881351a92015c09680d314e629345528a610996144441b403181a6000c09c868500622a9c548808f156900c6001812d006e193c323860b233a17a402d84851c460754066803b008a10cc359803107f9016e327860b0bd210948ce82110006016c0968037130e) (ReplayFast.packedGroup 6 0xc400381ed021600e401480248073001c32e83e100b500a606488090efe007c0038028806b00d4009805d003d00d60138033819e0162018c07b004f001c0698aa5000e034c0188027006624fc55c8035001e147c063800701a600c4013893f00662ae401a800f019202a41928a7300462ad43368a610662070a01ac0c90ffe1eec00385150a5e0544790832d02560822019c03102ee009e003803301a6293455c812d004d00ce069804500ca00c4011801f000e2ad452680270dc60334530403181a600d2011c033003e1a34018802305e605348e084f8806300e4018814d007a18240498e7b06ca011429180ba806700cc344803105ae03e40ea807b008900ce344817f0066053201ec24506520112019c0870152091402240318ae636440a680df016a4002014c8cd13fd00960038a72803f001c0d9401180c600a2003c65d003e001c0648801006200442498024800f00c40088493092a19540038057009200ca008c00700220102012c025001d004602f80c90ffe1f44008801f0be600c40e28591073a0e946f38012803f00c4003822b0062001c8ca8031000e00f400f8a6b03e62964007805701921ffc3dd8a95151624dc1e18118807b007c0968a6a803f007c0188007152a05dc8ca8056803f007c0038fd710121dfc01e8087079a24da01eca59006208ac003401f806215ec00f8011052a00f2018c0070062010604380568063001c043803100be0714544801102ba03243ff865d0be60352018c01101921ffc3e8805f038a00c40038053010e2a5406487ff0086017c0e280110fa2014c53587fd1dce1d940338a5902f201042c684850121019e003857b06420acc5d480a90279017e00380870089010e0118007064a010c54485f301520312021c1c5000e004406487ff00860ea41e38a91002e159407b82f51515010e3e8858d0b2215942f983c71521010606488090efe3fc4856805e800f044c00340378a0a003a00acd65001d001e0218041000e005401b868701390106003857b007a010400a40598a4e024c04b84dd0e7246d40b28be117120c7432a90370bd1010601880370d4a03b48da84691a16379a00ac6150cba00540e08067008227cc535805914e9019e32e8a9514062af402cd09121b620040714041800e010402c80970e7246d41ce81910a56423c0528a63149e00442ef40598af6004c01e85d709b60e94064908f1de21ffc3fe8a630eca3b9c0bc4041800e27dc52c8a91066242442e58fcf21b606bc2ef80591bc620340e581c7032a066c242845d0bfa004c05b80ab073e0ac405e40158c2a001c00a8a6b14b22a5454483310082004c2eb806713210106198848500b2136400885d90b9603a45224015811e005453683410752004c84782d714e9005634f80070cba01bc3bc877b0efe1f8440080410192296c00a8a46811f2a840478aaa80df001c04d801100de0f1428b89f881371a7c2bd803d05ae026c52d8a3f14c6145c85a409b8b563fc2037c007002203241e287ff0ffa145c3e88ee714b60cc47698ff100be177c02c845d05220a2c0c184850136004c3f486050c01010e02b80c90ffe1f444008011008a07140ae80430be616441d4806f02e6431c4fc406f8be61974071404380ae004402281c502ba03243ff87d10af6185464d89f71522431c34483c302b605ca003c07b0af6010c06c8007092615ec02290cb00de066436d4007801e001c02b80c90ffe197449286150235001e06c8057002203243ff85f50fa215ec02281c50b220e74003806f0786036a003c52509ba0ed4003871281c70e741d2870f00263b2400740d981b217d402b8011008a071406487ff02ba197406a40d980ae004402281c502ba03243ff857b14560cf406c83c912520dfc51140d98d6e3e3206ac1730fc1019e7eb88090efe43b44fb40598b6a0f146f181910a1e3dc2029c5f3020900a637c8e7701ea014c8b94015866619c415680d500ce1d748c782c5103e005402c87ef0be209b43b58765104e1de47b08ff108ba00a200ac67100ce1d748c781df10020ccc15682c515ce0354287812901b2003c071852b0972141c3288655154e170400a85f9029244aa071c0a50292005206cc3330eba0b14274811f0149019e19987671046019c7bd8f6109d2003a06ac33301aa003c06c876710463dec2748f6081b3035400782ad0ce21a9c32e88010eba1a448c7859d0b421f8c275805881ab0ab4199867100ce20043ae8ae70d22463c16285a1023e44aa033c3330a1e1d9c4118f7b1b1a3d841528129042214ac2fc8620802b0ab419982c500ce0ab43bc87770eca3b9c00a40c58062261c06d40bf8992004a051c143014502ce19380928147184c05140af81a60eea056c037001d005e00b9140813b005c04e40a9802e12ba051c0171ce5027e00b8ba2810f005c6a4407f802e0b4a03dc0170f2101e600b88d080cb39dc72e403d80f2004c032868d007a0eec03d84d5074e021a03dc03d148e005c346801300f201fc01e83bb00ca0be4018807b00ae0ccc0da8e830f220d4a03fc03d00f200c400985d7163e1a543ff8aa107922a5201ec01300f2175c04f80a31fae20243bf87fd1dce1ffc34f849d00f6015c0a1803d00fe29140c4833320e211744fb84db218e21041af82ed018a05ec28e403d802601e42eb809f01463f5c3ff87d10ffa))) (q (q (ReplayFast.packedGroup 6 0x34c00b4021802200da00bc007013a012c00b800b01d6019a00bc00b01d6026c067809d000e159473f807700fe1a62005c00b0056034c00e81d50136001c0048021004a32d40cf8009018a08342428ca5002e230a010c0d3001600ac0cf801d03aa026c83a8227022a023c010400b81fe00ac00e800900821cbc00540419cb6034c015801d03aa026c0048071077603fc654402b8082012480b80cf011a00e40448045066200ac02c403b819e00e402280ad00ca0152015c0ad019e000c01c8517005614ac01d4089819e000c01480ad01a6001c03d807f004e1fc43a380db00b1015619880550d7a06447b8402d805a02640734087819a034474540778d4201bc052807880a30bf403982928057000c01c8517011a02b43e687af0fe21f54015805100f6019408885f90a4e023405680b300920e8477e4065800600e43398677013a0a4c021403b811a203c77387ed0d7a010c3398293013900ae069800700560124004809b010d00ae040833100f60112010cdb7023a348a00fc4470055003e18b800e8037028c03c401999ba00646688f6f0192334a00cc0bd0176335c7e88cd28013027c00480190076027c00481d701a623ec062801b03aa23ec1dd80911c4d00660358064802f067c293832702ea23fc10c80ab054e005c0b68fa3003201ec05a40098a4a02cc0788009003e137436d8497200e03ba00fc06d00120074067808901a6026c0ea8c3b00d2025a004c06d01a6007403380070a4a007c2398483090a017c02c81fd0172022c004809d06fa02dc2e3911100250026036801d01a603c403b86090b86031c2a582f70136075416a80210e920024712401f81e2007c036801d01a6149402f809b03aa02c41be809d057e02dc71440c78a4a15842ad91db069901de1b9837a803f1ce403b83770c59002600f80dd0011002e0058000806f029401b401f890a034c00380c500490026004809d003e002404e83b30096001a00fc0c70049002600480df0366007c4cd40df818e037a004c4190d2e00248a640df818a034c55a406180da018204cc42523da0272047c05901a6001c045808e80c7034c83e8007015a11cc242805900ba21c2028c081009201cc06f805108e600a403f8027019e034c2428483091200e400380590016375c02e818b0f421cac0ac815500ca04a4031801500be04ac297804506863152028c081009201cc02c800b00a214943a1855d044a034c003808b01320dcc04940999892076c04d8c3a80a3002c02882250131014602080ad00fe02342af84c700ca014402f40df80e600a4013819100b2034c00380df0aba157c0518525098e01040478d050f621f543ce819d084a47b404e8dff0049037e069800700e6002c02c80ad00fe0234239848500ba21ba056c69f0d4202b401c408180e60164014807f004e033c0698039000e1a7c040874f01b7063c01240d9819e00e2009c411002503561fc801281a30fec00940cd880a004a065c40d002503261ff8012818f175400940c58bb6004a05ec403002502ee1f980128173134400940b787a2004a05ac4e70281003e283800e815714ec00740a9826e003a052c521001d028e28f800e810f17cc05c403b8076007203bc0cf03e101ce067800380e617e403b8003021d01de02f804501a641f401c869f003a0234043807f101e3ef402487e1104205e43f887d50662001c33a8f4f0a56016403b809d070a004c8da8025011e153a03bc059011a00e434f80d320fa021c03f87f10faa001c16b801307ca0092039c01d0092034c83e8039014601cc0438076810b144c02c4077808a0cc434f808d00fe009c4078111010a1612039c0d3000e00e434f808d064205f4063807b06f602742878077011e159403940a38146007402480d320fa00e404680a9010e0c8403f804506620442051d0210071023602c85f301a6001a023c047000d022e06780ca80ff016428d802680fb0ccc4d3405d874a004a025c5cf004900fe0a6809c8007000c03d832104f642540a2862e8007000c190807b04f6007401f400381a60c840018c1f0c69000e883837b000500fe19080a900f6034c1708de900ed007600e801300ba009200ec01d007e086c6fe81e0808f17cc02c403f803a0c9415180d304aa094402383710146023200ec01d007e0a8c192825500fa2dc4045804b04a2024c6fe80d30372105c0c9808d1bd23ddc2bc807f09f608d201fc3c71be2121c151862b064a024c6fe80170a4a1ed403280ff01a2091c01f4007800e2ada051c0070145002e003800a807f001c01f4085800e021204cc007013102760038aba8137001c1c64097800e1d5a047c007222901c6003810880df001c3704067800e187a032c0070b2d018e00388b280bf001c554405b800e289a02cc0071525015e0038b1c80a7001c4964049800e29da022c00714c9010e0038a508083001c54f403d800e285201cc007157d00d600389508063001c51a4029800e2802013c00712850096003899c8047001c4dd401f8b9a004a008c493001d001e01380870022033c0038ab90022008c0038ab5004a0044018801f000e1b8c5304025802200940038a4c8023009c18f80250022009a012c0cf0062009c012856d063e0e442f785eb0b6e01c2012c0cf0062001c0f680350192200432e8a8f004a283c1ef80e4804b033c06487ff006a) (ReplayFast.packedGroup 5 0x21c00183e6801f008400880cf133e149c64a81470a9a336c00b852f001d005e03e80168043033c03d8020800300b40004005800a00ba018c005034500b600281b6805700141a34001a1620002014c0052279009e2718000804b00145364023800a24ca010c00506a5007626f8000803744bc0004017800a29ba00ac3571321003e19180a9001d004e62c8000800f000400984df09c601a406980068027000474e82e9024a335c7c381211a9900467858000801701840004009800a0bc2003c3bb049a3a32002c00100d600140578001000e0bbc002809f01fe0024034899500162624086811718e5001e002809f01fe00240038cd100d2002e002918c800f0004002809f01fe0024419806913363dbc4ca80b719a500160368000800720cc000c0d30002021406c800100be008403d8047002e001c32f81ad0089000602380cf0006002c00080330016004400b80d90d3e0004003865f00fe1aac3bf872b0db61ce4078819106c60a1c0028ff3012e056401340058002002c8da852b01b2001c32f807f006219d437285f90e990006067801d0036002c0678039004200ac00180290046149400b8093000201442b9809b004a013c02140018016008402f80b9019e023c02c8039005600740378017000a001c04e837d0b8e142c3e787d70fb23b9c3c9877f002a004c1b0815f02c2048c21f80008057002c8ca8066804700740224021803a01fc0058525002e033c003865f004e0234001802900c600ea00ec07300f601fc003865f015a009c02c808f005200b40124017802e012200ac6751e9e14ac2978014800b00140058033000a01ec02f8045016e02740288059000e01740678039000a01ec022801700920cc402f835300860be4741810d23923fe46a2400580e600a40138059000e002c04580d90d3e0074033807f000e197c01081810fe200b443887d5089a030400283150422099c05387a30046171c01f4023889a418c06a402181b21a7c00e806700fe001c03a865f002e1aac016887101ce1dfc395844d071205540ac818701ae00840e581c7012a00ac1b180228057098406181cc8043197c43880e1047e15dc06185671a81007606c801d0d3e019c00b807f000e197c00587f10f3a0204537803500ae19d484080750d7a14ac0458021084a111200ec69f00ce005c003865f007a016c09980528037005c01c80490662011200bc0cf002e00ac00d4017802e0074149801d0016149400b814d23da02cc108842500b200e402280290086009c0478d8d01420672015c01d0016149403c803700be005c16b80f90d1200aa01bce7f001500ae01c80450086009c19b820a802f)) (q (ReplayFast.packedGroup 2 0x4c08b8003000e004400e800501fe033c0068147005200c2003c011003a001407f8027019e00642d980830666008c0798024800b0014008802700d10016002800f000d00160108011019e155c03d8004801f00840088027019e003c01580cb1d11003e01080cf00220074013801f001e43fc83a845b009a) (ReplayFast.packedGroup 1 0x580cf01a6000400189931332267c34f8995017e123400a40038006006c03440038012000a000c0010007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28132 : (runProg 6 (evenMask 217) (s28132,get4 s28132 0) p28132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h12 h26 h28 h30 h64 h76 h79 h84 h90 h102 h107 h112 h116 h117 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28132 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),(R (R Z5206 u26 26) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1829,Z6897,Z1829,Z1829⟩,⟨(R (R Z2848 u53 53) u56 56),Z7495,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z290,(R (R Z4259 u26 26) u90 90),Z290,Z290⟩,⟨(R u71 Z1174 71),(R (R Z5357 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2062 120),Z7056,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3046 121),(R Z7721 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4555 u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1461,Z5560,Z1461,Z1461⟩,⟨Z2334,Z7167,Z2334,Z2334⟩,Z3385⟩,⟨⟨(R u7 Z713 7),(R Z5067 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1658 u128 128),Z5823,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2566,(R Z7288 u116 116),Z2566,Z2566⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1062 117),(R Z5258 u102 102),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z1869 u68 68) u116 116),Z6920,(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R u117 Z2866 117),(R (R Z7529 u28 28) u116 116),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4283 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,(R (R Z5381 u26 26) u90 90),Z1222,Z1222⟩,⟨Z2157,Z7082,Z2157,Z2157⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7764 u28 28) u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R Z4919 u84 84),(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨(R u126 Z1535 126),Z5609,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2380 126),Z7204,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3449⟩,⟨⟨(R u112 Z804 112),(R Z5088 u84 84),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1717,Z6269,Z1717,Z1717⟩,⟨Z2620,Z7337,Z2620,Z2620⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4088 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R (R Z5314 u26 26) u90 90),Z1103,Z1103⟩,⟨Z1945,Z6965,Z1945,Z1945⟩,⟨(R u57 Z2946 57),(R Z7591 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4340,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1362 u28 28),Z5419,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2210,Z7103,Z2210,Z2210⟩,⟨Z3255,Z7823,Z3255,Z3255⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4947 u26 26) u90 90),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1580,Z5671,Z1580,Z1580⟩,⟨Z2441,Z7242,Z2441,Z2441⟩,Z3519⟩,⟨⟨(R u65 Z854 65),(R (R Z5129 u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1762,(R Z6534 u28 28),Z1762,Z1762⟩,⟨(R Z2661 u116 116),(R Z7413 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3752⟩⟩,⟨⟨⟨Z194,(R Z4187 u84 84),Z194,Z194⟩,⟨(R u7 Z1137 7),(R (R Z5334 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),Z7026,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7637,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4435 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1385,Z5468,Z1385,Z1385⟩,⟨Z2282,Z7141,Z2282,Z2282⟩,Z3337⟩,⟨⟨Z686,Z5001,Z686,Z686⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5715 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R u112 Z2506 112) u128 128),Z7267,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,Z3579⟩,⟨⟨Z919,(R Z5166 u84 84),Z919,Z919⟩,⟨Z1803,Z6670,Z1803,Z1803⟩,⟨(R u117 Z2757 117),Z7468,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z983,Z5221,Z983,Z983⟩,⟨(R u4 Z1834 4),Z6901,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7503,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4264 u26 26) u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1183,(R (R (R Z5363 u26 26) u90 90) u102 102),Z1183,Z1183⟩,⟨(R u120 (R u112 Z2076 112) 120),Z7062,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u121 Z3059 121),(R (R Z7739 u28 28) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4592 u107 107),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1472 u30 30),(R Z5587 u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2345 u125 125),Z7175,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3413⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z5868,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2581,Z7295,Z2581,Z2581⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4052 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R Z5267 u102 102),Z1076,Z1076⟩,⟨(R Z1894 u53 53),Z6926,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z7550 u116 116),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4292 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5388 u26 26) u90 90) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2166,Z7087,Z2166,Z2166⟩,⟨(R u62 Z3191 62),Z7784,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z599,(R Z4926 u102 102),Z599,Z599⟩,⟨(R u126 Z1546 126),(R Z5653 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2393 126),(R Z7213 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3456⟩,⟨⟨(R u1 Z817 1),(R Z5094 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,Z6326,Z1729,Z1729⟩,⟨Z2631,Z7364,Z2631,Z2631⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1113,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1113,Z1113⟩,⟨Z1977,(R Z6993 u28 28),Z1977,Z1977⟩,⟨(R u121 Z2951 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4367,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1368,(R Z5434 u107 107),Z1368,Z1368⟩,⟨Z2244,Z7122,Z2244,Z2244⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7828 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z656,Z4960,Z656,Z656⟩,⟨Z1588,(R Z5678 u107 107),Z1588,Z1588⟩,⟨(R u112 Z2484 112),(R Z7250 u28 28),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3525⟩,⟨⟨Z877,(R Z5136 u84 84),Z877,Z877⟩,⟨Z1766,(R Z6554 u28 28),Z1766,Z1766⟩,⟨Z2665,Z7438,Z2665,Z2665⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4200,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5340 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),Z7040,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,Z7661,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),(R Z4480 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,Z5498,Z1391,Z1391⟩,⟨Z2299,Z7148,Z2299,Z2299⟩,Z3352⟩,⟨⟨Z692,(R Z5006 u102 102),Z692,Z692⟩,⟨Z1635,(R Z5726 u102 102),Z1635,Z1635⟩,⟨(R Z2530 u53 53),Z7272,(R Z2530 u53 53),(R Z2530 u53 53)⟩,Z3595⟩,⟨⟨(R Z941 u3 3),(R Z5182 u84 84),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R Z1816 u107 107),Z6885,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7472 u116 116),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3874,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R Z5236 u102 102),Z1023,Z1023⟩,⟨Z1839,Z6906,Z1839,Z1839⟩,⟨(R u120 Z2856 120),Z7515,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4271 u26 26) u90 90) u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1196,(R (R (R Z5368 u26 26) u90 90) u102 102),Z1196,Z1196⟩,⟨(R u57 Z2095 57),Z7070,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7746 u28 28) u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z519 u3 3),Z4648,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1485,Z5592,Z1485,Z1485⟩,⟨(R u62 Z2354 62),Z7183,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3427⟩,⟨⟨Z758,(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),Z758,Z758⟩,⟨(R u65 Z1695 65),Z6110,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2586,Z7300,Z2586,Z2586⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4060 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1086,Z5276,Z1086,Z1086⟩,⟨(R u117 Z1914 117),(R Z6936 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2938 57),(R Z7578 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z4307 u26 26) u90 90),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u57 Z1254 57),(R (R Z5395 u26 26) u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2183,Z7091,Z2183,Z2183⟩,⟨(R u126 Z3209 126),(R Z7801 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z623,(R (R Z4938 u26 26) u90 90),Z623,Z623⟩,⟨Z1557,(R Z5658 u102 102),Z1557,Z1557⟩,⟨Z2415,Z7219,Z2415,Z2415⟩,Z3500⟩,⟨⟨(R u1 Z828 1),(R Z5109 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1746,Z6430,Z1746,Z1746⟩,⟨Z2651,(R Z7386 u116 116),Z2651,Z2651⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4135 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u118 118),(R (R Z5325 u26 26) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1987 7),(R (R Z6999 u28 28) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),Z7606,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z386 u68 68),Z4376,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1373,(R Z5445 u107 107),Z1373,Z1373⟩,⟨(R u12 Z2251 12),(R Z7129 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3318,Z7839,Z3318,Z3318⟩⟩,⟨⟨Z670,Z4989,Z670,Z670⟩,⟨(R Z1600 u79 79),Z5685,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u112 Z2491 112),(R Z7254 u28 28),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3545⟩,⟨⟨Z909,(R (R Z5143 u84 84) u102 102),Z909,Z909⟩,⟨Z1773,Z6602,Z1773,Z1773⟩,⟨Z2674,(R Z7449 u28 28),Z2674,Z2674⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4220 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5344 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),Z7044,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),Z7675,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,Z4494,Z440,Z440⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5522,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2318,Z7155,Z2318,Z2318⟩,Z3372⟩,⟨⟨Z699,Z5030,Z699,Z699⟩,⟨Z1643,(R Z5759 u107 107),Z1643,Z1643⟩,⟨(R u121 Z2542 121),(R Z7276 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3610⟩,⟨⟨Z961,(R (R Z5194 u26 26) u90 90),Z961,Z961⟩,⟨Z1820,Z6889,Z1820,Z1820⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7477 u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1049 u53 53),Z5248,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1855,Z6912,Z1855,Z1855⟩,⟨(R u120 Z2860 120),(R Z7522 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4276 u26 26) u90 90),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1207 u56 56),(R (R Z5374 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2126 121),Z7075,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7756 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4910 u84 84) u102 102),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1497 u125 125),(R Z5598 u102 102),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2367 62),Z7198,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3443⟩,⟨⟨Z772,(R (R (R Z5082 u26 26) u84 84) u90 90),Z772,Z772⟩,⟨(R u65 Z1703 65),Z6209,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2612 u116 116) u118 118),Z7314,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3670⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4074,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1098 u30 30),Z5286,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1930,Z6948,Z1930,Z1930⟩,⟨(R u57 Z2942 57),(R Z7586 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4322,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u121 Z1279 121),(R (R Z5407 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,Z7096,Z2196,Z2196⟩,⟨(R Z3232 u64 64),Z7812,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z644,(R (R Z4942 u26 26) u90 90),Z644,Z644⟩,⟨Z1574,Z5664,Z1574,Z1574⟩,⟨Z2427,Z7223,Z2427,Z2427⟩,Z3506⟩,⟨⟨(R u65 Z847 65),(R Z5122 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,Z6470,Z1758,Z1758⟩,⟨Z2657,Z7405,Z2657,Z2657⟩,Z3733⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),(R Z4170 u84 84),(R u12 (R u4 Z156 4) 12),(R u12 (R u4 Z156 4) 12)⟩,⟨(R Z1128 u118 118),(R (R (R Z5329 u26 26) u90 90) u102 102),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1995 7),Z7022,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z7620,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4404,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1377,Z5452,Z1377,Z1377⟩,⟨(R u12 Z2258 12),(R Z7133 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3325⟩,⟨⟨(R Z678 u30 30),Z4994,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1605 u79 79),Z5700,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R (R u112 Z2501 112) u128 128),Z7261,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,Z3572⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5152 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1790 u3 3),Z6638,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2681,Z7462,Z2681,Z2681⟩,Z3783⟩⟩,⟨⟨⟨Z269,(R (R Z4254 u26 26) u90 90),Z269,Z269⟩,⟨(R u71 Z1167 71),(R (R (R Z5352 u26 26) u90 90) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2052 u48 48),Z7049,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3032 57),Z7712,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z484,(R Z4516 u102 102),Z484,Z484⟩,⟨(R (R Z1445 u76 76) u84 84),Z5530,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2325,Z7160,Z2325,Z2325⟩,Z3378⟩,⟨⟨Z703,(R Z5058 u84 84),Z703,Z703⟩,⟨(R Z1654 u128 128),Z5782,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7281 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3615⟩,⟨⟨(R Z968 u84 84),(R (R Z5198 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1824,Z6893,Z1824,Z1824⟩,⟨Z2825,Z7490,Z2825,Z2825⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z977,(R (R Z5207 u26 26) u90 90),Z977,Z977⟩,⟨Z1830,Z6898,Z1830,Z1830⟩,⟨(R (R Z2849 u53 53) u56 56),Z7497,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨Z294,(R (R Z4260 u26 26) u90 90),Z294,Z294⟩,⟨(R u71 Z1175 71),(R (R Z5358 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 (R u112 Z2064 112) 120),(R Z7058 u28 28),(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u121 Z3048 121),(R Z7733 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z491 u90 90),Z4560,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1469 u30 30),Z5572,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2336,(R Z7168 u116 116),Z2336,Z2336⟩,Z3386⟩,⟨⟨(R u7 Z714 7),(R Z5068 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z5831,Z1659,Z1659⟩,⟨Z2572,Z7289,Z2572,Z2572⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1064 117),(R (R Z5259 u102 102) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z1870 u68 68) u116 116),(R Z6922 u28 28),(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,⟨Z2868,Z7533,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4284 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1223 120),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2159,Z7083,Z2159,Z2159⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7770,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R Z4920 u84 84),(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨(R u126 Z1536 126),Z5626,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2384 126),Z7207,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3451⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z5089 u84 84),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1723,Z6270,Z1723,Z1723⟩,⟨Z2622,Z7347,Z2622,Z2622⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4092,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,(R (R Z5315 u26 26) u90 90),Z1105,Z1105⟩,⟨Z1948,Z6976,Z1948,Z1948⟩,⟨(R u57 Z2947 57),(R Z7592 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4348,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),Z5423,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2212,(R Z7105 u116 116),Z2212,Z2212⟩,⟨Z3256,Z7824,Z3256,Z3256⟩⟩,⟨⟨Z652,(R (R Z4950 u26 26) u90 90),Z652,Z652⟩,⟨Z1581,(R Z5672 u107 107),Z1581,Z1581⟩,⟨(R (R Z2453 u79 79) u107 107),Z7244,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,Z3521⟩,⟨⟨(R u65 Z856 65),(R Z5130 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1763 u102 102),(R Z6538 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2662 u116 116),Z7417,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4190 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5335 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),Z7037,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7646 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4472 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1386,(R Z5475 u107 107),Z1386,Z1386⟩,⟨(R u112 Z2285 112),Z7145,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3339⟩,⟨⟨Z689,(R Z5002 u102 102),Z689,Z689⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5717 u102 102) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z7268,Z2507,Z2507⟩,Z3589⟩,⟨⟨Z926,(R Z5171 u84 84),Z926,Z926⟩,⟨(R Z1813 u107 107),(R Z6682 u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2758 117),Z7469,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z986 4),(R Z5224 u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1836 4),Z6903,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7506,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4266 u26 26) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1184,(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),Z1184,Z1184⟩,⟨Z2083,Z7063,Z2083,Z2083⟩,⟨(R Z3069 u107 107),(R Z7741 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4599 u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1475,Z5588,Z1475,Z1475⟩,⟨(R Z2346 u125 125),(R Z7178 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3422⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z6030,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z7296,Z2582,Z2582⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4056,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,(R Z5268 u107 107),Z1077,Z1077⟩,⟨(R Z1895 u53 53),Z6932,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7555 u116 116),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4295 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,(R (R (R Z5389 u26 26) u90 90) u107 107),Z1235,Z1235⟩,⟨Z2173,Z7088,Z2173,Z2173⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7798,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z609,Z4927,Z609,Z609⟩,⟨(R Z1547 u90 90),(R (R Z5654 u102 102) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2401,Z7216,Z2401,Z2401⟩,Z3458⟩,⟨⟨(R u1 Z823 1),(R Z5097 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1730,(R Z6362 u28 28),Z1730,Z1730⟩,⟨Z2632,Z7383,Z2632,Z2632⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R (R Z5319 u26 26) u90 90),Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R Z6994 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),(R Z7596 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4368,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1369,Z5435,Z1369,Z1369⟩,⟨Z2245,Z7124,Z2245,Z2245⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7830 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z657,Z4967,Z657,Z657⟩,⟨Z1592,(R Z5679 u107 107),Z1592,Z1592⟩,⟨(R u112 Z2485 112),(R Z7251 u28 28),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3528⟩,⟨⟨Z883,(R Z5137 u84 84),Z883,Z883⟩,⟨Z1768,(R (R Z6562 u28 28) u116 116),Z1768,Z1768⟩,⟨Z2668,(R Z7442 u116 116),Z2668,Z2668⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4206,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5341 u26 26) u90 90) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z7041,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3019 57),Z7667,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4484,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,Z5502,Z1392,Z1392⟩,⟨Z2302,Z7152,Z2302,Z2302⟩,Z3353⟩,⟨⟨Z693,(R Z5010 u102 102),Z693,Z693⟩,⟨Z1637,(R Z5738 u102 102),Z1637,Z1637⟩,⟨(R u121 Z2535 121),Z7273,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3596⟩,⟨⟨(R Z942 u3 3),(R Z5185 u84 84),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R Z1817 u107 107),Z6886,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7474,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3875,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1044,Z5239,Z1044,Z1044⟩,⟨Z1845,(R Z6907 u28 28),Z1845,Z1845⟩,⟨(R u120 Z2857 120),Z7516,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4272 u26 26) u90 90) u102 102),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1199,(R (R (R Z5371 u26 26) u90 90) u102 102),Z1199,Z1199⟩,⟨(R u121 Z2115 121),Z7071,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7753 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4691,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1487,Z5593,Z1487,Z1487⟩,⟨(R u62 Z2356 62),(R Z7192 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3428⟩,⟨⟨Z761,(R (R (R Z5078 u26 26) u84 84) u90 90),Z761,Z761⟩,⟨(R u65 Z1698 65),(R Z6130 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2607 u116 116) u118 118),Z7301,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4064,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R Z5279 u107 107),Z1088,Z1088⟩,⟨(R Z1919 u102 102),Z6937,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2939 57),Z7581,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4308 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1274 121),(R (R Z5396 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2185,Z7092,Z2185,Z2185⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7808,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z625,(R (R Z4939 u26 26) u90 90),Z625,Z625⟩,⟨Z1560,(R Z5661 u102 102),Z1560,Z1560⟩,⟨(R Z2423 u48 48),Z7220,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3501⟩,⟨⟨(R u65 Z840 65),(R Z5110 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1752,(R Z6442 u116 116),Z1752,Z1752⟩,⟨Z2652,Z7387,Z2652,Z2652⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4136 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1125 u118 118),(R (R Z5326 u26 26) u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1990 7),Z7003,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),Z7612,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,(R Z4379 u102 102),Z387,Z387⟩,⟨Z1374,Z5446,Z1374,Z1374⟩,⟨(R u12 Z2252 12),(R Z7130 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3319,Z7841,Z3319,Z3319⟩⟩,⟨⟨(R Z675 u30 30),(R Z4991 u102 102),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1602 u79 79),Z5693,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R u112 Z2493 112),(R (R Z7255 u28 28) u116 116),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3546⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5146 u84 84) u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1777,Z6610,Z1777,Z1777⟩,⟨Z2675,(R (R Z7451 u28 28) u116 116),Z2675,Z2675⟩,Z3778⟩⟩,⟨⟨⟨Z247,Z4224,Z247,Z247⟩,⟨(R u71 Z1161 71),(R (R Z5346 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z7045,Z2030,Z2030⟩,⟨(R u57 Z3029 57),(R Z7676 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4506,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5523 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2319,(R Z7156 u116 116),Z2319,Z2319⟩,Z3373⟩,⟨⟨Z700,Z5042,Z700,Z700⟩,⟨Z1644,Z5774,Z1644,Z1644⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7278,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3611⟩,⟨⟨(R Z964 u84 84),(R (R Z5195 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1821,Z6890,Z1821,Z1821⟩,⟨(R u62 Z2789 62),Z7478,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1053 117),Z5252,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1866 u68 68),Z6913,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u117 Z2862 117),(R Z7523 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1210,(R (R Z5376 u26 26) u90 90),Z1210,Z1210⟩,⟨(R u121 Z2128 121),Z7076,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3120 u128 128),(R (R Z7757 u28 28) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R Z4911 u84 84),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨(R Z1498 u125 125),(R Z5600 u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2368 62),(R Z7200 u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3445⟩,⟨⟨(R u12 Z775 12),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u65 Z1704 65),Z6210,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z7322 u28 28),Z2613,Z2613⟩,Z3672⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4076,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1100 u30 30),Z5301,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1931,(R Z6949 u28 28),Z1931,Z1931⟩,⟨(R u57 Z2943 57),(R Z7588 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4328 u102 102),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u121 Z1280 121),(R (R Z5410 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,(R Z7097 u28 28),Z2198,Z2198⟩,⟨(R Z3233 u64 64),(R Z7813 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z646 u79 79),(R (R (R Z4943 u26 26) u90 90) u107 107),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1577,Z5666,Z1577,Z1577⟩,⟨(R u112 Z2429 112),(R Z7225 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3512⟩,⟨⟨(R u65 Z849 65),(R Z5125 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1759 u102 102),Z6471,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2658,Z7408,Z2658,Z2658⟩,Z3735⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),(R Z4172 u84 84),(R u12 (R u4 Z158 4) 12),(R u12 (R u4 Z158 4) 12)⟩,⟨Z1129,(R (R Z5330 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z7023,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7621 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z405 1),Z4416,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1379,Z5453,Z1379,Z1379⟩,⟨(R u12 Z2262 12),(R Z7134 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3326⟩,⟨⟨Z679,Z4996,Z679,Z679⟩,⟨Z1606,(R Z5709 u102 102),Z1606,Z1606⟩,⟨(R (R u112 Z2503 112) u128 128),(R Z7263 u116 116),(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,Z3574⟩,⟨⟨(R Z915 u90 90),(R Z5156 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1791 u3 3),(R Z6646 u116 116),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2682,Z7463,Z2682,Z2682⟩,Z3784⟩⟩,⟨⟨⟨Z270,(R (R Z4255 u26 26) u90 90),Z270,Z270⟩,⟨(R u71 Z1169 71),(R (R Z5353 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2053 u56 56),(R Z7051 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3033 57),Z7718,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4520 u102 102) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5531,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2326,Z7162,Z2326,Z2326⟩,Z3380⟩,⟨⟨Z704,(R Z5061 u84 84),Z704,Z704⟩,⟨(R Z1655 u128 128),(R Z5790 u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2560,Z7282,Z2560,Z2560⟩,Z3616⟩,⟨⟨Z969,(R (R (R Z5199 u26 26) u90 90) u107 107),Z969,Z969⟩,⟨(R u4 Z1825 4),Z6894,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2842,(R Z7491 u28 28),Z2842,Z2842⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u4 Z980 4),(R Z5211 u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),(R Z6899 u116 116),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2850 u56 56),(R Z7499 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4262 u26 26) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1177,(R (R Z5361 u26 26) u90 90),Z1177,Z1177⟩,⟨(R u120 (R u112 Z2073 112) 120),Z7059,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u121 Z3055 121),(R Z7734 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4568,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1470 u30 30),Z5576,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2342 u125 125),(R Z7170 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3388⟩,⟨⟨(R u7 Z716 7),(R Z5071 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z5855,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z7293,Z2576,Z2576⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1067 117),(R Z5260 u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,Z6923,Z1871,Z1871⟩,⟨(R u120 Z2914 120),Z7539,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4290 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1224 120),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2161,Z7084,Z2161,Z2161⟩,⟨(R u62 Z3181 62),Z7782,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R (R Z4921 u26 26) u90 90),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨(R u126 Z1541 126),Z5627,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7211,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3452⟩,⟨⟨Z811,(R (R Z5091 u84 84) u102 102),Z811,Z811⟩,⟨Z1724,Z6271,Z1724,Z1724⟩,⟨Z2623,(R Z7356 u28 28),Z2623,Z2623⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4100,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1107,(R (R (R Z5316 u26 26) u90 90) u102 102),Z1107,Z1107⟩,⟨Z1949,Z6986,Z1949,Z1949⟩,⟨(R u57 Z2948 57),(R Z7593 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4352,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),Z5425,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2213,Z7107,Z2213,Z2213⟩,⟨Z3257,(R Z7825 u116 116),Z3257,Z3257⟩⟩,⟨⟨Z653,(R (R Z4951 u26 26) u90 90),Z653,Z653⟩,⟨Z1583,(R Z5674 u107 107),Z1583,Z1583⟩,⟨(R u112 Z2481 112),(R Z7248 u28 28),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3522⟩,⟨⟨Z864,(R Z5132 u84 84),Z864,Z864⟩,⟨(R Z1764 u102 102),(R Z6546 u28 28),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2663 u116 116),(R Z7421 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4191 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5338 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),Z7038,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7650 u28 28) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4476,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,Z5482,Z1388,Z1388⟩,⟨(R (R Z2292 u76 76) u107 107),Z7146,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3341⟩,⟨⟨Z690,(R (R Z5003 u102 102) u107 107),Z690,Z690⟩,⟨Z1633,(R (R Z5719 u102 102) u107 107),Z1633,Z1633⟩,⟨(R u57 Z2509 57),Z7269,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3591⟩,⟨⟨(R Z938 u3 3),(R Z5178 u84 84),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1814,(R Z6694 u116 116),Z1814,Z1814⟩,⟨(R u117 Z2761 117),Z7470,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),Z5227,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),Z6904,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7512 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4267 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1187,(R (R (R Z5365 u26 26) u90 90) u102 102),Z1187,Z1187⟩,⟨(R u57 Z2086 57),Z7068,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,(R Z7743 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z503 12),(R Z4619 u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1476,(R Z5589 u107 107),Z1476,Z1476⟩,⟨(R Z2347 u125 125),Z7180,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3424⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z6062 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2584,(R Z7297 u28 28),Z2584,Z2584⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4058 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,Z5269,Z1079,Z1079⟩,⟨(R Z1897 u53 53),Z6934,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7568 u28 28),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4296 u26 26) u90 90),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1248 57),(R (R Z5391 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2177,Z7089,Z2177,Z2177⟩,⟨(R u126 Z3205 126),Z7799,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z620,Z4935,Z620,Z620⟩,⟨Z1553,(R Z5655 u102 102),Z1553,Z1553⟩,⟨Z2412,(R Z7217 u28 28),Z2412,Z2412⟩,Z3491⟩,⟨⟨(R u1 Z825 1),(R Z5102 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1734,(R Z6410 u28 28),Z1734,Z1734⟩,⟨Z2635,Z7384,Z2635,Z2635⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1116,(R (R Z5321 u26 26) u90 90),Z1116,Z1116⟩,⟨(R u7 Z1984 7),(R Z6995 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),Z7599,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4374,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1370,(R Z5443 u102 102),Z1370,Z1370⟩,⟨(R u12 Z2246 12),(R Z7126 u116 116),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7833,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z663,Z4973,Z663,Z663⟩,⟨Z1594,Z5681,Z1594,Z1594⟩,⟨(R u112 Z2487 112),(R Z7252 u28 28),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3531⟩,⟨⟨(R Z885 u26 26),(R (R Z5138 u84 84) u102 102),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1770,(R (R Z6563 u28 28) u116 116),Z1770,Z1770⟩,⟨Z2669,(R Z7444 u28 28),Z2669,Z2669⟩,Z3773⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4207,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5342 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),Z7042,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),Z7673,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4491,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,Z5509,Z1393,Z1393⟩,⟨Z2310,Z7153,Z2310,Z2310⟩,Z3357⟩,⟨⟨Z695,Z5013,Z695,Z695⟩,⟨Z1638,(R Z5741 u102 102),Z1638,Z1638⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7274,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3608⟩,⟨⟨(R Z943 u3 3),(R Z5186 u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1818,Z6887,Z1818,Z1818⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7475,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1046 u53 53),Z5245,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1846,Z6909,Z1846,Z1846⟩,⟨(R u120 Z2858 120),Z7518,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4274 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1203,(R (R (R Z5372 u26 26) u90 90) u102 102),Z1203,Z1203⟩,⟨(R u121 Z2117 121),(R Z7072 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7754 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z4905 u26 26) u84 84) u90 90),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R Z1495 u125 125),Z5596,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2358 62),Z7195,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3430⟩,⟨⟨(R u12 Z764 12),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u65 Z1700 65),Z6146,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2608 u116 116) u118 118),Z7308,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3663⟩⟩,⟨⟨⟨Z35,Z4067,Z35,Z35⟩,⟨Z1092,(R Z5283 u107 107),Z1092,Z1092⟩,⟨Z1925,Z6939,Z1925,Z1925⟩,⟨(R u57 Z2940 57),Z7582,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4311 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R (R Z5403 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2187,(R Z7093 u116 116),Z2187,Z2187⟩,⟨Z3211,Z7809,Z3211,Z3211⟩⟩,⟨⟨Z631,(R (R Z4940 u26 26) u90 90),Z631,Z631⟩,⟨Z1563,(R Z5662 u102 102),Z1563,Z1563⟩,⟨(R Z2425 u48 48),Z7221,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3503⟩,⟨⟨(R u65 Z843 65),(R Z5115 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1753,(R Z6454 u28 28),Z1753,Z1753⟩,⟨Z2655,Z7398,Z2655,Z2655⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4142 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u118 118),(R (R Z5327 u26 26) u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1992 7),Z7006,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z7618,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4380 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,Z5448,Z1375,Z1375⟩,⟨Z2256,(R Z7131 u28 28),Z2256,Z2256⟩,⟨Z3321,(R Z7844 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z676 u30 30),Z4992,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1603 u79 79),Z5696,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R u112 Z2495 112),Z7258,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3547⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5147 u84 84) u102 102),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1787 u3 3),Z6614,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2676,Z7455,Z2676,Z2676⟩,Z3780⟩⟩,⟨⟨⟨Z267,Z4231,Z267,Z267⟩,⟨(R u71 Z1163 71),(R (R Z5347 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2031,Z7046,Z2031,Z2031⟩,⟨(R u57 Z3030 57),(R Z7691 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z465 u26 26),Z4508,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5524,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2320,Z7158,Z2320,Z2320⟩,Z3375⟩,⟨⟨Z701,Z5050,Z701,Z701⟩,⟨Z1646,Z5777,Z1646,Z1646⟩,⟨(R u121 Z2547 121),Z7279,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3613⟩,⟨⟨(R Z966 u84 84),(R (R Z5196 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u4 Z1822 4),(R Z6891 u28 28),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u62 Z2790 62),(R Z7484 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1056 117),Z5253,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1867 u68 68) u116 116),Z6918,(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,⟨(R u117 Z2863 117),(R Z7525 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1212 120),(R (R Z5377 u26 26) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2136,Z7078,Z2136,Z2136⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7759 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R Z4915 u84 84),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨(R Z1499 u125 125),(R Z5606 u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2370 u48 48),Z7202,(R Z2370 u48 48),(R Z2370 u48 48)⟩,Z3446⟩,⟨⟨(R u112 Z799 112),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1712,Z6211,Z1712,Z1712⟩,⟨Z2617,Z7326,Z2617,Z2617⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4080 u102 102),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1101 u30 30),Z5302,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1937,Z6953,Z1937,Z1937⟩,⟨(R u57 Z2944 57),(R Z7589 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4332,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1341,(R (R Z5411 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2200,Z7098,Z2200,Z2200⟩,⟨(R Z3234 u64 64),Z7818,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4944 u26 26) u90 90),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1578,Z5667,Z1578,Z1578⟩,⟨(R u112 Z2430 112),Z7227,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3515⟩,⟨⟨(R u65 Z851 65),(R (R Z5127 u84 84) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u102 102),Z6474,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2659,(R Z7409 u116 116),Z2659,Z2659⟩,Z3741⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),(R Z4182 u84 84),(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨(R u7 Z1132 7),(R (R (R Z5331 u26 26) u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),Z7024,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7624,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4422,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1381,(R Z5458 u102 102),Z1381,Z1381⟩,⟨(R u112 Z2279 112),(R (R Z7135 u28 28) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3328⟩,⟨⟨Z682,Z4997,Z682,Z682⟩,⟨Z1614,(R Z5711 u102 102),Z1614,Z1614⟩,⟨(R (R u112 Z2504 112) u128 128),Z7265,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,Z3575⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5159 u84 84) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1794,Z6654,Z1794,Z1794⟩,⟨Z2686,Z7465,Z2686,Z2686⟩,Z3789⟩⟩,⟨⟨⟨Z285,(R (R Z4256 u26 26) u90 90),Z285,Z285⟩,⟨(R u71 Z1171 71),(R (R (R Z5354 u26 26) u90 90) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2055 u48 48) u56 56),Z7054,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z3034 57),Z7719,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4524 u102 102),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1447,(R Z5536 u102 102),Z1447,Z1447⟩,⟨Z2330,Z7163,Z2330,Z2330⟩,Z3382⟩,⟨⟨(R u7 Z707 7),(R (R Z5062 u84 84) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1656 u128 128),(R Z5802 u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2561,Z7283,Z2561,Z2561⟩,Z3617⟩,⟨⟨Z971,(R (R Z5200 u26 26) u90 90),Z971,Z971⟩,⟨(R u4 Z1827 4),Z6895,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2843,Z7492,Z2843,Z2843⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z982 4),Z5216,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),Z6900,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2851 u53 53),Z7501,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4263 u26 26) u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1182,(R (R Z5362 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u120 Z2075 120),Z7061,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z3057 121),(R Z7735 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u12 Z496 12),Z4588,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1471 u30 30),Z5586,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2344 u125 125),Z7173,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3390⟩,⟨⟨(R u7 Z719 7),(R Z5072 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5856,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2579,Z7294,Z2579,Z2579⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,(R Z5266 u102 102),Z1070,Z1070⟩,⟨Z1893,Z6925,Z1893,Z1893⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z7544 u116 116),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4291 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1228 120),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2162,(R Z7085 u28 28),Z2162,Z2162⟩,⟨(R u62 Z3182 62),Z7783,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),Z4925,(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨(R u126 Z1542 126),Z5638,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7212,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3454⟩,⟨⟨(R u1 Z814 1),(R (R Z5093 u84 84) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,(R Z6310 u28 28),Z1726,Z1726⟩,⟨Z2626,(R Z7359 u28 28),Z2626,Z2626⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4104,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R (R Z5317 u26 26) u90 90),Z1108,Z1108⟩,⟨Z1950,(R Z6992 u28 28),Z1950,Z1950⟩,⟨(R u121 Z2949 121),(R Z7594 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4366,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1366 u28 28),Z5431,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2242,Z7112,Z2242,Z2242⟩,⟨(R (R Z3258 u125 125) u128 128),Z7827,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z654,Z4954,Z654,Z654⟩,⟨Z1586,(R Z5675 u107 107),Z1586,Z1586⟩,⟨(R u112 Z2482 112),(R Z7249 u28 28),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3524⟩,⟨⟨Z871,(R Z5133 u84 84),Z871,Z871⟩,⟨Z1765,(R Z6550 u28 28),Z1765,Z1765⟩,⟨(R Z2664 u116 116),Z7428,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4192 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5339 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),Z7039,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7654,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4478 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,Z5487,Z1390,Z1390⟩,⟨Z2295,Z7147,Z2295,Z2295⟩,Z3351⟩,⟨⟨Z691,(R Z5004 u102 102),Z691,Z691⟩,⟨Z1634,(R (R Z5724 u102 102) u107 107),Z1634,Z1634⟩,⟨(R u57 Z2516 57),(R Z7270 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3593⟩,⟨⟨(R Z940 u3 3),(R Z5181 u84 84),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z1815 u107 107),Z6884,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2764 117),Z7471,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z992 u28 28),Z5229,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u4 Z1838 4),Z6905,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7513,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4268 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1193,(R (R (R Z5367 u26 26) u90 90) u102 102),Z1193,Z1193⟩,⟨(R u57 Z2089 57),Z7069,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3092 u64 64),(R Z7744 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z509,Z4647,Z509,Z509⟩,⟨Z1484,Z5590,Z1484,Z1484⟩,⟨Z2348,Z7182,Z2348,Z2348⟩,Z3425⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),Z6102,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,Z7298,Z2585,Z2585⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4059 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,Z5271,Z1082,Z1082⟩,⟨(R u117 Z1911 117),Z6935,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z7572,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z334,(R (R Z4306 u26 26) u90 90),Z334,Z334⟩,⟨(R u57 Z1253 57),(R (R Z5392 u26 26) u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2180,Z7090,Z2180,Z2180⟩,⟨(R u126 Z3206 126),Z7800,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z621,(R (R Z4937 u26 26) u90 90),Z621,Z621⟩,⟨Z1554,(R Z5657 u102 102),Z1554,Z1554⟩,⟨Z2413,Z7218,Z2413,Z2413⟩,Z3498⟩,⟨⟨(R u1 Z827 1),(R Z5103 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1741,Z6426,Z1741,Z1741⟩,⟨Z2637,Z7385,Z2637,Z2637⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4131 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1119,(R (R Z5322 u26 26) u90 90),Z1119,Z1119⟩,⟨(R u7 Z1986 7),(R Z6997 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),(R Z7603 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4375,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1372,Z5444,Z1372,Z1372⟩,⟨Z2250,(R Z7128 u28 28),Z2250,Z2250⟩,⟨Z3317,Z7834,Z3317,Z3317⟩⟩,⟨⟨Z667,Z4979,Z667,Z667⟩,⟨Z1597,Z5682,Z1597,Z1597⟩,⟨(R u112 Z2489 112),(R Z7253 u28 28),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3534⟩,⟨⟨Z897,(R (R Z5142 u84 84) u102 102),Z897,Z897⟩,⟨Z1771,Z6578,Z1771,Z1771⟩,⟨Z2670,(R Z7447 u28 28),Z2670,Z2670⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4216,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),(R Z7043 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3021 57),Z7674,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z436,Z4492,Z436,Z436⟩,⟨Z1427,(R Z5521 u102 102),Z1427,Z1427⟩,⟨Z2316,Z7154,Z2316,Z2316⟩,Z3359⟩,⟨⟨Z696,Z5015,Z696,Z696⟩,⟨Z1640,(R Z5742 u102 102),Z1640,Z1640⟩,⟨(R u121 Z2541 121),Z7275,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3609⟩,⟨⟨Z958,(R (R Z5193 u26 26) u90 90),Z958,Z958⟩,⟨Z1819,Z6888,Z1819,Z1819⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7476,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1047 u53 53),(R Z5247 u102 102),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1849,Z6911,Z1849,Z1849⟩,⟨(R u120 Z2859 120),(R Z7520 u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4275 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1205 u56 56),(R (R (R Z5373 u26 26) u90 90) u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2119 121),Z7073,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7755 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z4909 u84 84),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R Z1496 u125 125),Z5597,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2365 62),Z7196,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3441⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1701 65),(R Z6194 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2611 u118 118),Z7309,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3665⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4068,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1097 u30 30),(R Z5284 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1928,Z6940,Z1928,Z1928⟩,⟨(R u57 Z2941 57),Z7584,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4316,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R (R Z5406 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2188,Z7095,Z2188,Z2188⟩,⟨Z3231,(R Z7810 u116 116),Z3231,Z3231⟩⟩,⟨⟨Z635,(R (R (R Z4941 u26 26) u90 90) u102 102),Z635,Z635⟩,⟨Z1566,(R Z5663 u107 107),Z1566,Z1566⟩,⟨(R Z2426 u48 48),Z7222,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3505⟩,⟨⟨(R u65 Z845 65),(R Z5121 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1754,Z6469,Z1754,Z1754⟩,⟨Z2656,Z7403,Z2656,Z2656⟩,Z3722⟩⟩,⟨⟨⟨(R u12 (R u4 Z152 4) 12),(R Z4167 u84 84),(R u12 (R u4 Z152 4) 12),(R u12 (R u4 Z152 4) 12)⟩,⟨(R Z1127 u118 118),(R (R Z5328 u26 26) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1993 7),Z7018,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z7619,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4399,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1376,Z5449,Z1376,Z1376⟩,⟨(R u12 Z2257 12),(R Z7132 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3322⟩,⟨⟨(R Z677 u30 30),(R Z4993 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1604 u79 79),Z5697,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u112 Z2498 112),Z7259,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3550⟩,⟨⟨(R Z913 u84 84),(R Z5151 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1788 u3 3),(R Z6622 u116 116),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2680,Z7461,Z2680,Z2680⟩,Z3782⟩⟩,⟨⟨⟨Z268,Z4248,Z268,Z268⟩,⟨(R u71 Z1165 71),(R (R Z5350 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2051 u48 48) u56 56),Z7047,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u57 Z3031 57),Z7699,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z473,Z4510,Z473,Z473⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5526,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2323,Z7159,Z2323,Z2323⟩,Z3376⟩,⟨⟨Z702,(R (R (R Z5057 u26 26) u84 84) u90 90),Z702,Z702⟩,⟨Z1649,Z5778,Z1649,Z1649⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7280,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3614⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5197 u26 26) u90 90) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1823,Z6892,Z1823,Z1823⟩,⟨(R u62 Z2792 62),Z7489,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1058 117),Z5257,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1868 u68 68) u116 116),Z6919,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u117 Z2865 117),(R Z7527 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4280 u26 26) u90 90) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1217 120),(R (R Z5380 u26 26) u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2151,(R Z7080 u116 116),Z2151,Z2151⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7761 u28 28) u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4916 u84 84),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u126 Z1530 126),(R Z5608 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7203,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3447⟩,⟨⟨(R u112 Z800 112),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1715,(R Z6254 u28 28),Z1715,Z1715⟩,⟨Z2619,(R Z7333 u28 28),Z2619,Z2619⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4084,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1102 u30 30),(R (R Z5313 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1939,(R Z6961 u28 28),Z1939,Z1939⟩,⟨(R u57 Z2945 57),(R Z7590 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4336 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,(R (R Z5417 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2207,Z7101,Z2207,Z2207⟩,⟨Z3254,Z7820,Z3254,Z3254⟩⟩,⟨⟨(R Z649 u79 79),(R (R Z4946 u26 26) u90 90),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1579,Z5670,Z1579,Z1579⟩,⟨(R u112 Z2435 112),Z7232,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3517⟩,⟨⟨(R u65 Z853 65),(R Z5128 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1761 u102 102),Z6510,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2660 u116 116),Z7412,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3746⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z4186 u84 84),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u7 Z1135 7),(R (R Z5332 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),(R Z7025 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7628 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4424,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,(R Z5463 u102 102),Z1384,Z1384⟩,⟨(R u112 Z2280 112),Z7139,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3333⟩,⟨⟨Z684,Z5000,Z684,Z684⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5712 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R u112 Z2505 112) u128 128),Z7266,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,Z3577⟩,⟨⟨Z917,(R (R Z5164 u84 84) u107 107),Z917,Z917⟩,⟨Z1797,Z6658,Z1797,Z1797⟩,⟨(R Z2689 u56 56),(R Z7466 u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3799⟩⟩,⟨⟨⟨Z287,(R (R Z4258 u26 26) u90 90),Z287,Z287⟩,⟨(R u71 Z1172 71),(R (R Z5355 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u112 Z2061 112),Z7055,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z3045 121),Z7720,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4532 u102 102),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1458,Z5545,Z1458,Z1458⟩,⟨Z2332,(R Z7165 u116 116),Z2332,Z2332⟩,Z3384⟩,⟨⟨(R u7 Z710 7),(R Z5063 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1657 u128 128),(R Z5810 u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2563,(R Z7285 u116 116),Z2563,Z2563⟩,Z3619⟩,⟨⟨(R u4 Z973 4),(R (R Z5202 u26 26) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),Z6896,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2847 u53 53) u56 56),Z7494,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28132 ok28132)
