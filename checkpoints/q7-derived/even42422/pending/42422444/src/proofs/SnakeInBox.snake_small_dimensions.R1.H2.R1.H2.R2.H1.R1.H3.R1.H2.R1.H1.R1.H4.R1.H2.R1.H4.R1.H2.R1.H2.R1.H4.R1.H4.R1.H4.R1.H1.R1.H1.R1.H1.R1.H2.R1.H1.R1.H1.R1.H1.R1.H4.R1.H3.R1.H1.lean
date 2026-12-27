import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s37286 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 738672808166719510) (lf 57349)) (node (lf 12953313437) (lf 112160387203096) (lf 12953313437) (lf 12953313437)) (node (lf 11953832472922519257092) (lf 136347495776310) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118569510) (lf 1130517866685792292) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 79791760605864921497911300) (lf 3408255) (lf 792724798580326438) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 7527172387765978988572) (lf 57727112241161) (lf 57727112241161)) (node (lf 927853687049044106) (lf 105560230543424) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974947) (lf 1130525566220091472) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 116557561364534) (lf 909831584239665214) (lf 5435957261)) (node (lf 11879702695) (lf 14227767336) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322158224) (lf 1035944469373599828) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 14093884496544902529086) (lf 1044936277747367944) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1261021641035644936) (lf 1117015860944044039) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015911211163) (lf 1116987273641803820) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 137997836812296) (lf 6510321741) (lf 6510321741)) (node (lf 3162407) (lf 101164465717260) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335429) (lf 3211615) (lf 909809594007109654) (lf 1335429)) (node (lf 1008911880251736208) (lf 83571340296216) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 14295801989) (lf 8265042167208377647162) (lf 14295801989) (lf 14295801989)) (node (lf 66527500754985) (lf 138001058709546) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1663115) (lf 1035911486239457304) (lf 936839987864404006) (lf 1663115)) (node (lf 6862972516324592599178) (lf 954848891365916700) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939107644646129676) (lf 8265060189303468556360) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859795) (lf 7010429355525432049672) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 864793392096739386) (lf 127550328864838) (lf 1812111379)) (node (lf 91880723694654925561987088) (lf 837764092583657516) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51133264076821) (lf 136353669906516) (lf 51133264076821) (lf 51133264076821)) (node (lf 3326211) (lf 8560226073697495678984) (lf 3326211) (lf 3326211))) (node (node (lf 50029725442067) (lf 1032203) (lf 50029725442067) (lf 50029725442067)) (node (lf 69823350956087) (lf 900825483422728246) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321423) (lf 137998105247756) (lf 15101321423) (lf 15101321423)) (node (lf 3244337) (lf 5682272796012252938260) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 3391851) (lf 855768597501820954) (lf 2483101701)) (node (lf 12013854883) (lf 774704903854850076) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 1008908577555562554) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076801099) (lf 1130525564072607792) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 7527046286980775231620) (lf 10469212167) (lf 1071957878195994672) (lf 7527046286980775231620)) (node (lf 11068532859376786292772) (lf 1116978477951549468) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465227) (lf 9150620998433449492552) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161192) (lf 7674539163777948139528) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5704425491) (lf 12886007872) (lf 5704425491) (lf 5704425491)) (node (lf 417811) (lf 9150449846254446313516) (lf 417811) (lf 417811)) (node (lf 16510501014) (lf 136347898544218) (lf 16510501014) (lf 16510501014)) (node (lf 3162383) (lf 8191020978444014092300) (lf 3162383) (lf 3162383))) (node (node (lf 51129237069845) (lf 7379472332187444281368) (lf 51129237069845) (lf 51129237069845)) (node (lf 21475369022) (lf 109959619084342) (lf 21475369022) (lf 21475369022)) (node (lf 6913024067) (lf 1130488178931875862) (lf 6913024067) (lf 6913024067)) (node (lf 3506491) (lf 828753600833699860) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 7010555471708161441828) (lf 13221666949)) (node (lf 56628540153895) (lf 7379535384781250838556) (lf 56628540153895) (lf 56628540153895)) (node (lf 127557309112516) (lf 1116994970625966138) (lf 127557309112516) (lf 127557309112516)) (node (lf 69826438324327) (lf 1130534361105285182) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302673) (lf 327691) (lf 1044942878038360132) (lf 1302673)) (node (lf 8707655931444491223180) (lf 1035930175722176552) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071978771065200842) (lf 1117004865827717196) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2056379) (lf 8560036922513145774088) (lf 2056379) (lf 2056379))) (node (node (lf 954848893111279762) (lf 116557293273172) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12886417560) (lf 8486457131592242069548) (lf 12886417560) (lf 12886417560)) (node (lf 12691900407449987383320) (lf 136347898544234) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3326231) (lf 8781343810401557757964) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 7822257240352062128152) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 123151745499190) (lf 1597507) (lf 1597507)) (node (lf 15906414757) (lf 138001058578458) (lf 15906414757) (lf 15906414757)) (node (lf 3342661) (lf 882786895523250196) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155655) (lf 3424597) (lf 6494019608349008805910) (lf 155655)) (node (lf 10537345169) (lf 116558433779736) (lf 10537345169) (lf 10537345169)) (node (lf 117111747289283) (lf 136347898544182) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777063) (lf 1130500274633703462) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7379382255801213173892) (lf 9060024331) (lf 882806693175001126) (lf 7379382255801213173892)) (node (lf 57727649128457) (lf 109961632350236) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 1008911876761583680) (lf 1679437) (lf 1679437)) (node (lf 1007667) (lf 1130534363252768862) (lf 1007667) (lf 1007667))) (node (node (lf 9731940489) (lf 7113981959) (lf 107758045675588) (lf 9731940489)) (node (lf 12819226795) (lf 7114276904) (lf 12819226795) (lf 12819226795)) (node (lf 5704933443) (lf 116556688998484) (lf 5704933443) (lf 5704933443)) (node (lf 17249018081) (lf 8781505937789120135176) (lf 17249018081) (lf 17249018081))) (node (node (lf 84122774184073) (lf 15435874315) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224218816401005428890) (lf 1116987274044571692) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241755165) (lf 666609718919331852) (lf 6241755165) (lf 6241755165)) (node (lf 3309863) (lf 936825693676290060) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 3342687) (lf 6493992588950267789338) (lf 1335431)) (node (lf 2617548835) (lf 837755296490520604) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 900822188511789114) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757367775272) (lf 1130514568553513002) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 80999653353768227677749252) (lf 83571944439832) (lf 828759099868315690) (lf 80999653353768227677749252)) (node (lf 837765199679471754) (lf 1116978477548650524) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724082829) (lf 8265096218100487585864) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023543) (lf 666607517547266056) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 102263641817146) (lf 1071967769371279434) (lf 10134659219)) (node (lf 11215908654132547092496) (lf 1008900880973873196) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 12544200348022960848916) (lf 15033172058) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3547567) (lf 5682263784414951669772) (lf 3547567) (lf 3547567))) (node (node (lf 85232590831888008332066826) (lf 6862891440528599253016) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216705583) (lf 1035933474257109046) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018385) (lf 1130488178797658132) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424565) (lf 828744804740546580) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3244399) (lf 6272640672762163413028) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 837755296490635292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120437257) (lf 1116994970223067194) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261609002) (lf 138002266783818) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 385041) (lf 1116978478823964700) (lf 936845484885590064) (lf 385041)) (node (lf 103915460059301) (lf 94564040146984) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214727) (lf 136352864600136) (lf 5302214727) (lf 5302214727)) (node (lf 136905775456441) (lf 6493992579054663139336) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1946329093) (lf 105562445430848) (lf 1946329093) (lf 1946329093)) (node (lf 3422855189) (lf 8265042159511796252716) (lf 3422855189) (lf 3422855189)) (node (lf 66526963769429) (lf 15033253984) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293455) (lf 6272568601973985820684) (lf 3293455) (lf 3293455))) (node (node (lf 10478164980977407000588) (lf 94568200896536) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575609) (lf 1035940071326974006) (lf 12953575609) (lf 12953575609)) (node (lf 13060772241828601151522) (lf 138001058545686) (lf 13060772241828601151522) (lf 13060772241828601151522)) (node (lf 3309887) (lf 8781397857995132813332) (lf 3309887) (lf 3309887)))) (node (node (node (lf 188423) (lf 3539321) (lf 936849888569327652) (lf 188423)) (node (lf 88859811120685952419553286) (lf 102265050841116) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 8265060184905422045248) (lf 1663051) (lf 1663051)) (node (lf 69826438324271) (lf 1130525565414785092) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1433739) (lf 94567328858156) (lf 122058139484230) (lf 1433739)) (node (lf 1433647) (lf 954868679756480552) (lf 1433647) (lf 1433647)) (node (lf 12396576851988690042896) (lf 123158993305676) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 208915397443676) (lf 828759097586614280) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1237015) (lf 9329000538) (lf 1237015) (lf 1237015)) (node (lf 136352328261784) (lf 1008900880974168108) (lf 136352328261784) (lf 136352328261784)) (node (lf 52232909905947) (lf 1130485978969063432) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195163) (lf 6272640659568023879692) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 837753102030815256) (lf 6375858207) (lf 6375858207)) (node (lf 5570617411) (lf 136347495645238) (lf 5570617411) (lf 5570617411)) (node (lf 129757540286628) (lf 1130514567479771162) (lf 129757540286628) (lf 129757540286628)) (node (lf 3260743) (lf 81369766608916) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548875) (lf 3227993) (lf 855785094336987158) (lf 548875)) (node (lf 15100780689) (lf 1035911484024766488) (lf 15100780689) (lf 15100780689)) (node (lf 13758963909) (lf 864793389076840506) (lf 13758963909) (lf 13758963909)) (node (lf 1108016365787996386) (lf 1130511269750145062) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 1138699) (lf 702645114081869848) (lf 101166210547750) (lf 1138699)) (node (lf 58826892337187) (lf 112160655638556) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535388921869) (lf 1035933475868033088) (lf 44535388921869) (lf 44535388921869)) (node (lf 13651140118577370775602) (lf 6493884492663606050824) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1187977) (lf 1105974) (lf 936856480538820676) (lf 1187977)) (node (lf 16040583343) (lf 15033172008) (lf 16040583343) (lf 16040583343)) (node (lf 1745107) (lf 9150593983432754987092) (lf 1745107) (lf 1745107)) (node (lf 3162371) (lf 909801896486158344) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462601) (lf 1138794) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685107357) (lf 954865381221548086) (lf 12685107357) (lf 12685107357)) (node (lf 53332690034719) (lf 1130493675819008012) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195179) (lf 7674755338759085572108) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597579) (lf 3514795) (lf 6494019610548032061466) (lf 1597579)) (node (lf 3422871587) (lf 85767947091996) (lf 3422871587) (lf 3422871587)) (node (lf 1646665) (lf 8486421110491804434490) (lf 1646665) (lf 1646665)) (node (lf 16712016073) (lf 1130531061228175402) (lf 16712016073) (lf 16712016073))) (node (node (lf 95118293082253) (lf 864776894657298439) (lf 101166478983210) (lf 95118293082253)) (node (lf 59926672416811) (lf 9150593952646429409308) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912724033677) (lf 1035937872303833160) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800679) (lf 828744803935240200) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 12482723847) (lf 8781695128555888640080) (lf 10403111059)) (node (lf 105564995961004) (lf 7527109346167288709164) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295908500) (lf 15435874394) (lf 14295908500) (lf 14295908500)) (node (lf 3227913) (lf 6493920523659648335884) (lf 3227913) (lf 3227913))) (node (node (lf 102814874558611) (lf 8486204919017992585240) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144299262110) (lf 105561572507702) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401323098192) (lf 101165002874900) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3359031) (lf 828747003763834900) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 747687704002871332) (lf 9463472261)) (node (lf 3020234789) (lf 954848888547098652) (lf 3020234789) (lf 3020234789)) (node (lf 57730333810761) (lf 1008908579568877626) (lf 57730333810761) (lf 57730333810761)) (node (lf 1941613) (lf 138004682702958) (lf 1941613) (lf 1941613))) (node (node (lf 385031) (lf 109960223064104) (lf 936845485422542896) (lf 385031)) (node (lf 103915728511141) (lf 94566456066088) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731143) (lf 8265096220299510841420) (lf 7449731143) (lf 7449731143)) (node (lf 140754200477880) (lf 738665111585325064) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 86321931657363) (lf 954875276826345483) (lf 86321931657363) (lf 86321931657363)) (node (lf 20669825044) (lf 7822338316140471222316) (lf 20669825044) (lf 20669825044)) (node (lf 66526426865689) (lf 15033417824) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227925) (lf 6051225687487578062860) (lf 3227925) (lf 3227925))) (node (node (lf 12684861595) (lf 918817891968008216) (lf 12684861595) (lf 12684861595)) (node (lf 106115557171377) (lf 112158642372662) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007363) (lf 1130517865746268182) (lf 15504007363) (lf 15504007363)) (node (lf 3440961) (lf 855785094202769428) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1237127) (lf 3391869) (lf 936838887815823396) (lf 1237127)) (node (lf 126455045701766) (lf 7822284264148849655836) (lf 126455045701766) (lf 126455045701766)) (node (lf 58829979607107) (lf 954868680159297600) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503584176538181550126) (lf 16845045830) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695879) (lf 11543863340) (lf 1044949475108126800) (lf 1695879)) (node (lf 7449485359) (lf 109958276907048) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573325) (lf 1035940072937799756) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105581) (lf 792708307113869320) (lf 2105581) (lf 2105581))) (node (node (lf 10256632915856606773254) (lf 136347495645195) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11585104751532957909034) (lf 1116987273641672748) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357961242) (lf 1130496974085505032) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375389) (lf 828755799320117260) (lf 3375389) (lf 3375389))) (node (node (lf 1826975) (lf 864774699795087384) (lf 1826975) (lf 1826975)) (node (lf 15235326147) (lf 15033172022) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616135) (lf 1130534358689366042) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244363) (lf 936830092259754004) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 855766398478565398) (lf 77978150488493595035746308)) (node (lf 15101075609) (lf 1008889886529028120) (lf 15101075609) (lf 15101075609)) (node (lf 13490495621) (lf 9150449853951027707962) (lf 13490495621) (lf 13490495621)) (node (lf 1108016365787996326) (lf 137999850078246) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 614411) (lf 954846692946640920) (lf 8560145025396877279270) (lf 614411)) (node (lf 90068884532267570048622602) (lf 8486457122796149047324) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 59928820162573) (lf 12885934144) (lf 59928820162573) (lf 59928820162573)) (node (lf 2023603) (lf 6051198663690790535176) (lf 2023603) (lf 2023603))) (node (node (lf 1712273) (lf 136347495350283) (lf 114355115524166) (lf 1712273)) (node (lf 35737416622121) (lf 868392) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728659) (lf 1035944470984310868) (lf 1728659) (lf 1728659)) (node (lf 3252619) (lf 1044909887320539144) (lf 3252619) (lf 3252619))) (node (node (lf 828746454143238280) (lf 16643981323) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864795044787617948) (lf 102261695397942) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12913153249393756454942) (lf 1130507969470382092) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326251) (lf 8781587004781436207116) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 855785094605422618) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 85770363011100) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852103) (lf 954865381624414266) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030211084331) (lf 138000521019440) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 112711552966797) (lf 954848892238331932) (lf 882806693846089776) (lf 112711552966797)) (node (lf 59926672416805) (lf 1116978477548781596) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062963875027697804) (lf 123158724870216) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2040055) (lf 675614716802023432) (lf 2040055) (lf 2040055))) (node (node (lf 14161240211) (lf 102263642112058) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 837764097147093036) (lf 1466419) (lf 1466419)) (node (lf 16577716375) (lf 136347495776346) (lf 16577716375) (lf 16577716375)) (node (lf 3178765) (lf 666609715362562060) (lf 3178765) (lf 3178765))) (node (node (lf 837755303000948874) (lf 702645113209454616) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 105565935485086) (lf 1008916274136809526) (lf 105565935485086) (lf 105565935485086)) (node (lf 17248821457) (lf 1130514567077117972) (lf 17248821457) (lf 17248821457)) (node (lf 3522871) (lf 6272631656766815633428) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000375941) (lf 3506547) (lf 765702101304426532) (lf 10000375941)) (node (lf 11611185315) (lf 10469425180) (lf 11611185315) (lf 11611185315)) (node (lf 128107132035269) (lf 12483117114) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941709) (lf 1130517868430622782) (lf 1941709) (lf 1941709))) (node (node (lf 647215) (lf 126452897726504) (lf 1071961177267748926) (lf 647215)) (node (lf 130304007577741) (lf 442408) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 954875279644983372) (lf 16040730831) (lf 16040730831)) (node (lf 1040507) (lf 7010510420318724866056) (lf 1040507) (lf 1040507))) (node (node (lf 117108257235077) (lf 1008922874092453972) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512784544503578646) (lf 9150503889449974857772) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426767385) (lf 15436071014) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211543) (lf 693631313126834188) (lf 3211543) (lf 3211543))) (node (node (lf 12684861581) (lf 10200989720) (lf 12684861581) (lf 12684861581)) (node (lf 141300197695665) (lf 116555346772022) (lf 141300197695665) (lf 141300197695665)) (node (lf 15235326117) (lf 1130493676758532122) (lf 15235326117) (lf 15235326117)) (node (lf 3547567) (lf 1071957876316946452) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926016521) (lf 3506557) (lf 999889283538681892) (lf 40134926016521)) (node (lf 22542605918217) (lf 864776897476165660) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 116561118134336) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040706222) (lf 138002265997386) (lf 16040706222) (lf 16040706222))) (node (node (lf 7600842271574581133446) (lf 105562444922934) (lf 130854232637528) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 1117004865827602472) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322191048) (lf 136353133035596) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 69826975227967) (lf 882806691161735176) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 13745439023113) (lf 9329164378) (lf 13745439023113) (lf 13745439023113)) (node (lf 105016045559979) (lf 9150593961442522431532) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241869909) (lf 1130511267736879112) (lf 6241869909) (lf 6241869909)) (node (lf 3522845) (lf 792710504929165324) (lf 3522845) (lf 3522845))) (node (node (lf 12819095703) (lf 900803495471939608) (lf 12819095703) (lf 12819095703)) (node (lf 46734412128323) (lf 15435874358) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029808136231) (lf 138001058660388) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 693636811892932630) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 828753600967917590) (lf 155653)) (node (lf 15100797085) (lf 954846689926742040) (lf 15100797085) (lf 15100797085)) (node (lf 11953868501719538221060) (lf 8456585270) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407277777123) (lf 1130525563267301412) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 79791760605869319544422404) (lf 3441023) (lf 792724799788285990) (lf 79791760605869319544422404)) (node (lf 26940786647049) (lf 7822320292945868685340) (lf 26940786647049) (lf 26940786647049)) (node (lf 113263389532298) (lf 12885639232) (lf 113263389532298) (lf 113263389532298)) (node (lf 974931) (lf 1130534362313244752) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 9060433974) (lf 936853182003937342) (lf 3288473609)) (node (lf 12819243183) (lf 116556688949288) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229187940496) (lf 116555346821204) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 14093884496544902398014) (lf 855758700689211400) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1261056275853262868) (lf 1117015860944044043) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9224227824150620029098) (lf 94566456573996) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321693) (lf 1130525561388253192) (lf 6510321693) (lf 6510321693)) (node (lf 3211559) (lf 7453340366678639755276) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597573) (lf 3244383) (lf 936831191771381782) (lf 1597573)) (node (lf 1008911880251703440) (lf 136349643374616) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 7822338331541218279556) (lf 8486403096093294919738) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273269289) (lf 1130507971483648042) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1155085) (lf 10201653272) (lf 8560226090190170095654) (lf 1155085)) (node (lf 783720904639398026) (lf 1008892084881145884) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 100344827939109294114897932) (lf 918844282260521032) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859763) (lf 7231790284410349322248) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 864793392365174842) (lf 1044957166320730182) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 900814488306368556) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972254741) (lf 14228111444) (lf 48933972254741) (lf 48933972254741)) (node (lf 3350935) (lf 8781587002582412951560) (lf 3350935) (lf 3350935))) (node (node (lf 50031738724379) (lf 1138814) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956079) (lf 918839882200645686) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101321375) (lf 1130525561656688652) (lf 15101321375) (lf 15101321375)) (node (lf 3309873) (lf 6124994653782087483412) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630585349) (lf 3441003) (lf 84668301492250) (lf 4630585349)) (node (lf 15235080355) (lf 8264916049926136627228) (lf 15235080355) (lf 15235080355)) (node (lf 57729259986953) (lf 1035930175722438714) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076604459) (lf 1130534360165761072) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 139275) (lf 10470088732) (lf 855780690921766960) (lf 139275)) (node (lf 11068532857727317475340) (lf 837764092583575592) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465223) (lf 1035937873914544200) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161176) (lf 693629115311538184) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1946361877) (lf 12885426187) (lf 1946361877) (lf 1946361877)) (node (lf 3959873587) (lf 7527172396562072010796) (lf 3959873587) (lf 3959873587)) (node (lf 16510599318) (lf 1035951066711900256) (lf 16510599318) (lf 16510599318)) (node (lf 3211535) (lf 8559955859918876213260) (lf 3211535) (lf 3211535))) (node (node (lf 51129237069837) (lf 7822194189957278826520) (lf 51129237069837) (lf 51129237069837)) (node (lf 21475369008) (lf 954875276826345526) (lf 21475369008) (lf 21475369008)) (node (lf 6913024035) (lf 1130494776001740822) (lf 6913024035) (lf 6913024035)) (node (lf 3522875) (lf 7674593213570546450452) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 792723699068698660) (lf 13221798021)) (node (lf 56628540203047) (lf 7822257242551085383708) (lf 56628540203047) (lf 56628540203047)) (node (lf 114362699776136) (lf 109964048269376) (lf 114362699776136) (lf 114362699776136)) (node (lf 61030076833871) (lf 138001863196740) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433745) (lf 1138728) (lf 1071964475802632260) (lf 1433745)) (node (lf 8707709976289488486540) (lf 102261695397928) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 112158642487372) (lf 1712209) (lf 1712209)) (node (lf 1007725) (lf 6494019600652427411464) (lf 1007725) (lf 1007725))) (node (node (lf 954846693886673028) (lf 116556688949259) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16644571321) (lf 954857686116761644) (lf 16644571321) (lf 16644571321)) (node (lf 52233044189259) (lf 16644030584) (lf 52233044189259) (lf 52233044189259)) (node (lf 3408153) (lf 828752500785184780) (lf 3408153) (lf 3408153))) (node (node (lf 6375596059) (lf 837753099614896152) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 126450683035702) (lf 4765294659) (lf 4765294659)) (node (lf 129757943185604) (lf 1130507970409906202) (lf 129757943185604) (lf 129757943185604)) (node (lf 3162439) (lf 7674728321559367811092) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286727) (lf 3490133) (lf 765694405930991638) (lf 286727)) (node (lf 12953297049) (lf 9150539907251877609496) (lf 12953297049) (lf 12953297049)) (node (lf 13758931139) (lf 7379562422871689527354) (lf 13758931139) (lf 13758931139)) (node (lf 135805324288167) (lf 101166210834470) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 900799099506311300) (lf 9060139019) (lf 101166210400294) (lf 900799099506311300)) (node (lf 10920940892388331929636) (lf 7822338307344378200092) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 44535388921925) (lf 123158187999296) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 5460866824533992112136) (lf 811091) (lf 811091))) (node (node (lf 1187981) (lf 9060565046) (lf 999906875724578884) (lf 1187981)) (node (lf 16040452267) (lf 737320) (lf 16040452267) (lf 16040452267)) (node (lf 5704933395) (lf 8486511196778003169364) (lf 5704933395) (lf 5704933395)) (node (lf 17249018049) (lf 882780298453483528) (lf 17249018049) (lf 17249018049))) (node (node (lf 101715094462613) (lf 15436177510) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227823600260169882) (lf 864793387331960886) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 1130484879725854732) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 76971720097804) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 3408225) (lf 738675005982015514) (lf 1597575)) (node (lf 2885984291) (lf 864776894657396764) (lf 2885984291) (lf 2885984291)) (node (lf 12027736542807803314182) (lf 7822338323837052616762) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16712016103) (lf 1130517867088445482) (lf 16712016103) (lf 16712016103))) (node (node (lf 81000833945388945089052676) (lf 85771235426332) (lf 792726997603581994) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 85770363420700) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 954873079279550536) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523817079) (lf 8191020976244990836744) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 102260621656075) (lf 999913472794493008) (lf 10403094675)) (node (lf 106114751783085) (lf 94565113970732) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544200349672429617172) (lf 1117015860944044122) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3383707) (lf 6051198665889813790732) (lf 3383707) (lf 3383707))) (node (node (lf 85232590957989897477251082) (lf 7379400274593406222360) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823216705567) (lf 105560230330422) (lf 69823216705567) (lf 69823216705567)) (node (lf 12986944728738600517712) (lf 1130494775867523092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473717) (lf 7010438369321756573716) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 6494001601647080685604) (lf 2483200005)) (node (lf 1351717) (lf 864776894657511452) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 102263037837370) (lf 57730333745221) (lf 57730333745221)) (node (lf 109412288176133265261412394) (lf 138002669437008) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 647185) (lf 3624206347) (lf 96762929397808) (lf 647185)) (node (lf 95119232770189) (lf 1035922479140667432) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 13422805064) (lf 6375989323) (lf 6375989323)) (node (lf 141303956185273) (lf 828752500516749320) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5704491029) (lf 13422878792) (lf 5704491029) (lf 5704491029)) (node (lf 20669939748) (lf 900814490588217388) (lf 20669939748) (lf 20669939748)) (node (lf 53332287332377) (lf 1117015860944126048) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326223) (lf 6493929530858903093260) (lf 3326223) (lf 3326223))) (node (node (lf 1279072873654419468) (lf 774702707247513624) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 141300197744825) (lf 112157300195382) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892579) (lf 1130507970141470742) (lf 1892579) (lf 1892579)) (node (lf 3350935) (lf 6494019607249497178132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3187075) (lf 101166076330020) (lf 319495)) (node (lf 88859811120685952352403462) (lf 837755301054070812) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50032947060803) (lf 8486421113790339317824) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438291535) (lf 1130534361507938372) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695883) (lf 1008900883859898412) (lf 127555697705030) (lf 1695883)) (node (lf 3288719403) (lf 105560230330408) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502292496) (lf 9150593979034708475980) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2105595) (lf 7010555456314998652936) (lf 2105595) (lf 2105595))) (node (node (lf 84022336846697872777953286) (lf 737291) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136352328261784) (lf 1035922479141044268) (lf 136352328261784) (lf 136352328261784)) (node (lf 52232909840411) (lf 1130488177992351752) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 828753600296828940) (lf 3244315) (lf 3244315))) (node (node (lf 1302683) (lf 7822284261949826400280) (lf 1302683) (lf 1302683)) (node (lf 6644392003) (lf 8456454198) (lf 6644392003) (lf 6644392003)) (node (lf 129757942939812) (lf 1130517866014703642) (lf 129757942939812) (lf 129757942939812)) (node (lf 3293511) (lf 999880487445512212) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286739) (lf 3277145) (lf 909828289865531414) (lf 286739)) (node (lf 15101075613) (lf 10201284632) (lf 15101075613) (lf 15101075613)) (node (lf 112713432342661) (lf 8486367067296275890234) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870068535266394278) (lf 137999849930790) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 106507) (lf 83571943735320) (lf 999900283486847014) (lf 106507)) (node (lf 58827831877675) (lf 918820094346887196) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928551710789) (lf 12885770304) (lf 59928551710789) (lf 59928551710789)) (node (lf 2056439) (lf 630578719320277000) (lf 2056439) (lf 2056439))) (node (node (lf 11879456905) (lf 442379) (lf 999906875724726340) (lf 11879456905)) (node (lf 8781505959783715651750) (lf 1117015860944044072) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916739) (lf 1008922873220038740) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 936823494653034504) (lf 3187075) (lf 3187075))) (node (node (lf 10268876937) (lf 136348770959466) (lf 10268876937) (lf 10268876937)) (node (lf 12953559213) (lf 102260621656118) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701855) (lf 1130494775330652172) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244331) (lf 909804096448970764) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335443) (lf 3309923) (lf 7010528444612839030810) (lf 1335443)) (node (lf 3422904355) (lf 1008892084880736284) (lf 3422904355) (lf 3422904355)) (node (lf 44535120453701) (lf 918836585679126586) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355080093896) (lf 1130534359763107882) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 112711552868493) (lf 864776894657298443) (lf 855777393594843178) (lf 112711552868493)) (node (lf 24741897609229) (lf 1008892086894460956) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 13422510152) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523800631) (lf 7010438362724686807048) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 12482723851) (lf 12013723795) (lf 12013723795)) (node (lf 97318457409680) (lf 837764094731173932) (lf 97318457409680) (lf 97318457409680)) (node (lf 117112082825364) (lf 1117019159478976602) (lf 117112082825364) (lf 117112082825364)) (node (lf 3260681) (lf 828743704692031500) (lf 3260681) (lf 3260681))) (node (node (lf 6862900449933387776138) (lf 702645111867277336) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105565935583406) (lf 918844280247222326) (lf 105565935583406) (lf 105565935583406)) (node (lf 141302345490641) (lf 138001058529300) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408183) (lf 7010456383720266088468) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000343173) (lf 3359091) (lf 8560036937906308562980) (lf 10000343173)) (node (lf 2751766533) (lf 85767947206684) (lf 2751766533) (lf 2751766533)) (node (lf 48933703852041) (lf 1035930175990972474) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742797) (lf 1130511271360757822) (lf 7315742797) (lf 7315742797))) (node (node (lf 647175) (lf 112159514787880) (lf 1044931877553242160) (lf 647175)) (node (lf 97318390243469) (lf 102258474139688) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 954875278302806092) (lf 7449862223) (lf 7449862223)) (node (lf 136905708339384) (lf 8560027915313891016712) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 117108257235091) (lf 13690830859) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307581975) (lf 8265060173910305767468) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 1117015861346893920) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277077) (lf 6125012663782550487052) (lf 3277077) (lf 3277077))) (node (node (lf 86322065875085) (lf 954846689523843096) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559225) (lf 116554273030198) (lf 12953559225) (lf 12953559225)) (node (lf 15504007331) (lf 137998776336406) (lf 15504007331) (lf 15504007331)) (node (lf 3473729) (lf 101165002440724) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1368199) (lf 3416479) (lf 90165859631140) (lf 1368199)) (node (lf 126455515504774) (lf 864776896402423836) (lf 126455515504774) (lf 126455515504774)) (node (lf 99739700883462732043010058) (lf 8265096213702441074752) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040902862) (lf 138003608223814) (lf 16040902862) (lf 16040902862))) (node (node (lf 1433759) (lf 1116987274916986924) (lf 1071971072872398928) (lf 1433759)) (node (lf 3154468903) (lf 13422362664) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573321) (lf 13691076684) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105533) (lf 8560081958509419560968) (lf 2105533) (lf 2105533))) (node (node (lf 10268893331) (lf 136348770959450) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751532957909018) (lf 8486511174787770613804) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357895706) (lf 1130500272620437512) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3391773) (lf 7010528436916257636364) (lf 3391773) (lf 3391773))) (node (node (lf 10671579287) (lf 7527172385566955733016) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 1117015860944044086) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 1130494776941264932) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293515) (lf 999880487445659668) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 936831191234428950) (lf 1106053)) (node (lf 864778000343957648) (lf 126454038577176) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 14295867589) (lf 864793391492759610) (lf 14295867589) (lf 14295867589)) (node (lf 1108016365720846502) (lf 1130525563401519142) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1155211) (lf 954846693215076376) (lf 936839987327451174) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 954848890023739420) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928551661581) (lf 1116998269160849472) (lf 59928551661581) (lf 59928551661581)) (node (lf 2056419) (lf 6124985639985762959368) (lf 2056419) (lf 2056419))) (node (node (lf 14027202705) (lf 136348770959414) (lf 999913472794427462) (lf 14027202705)) (node (lf 35737416605737) (lf 136347495776296) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 14227947604) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 1071931485487415304) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 16644137080) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 12482723894) (lf 1564735) (lf 1564735)) (node (lf 12913288357932669026334) (lf 137998105100300) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3457325) (lf 999876089399148556) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3309929) (lf 101165405241370) (lf 1089541)) (node (lf 12013838499) (lf 7084324429206577840156) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874311) (lf 8265096210403906191418) (lf 57729796874311) (lf 57729796874311)) (node (lf 59930565173323) (lf 1130514568956166192) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 6346382602072256233604) (lf 85771235835932) (lf 936849889374634032) (lf 6346382602072256233604)) (node (lf 59926672416781) (lf 85770363551772) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062962225558880396) (lf 9150593976835685220424) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023655) (lf 6272586614173472079880) (lf 2023655) (lf 2023655))) (node (node (lf 7748434236364146507923) (lf 954868683179196480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 450611) (lf 7822284272944942678060) (lf 450611) (lf 450611)) (node (lf 16510599378) (lf 8456585306) (lf 16510599378) (lf 16510599378)) (node (lf 3195149) (lf 7453151215494289850380) (lf 3195149) (lf 3195149))) (node (node (lf 837756402512576650) (lf 837753097467265048) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015844126878) (lf 109958276907062) (lf 105015844126878) (lf 105015844126878)) (node (lf 140752589668560) (lf 1130517865612050452) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359035) (lf 6493992585651732906004) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 7453250307880231714852) (lf 11074117765)) (node (lf 11611185285) (lf 1116978477548355612) (lf 11611185285) (lf 11611185285)) (node (lf 114912455598217) (lf 102263037968442) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941677) (lf 138001460691006) (lf 1941677) (lf 1941677))) (node (node (lf 81605370723245044590002182) (lf 126450682626059) (lf 107764488126532) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 864793387331960872) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 1008918473160212556) (lf 14966972619) (lf 14966972619)) (node (lf 1007723) (lf 747672309632122888) (lf 1007723) (lf 1007723))) (node (node (lf 117108525670533) (lf 14228185172) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512780695877238806) (lf 918828890439909420) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691792317210304249880) (lf 1117019159881777254) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227927) (lf 7453178237092054122508) (lf 3227927) (lf 3227927))) (node (node (lf 846763051944411276) (lf 83571339870232) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17248559289) (lf 14227767350) (lf 17248559289) (lf 17248559289)) (node (lf 15906709701) (lf 1130494776270176282) (lf 15906709701) (lf 15906709701)) (node (lf 3178821) (lf 7453340371076686266388) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40134926082057) (lf 3539325) (lf 828755801064947750) (lf 40134926082057)) (node (lf 57727112241189) (lf 105563585773596) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813212455107) (lf 9150539929242110165056) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407076245678) (lf 1130525565817438282) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187857) (lf 109960223064118) (lf 1071984267011932264) (lf 1187857)) (node (lf 7449468967) (lf 116554273030184) (lf 7449468967) (lf 7449468967)) (node (lf 8265082710607389065360) (lf 13691240524) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 69826975096895) (lf 101164197134344) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 48929945346069) (lf 123154631311456) (lf 48929945346069) (lf 48929945346069)) (node (lf 105016045559963) (lf 1008900882987483180) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241869901) (lf 137997836664840) (lf 6241869901) (lf 6241869901)) (node (lf 3195173) (lf 792710506137124876) (lf 3195173) (lf 3195173))) (node (node (lf 14966579351) (lf 109961363914776) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 1117019159478976566) (lf 46734412161093) (lf 46734412161093)) (node (lf 65427854647335) (lf 1130507971080994852) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490125) (lf 6272631657866327261206) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 286725) (lf 3375445) (lf 747680006213517334) (lf 286725)) (node (lf 12953313433) (lf 8486457120597125791768) (lf 12953313433) (lf 12953313433)) (node (lf 11953868503918762827780) (lf 16643981366) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 128108608643239) (lf 1130534359360454692) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 79791760605869320014209030) (lf 3506559) (lf 8560081975002093977638) (lf 79791760605869320014209030)) (node (lf 57727649128485) (lf 900805693421453340) (lf 57727649128485) (lf 57727649128485)) (node (lf 112163810721930) (lf 1116998268757950528) (lf 112163810721930) (lf 112163810721930)) (node (lf 974899) (lf 138004682096728) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 9328869430) (lf 999903577189843006) (lf 5435957257)) (node (lf 16040468655) (lf 123151745499176) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 14227816532) (lf 1728595) (lf 1728595)) (node (lf 14093884496544365527102) (lf 855758701897170952) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1261056275853246472) (lf 123153758814219) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 9224227824150620029082) (lf 136350985551916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241820749) (lf 1130531058946473992) (lf 6241820749) (lf 6241820749)) (node (lf 3227943) (lf 855760900920426508) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1138823) (lf 3277151) (lf 999881586957287446) (lf 1138823)) (node (lf 1008911880117485712) (lf 10201579544) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 56630151028807) (lf 109963645616186) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500509225) (lf 1130511270018580522) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 42334217707533) (lf 10200743947) (lf 1044926379995103270) (lf 42334217707533)) (node (lf 837765199746654346) (lf 85769021243420) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912724082885) (lf 112163608428616) (lf 114912724082885) (lf 114912724082885)) (node (lf 1728691) (lf 666607516339306504) (lf 1728691) (lf 1728691))) (node (node (lf 3422773267) (lf 900822184887795723) (lf 936859779073704010) (lf 3422773267)) (node (lf 11215908654132681342992) (lf 918828887084285996) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544200349672429731908) (lf 1117009264277127252) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3449251) (lf 1044909887320686600) (lf 3449251) (lf 3449251))) (node (node (lf 50031738740763) (lf 136348771008632) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956063) (lf 954868679756480566) (lf 69823350956063) (lf 69823350956063)) (node (lf 123160269275294) (lf 1130534357749841932) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375413) (lf 6272568606372032331796) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409392645) (lf 3457387) (lf 909811793030365210) (lf 1409392645)) (node (lf 12013887651) (lf 774704904928591900) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852101) (lf 102261695660090) (lf 48933703852101) (lf 48933703852101)) (node (lf 58830516477995) (lf 138001461477438) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 139271) (lf 10469212171) (lf 855780692129726512) (lf 139271)) (node (lf 97318390292645) (lf 864785690750451752) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 13422641224) (lf 6376005711) (lf 6376005711)) (node (lf 206716307046488) (lf 6125057697579801018376) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 46731190542357) (lf 12886040640) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824099) (lf 7822320301741961707564) (lf 12550824099) (lf 12550824099)) (node (lf 135254830104726) (lf 126458870415456) (lf 135254830104726) (lf 135254830104726)) (node (lf 3244303) (lf 8781316788803793485836) (lf 3244303) (lf 3244303))) (node (node (lf 1279072873654468628) (lf 774702704831594520) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12953575613) (lf 112156226453558) (lf 12953575613) (lf 12953575613)) (node (lf 7181459523) (lf 1130496975025029142) (lf 7181459523) (lf 7181459523)) (node (lf 3162431) (lf 747678907909849108) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1105927) (lf 3473785) (lf 792723700276658212) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 837755298638151708) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127556839309448) (lf 900825487046672448) (lf 127556839309448) (lf 127556839309448)) (node (lf 61030076833839) (lf 1130517868833275972) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695889) (lf 837764098019508268) (lf 114361557975110) (lf 1695889)) (node (lf 8707709974640019669132) (lf 12482723880) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 8486511192379956658252) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007709) (lf 765686708141637640) (lf 1007709) (lf 1007709))) (node (node (lf 954848892909928580) (lf 116557561708628) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261784) (lf 116559775957036) (lf 136352328261784) (lf 136352328261784)) (node (lf 52233044189211) (lf 1130480481410842632) (lf 52233044189211) (lf 52233044189211)) (node (lf 3490073) (lf 7010501415318493364236) (lf 3490073) (lf 3490073))) (node (node (lf 4228112407) (lf 8486340027006813945880) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 7114276918) (lf 5033730115) (lf 5033730115)) (node (lf 129757943185572) (lf 1130511268944838682) (lf 129757943185572) (lf 129757943185572)) (node (lf 3211591) (lf 882786896731209748) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155659) (lf 3539285) (lf 792716002487304214) (lf 155659)) (node (lf 15100780697) (lf 954846692342661144) (lf 15100780697) (lf 15100780697)) (node (lf 14295802051) (lf 7527136375461634375738) (lf 14295802051) (lf 14295802051)) (node (lf 131407143526567) (lf 138001058676774) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 900803497552822404) (lf 105562444922887) (lf 909828290939273254) (lf 900803497552822404)) (node (lf 10920940888539839889416) (lf 8265060165114212745244) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 51132727140427) (lf 1008911878103760960) (lf 51132727140427) (lf 51132727140427)) (node (lf 811059) (lf 6051162634893771505672) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 7113981963) (lf 1044942872669372484) (lf 11879456909)) (node (lf 12819226791) (lf 8456454184) (lf 12819226791) (lf 12819226791)) (node (lf 6107586627) (lf 1008922871877861460) (lf 6107586627) (lf 6107586627)) (node (lf 17248821441) (lf 7674728314962298044424) (lf 17248821441) (lf 17248821441))) (node (node (lf 10268893321) (lf 126452293746699) (lf 10268893321) (lf 10268893321)) (node (lf 12953559227) (lf 900822184887795766) (lf 12953559227) (lf 12953559227)) (node (lf 53332690034767) (lf 1130485979237498892) (lf 53332690034767) (lf 53332690034767)) (node (lf 3457321) (lf 999876089399001100) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204363) (lf 3440993) (lf 6272640667264605274138) (lf 1204363)) (node (lf 3422855203) (lf 918820090991149084) (lf 3422855203) (lf 3422855203)) (node (lf 12027736546106405347334) (lf 918836584605384762) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15638257865) (lf 138000118513706) (lf 15638257865) (lf 15638257865))) (node (node (lf 81000834017446539126980612) (lf 85771235541020) (lf 792726998811541546) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 1008892085552283676) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 116561655005256) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 8559955857719852957704) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 102263910252602) (lf 1044949469739286608) (lf 12013707411)) (node (lf 106114751766673) (lf 11543167020) (lf 106114751766673) (lf 106114751766673)) (node (lf 117112149942421) (lf 123153758814298) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178761) (lf 6124985642184786214924) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897410068490) (lf 7822122132363240767512) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251527134608856825886) (lf 12885426230) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1585320401457348696) (lf 1130496974890811412) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506485) (lf 675621313871790100) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 828753601907441700) (lf 4630683653)) (node (lf 2751766563) (lf 900805692213346332) (lf 2751766563) (lf 2751766563)) (node (lf 48933166948361) (lf 123157785346106) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288167125515646877738) (lf 16845832280) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 253963) (lf 9328574504) (lf 1044931877553094704) (lf 253963)) (node (lf 103915460059277) (lf 94565113888808) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 1117002667207360584) (lf 7449731147) (lf 7449731147)) (node (lf 140754200477928) (lf 738665110377365512) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 5704425477) (lf 1117002667811340360) (lf 5704425477) (lf 5704425477)) (node (lf 20669939732) (lf 109962706092076) (lf 20669939732) (lf 20669939732)) (node (lf 66526426865737) (lf 123153758896224) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178773) (lf 675616914617319436) (lf 3178773) (lf 3178773))) (node (node (lf 10537361557) (lf 837753097467379736) (lf 10537361557) (lf 10537361557)) (node (lf 12953575601) (lf 13690830902) (lf 12953575601) (lf 12953575601)) (node (lf 1859779) (lf 137998776188950) (lf 1859779) (lf 1859779)) (node (lf 3375425) (lf 792714904183635988) (lf 3375425) (lf 3375425)))) (node (node (node (lf 581639) (lf 3219847) (lf 1044936279626416164) (lf 581639)) (node (lf 95668720124038) (lf 7379562406379015110684) (lf 95668720124038) (lf 95668720124038)) (node (lf 58829979623499) (lf 918839884214009920) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503516619794991923246) (lf 138002265882694) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302663) (lf 11543085063) (lf 111063023157322) (lf 1302663)) (node (lf 3288719399) (lf 12885426216) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502259728) (lf 1008918475173527628) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056429) (lf 792708305905909768) (lf 2056429) (lf 2056429))) (node (node (lf 10256524826167014998022) (lf 1138778) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1531963) (lf 94565114265644) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 1130493675550572552) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277083) (lf 747674508655378444) (lf 3277083) (lf 3277083))) (node (node (lf 1302679) (lf 864774697379168280) (lf 1302679) (lf 1302679)) (node (lf 13624713411) (lf 1035951066443415606) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 137999044771866) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 7674755343157132083220) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548883) (lf 3342681) (lf 936849887629803542) (lf 548883)) (node (lf 12953264273) (lf 1116976278525394968) (lf 12953264273) (lf 12953264273)) (node (lf 14295834821) (lf 864793390150582330) (lf 14295834821) (lf 14295834821)) (node (lf 1071984270166999206) (lf 1130514568285077542) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 221195) (lf 837753102903230488) (lf 1044936279760633894) (lf 221195)) (node (lf 90067113590792198824411146) (lf 954848888949997596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 105561572851776) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 630578720528236552) (lf 2023651) (lf 2023651))) (node (node (lf 14026940553) (lf 1138742) (lf 111056580591686) (lf 14026940553)) (node (lf 1450033) (lf 123153758814248) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 1035944469642133588) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 74772696842248) (lf 3195139) (lf 3195139))) (node (node (lf 12416393365) (lf 9060728938) (lf 12416393365) (lf 12416393365)) (node (lf 12953559197) (lf 1008908577555300406) (lf 12953559197) (lf 12953559197)) (node (lf 69825364451407) (lf 1130496974353940492) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260715) (lf 8781559983183671934988) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597587) (lf 3359079) (lf 792718201510559770) (lf 1597587)) (node (lf 6644129827) (lf 85769020833820) (lf 6644129827) (lf 6644129827)) (node (lf 48933166964805) (lf 112162668904506) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030211084387) (lf 138001058758704) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 112710479093893) (lf 864776899690758172) (lf 909820589123387434) (lf 112710479093893)) (node (lf 59926403964965) (lf 126454307012636) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886822541) (lf 1117002666804461640) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798647) (lf 675614715594063880) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 12483387450) (lf 14161207443) (lf 14161207443)) (node (lf 105564995960976) (lf 837764095804915756) (lf 105564995960976) (lf 105564995960976)) (node (lf 14295793812) (lf 126452293746778) (lf 14295793812) (lf 14295793812)) (node (lf 3293449) (lf 7010429357724455305228) (lf 3293449) (lf 3293449))) (node (node (lf 711654513434574986) (lf 85772107743256) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105565935583390) (lf 954873077803057206) (lf 105565935583390) (lf 105565935583390)) (node (lf 15101321425) (lf 1130507970007253012) (lf 15101321425) (lf 15101321425)) (node (lf 3424567) (lf 693635712381304852) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 3391859) (lf 828755800930730020) (lf 11074084997)) (node (lf 3020201989) (lf 1008892084880850972) (lf 3020201989) (lf 3020201989)) (node (lf 57729796874249) (lf 126456320278586) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742765) (lf 138001460543550) (lf 7315742765) (lf 7315742765))) (node (node (lf 385055) (lf 123154362794024) (lf 909831590682116158) (lf 385055)) (node (lf 130304007577765) (lf 112155286749224) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448523) (lf 116561923440716) (lf 14027448523) (lf 14027448523)) (node (lf 140754200363192) (lf 6494001586253917896712) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 117108525670547) (lf 116554273030155) (lf 117108525670547) (lf 117108525670547)) (node (lf 65425170161687) (lf 918828889097732140) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332287234073) (lf 15435907174) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326229) (lf 6272586616372495335436) (lf 3326229) (lf 3326229))) (node (node (lf 10537312397) (lf 83568923951128) (lf 10537312397) (lf 10537312397)) (node (lf 12953559217) (lf 1008922871206674486) (lf 12953559217) (lf 12953559217)) (node (lf 15638225093) (lf 1130525562327777302) (lf 15638225093) (lf 15638225093)) (node (lf 3506497) (lf 909828289731313684) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 3441021) (lf 909817290588504100) (lf 1122313)) (node (lf 1035923583015338118) (lf 8265006121918684200988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 8486457142587358347328) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040902830) (lf 138004682096710) (lf 16040902830) (lf 16040902830))) (node (node (lf 1695903) (lf 102263641554998) (lf 122058139484248) (lf 1695903)) (node (lf 4228243499) (lf 1008918473160097832) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556937) (lf 1117004865827848268) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941693) (lf 8781442887394336833544) (lf 1941693) (lf 1941693))) (node (node (lf 711652314142883974) (lf 8456454151) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11585104751532957843482) (lf 1008900881645305900) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584816600607743361050) (lf 138001058430984) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3440925) (lf 765688908372852748) (lf 3440925) (lf 3440925))) (node (node (lf 12819095707) (lf 7822320290746845429784) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 123153758814262) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 1130496975964553252) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342667) (lf 1044916484390453268) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 82469278236694) (lf 1138821)) (node (lf 1008893188419813520) (lf 10201415704) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 117111747289221) (lf 7822320309438543102010) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 1130534359494672422) (lf 1908841) (lf 1908841))) (node (node (lf 1269899) (lf 83568923705351) (lf 91265371258918) (lf 1269899)) (node (lf 102816082665643) (lf 116558702215196) (lf 102816082665643) (lf 102816082665643)) (node (lf 100344827939109294114947140) (lf 7822338331533634011208) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056403) (lf 6493920521460625080328) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 9060728886) (lf 1044949469739221062) (lf 1204243)) (node (lf 26941055115281) (lf 16643981352) (lf 26941055115281) (lf 26941055115281)) (node (lf 48933972369429) (lf 1117009263874359380) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293443) (lf 909801897425715208) (lf 3293443) (lf 3293443))) (node (node (lf 32437673631771) (lf 1032199) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738356244535) (lf 1116994970222805046) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913288357932668928030) (lf 1130514566540247052) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178801) (lf 1044912086343942156) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3342697) (lf 7453340374375221149722) (lf 872488965)) (node (lf 15235063971) (lf 7527046286976412385308) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 116560715481146) (lf 44535120453641) (lf 44535120453641)) (node (lf 59930565173291) (lf 1130517867491098672) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 7526974222789667537028) (lf 1008892087766876188) (lf 101166881636400) (lf 7526974222789667537028)) (node (lf 59926403915789) (lf 136349911810076) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062963875027648652) (lf 1008916276150272072) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2039929) (lf 7010456377123196321800) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 954868683447631936) (lf 1220629) (lf 1220629)) (node (lf 483379) (lf 864785693569187884) (lf 483379) (lf 483379)) (node (lf 14899888278) (lf 16643981402) (lf 14899888278) (lf 14899888278)) (node (lf 3244301) (lf 7674512144379207122956) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 10200875032) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 13422362678) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 1130525562193559572) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 7674584206371291693076) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 765702102512386084) (lf 13221601413)) (node (lf 94569074278532) (lf 85770363125788) (lf 94569074278532) (lf 94569074278532)) (node (lf 128106595131529) (lf 136351925076026) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906480301) (lf 1130525565012131902) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187979) (lf 9329000488) (lf 936856486981271620) (lf 1187979)) (node (lf 6936768500368374268044) (lf 102260621656104) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714443) (lf 112157300310092) (lf 16040714443) (lf 16040714443)) (node (lf 1007707) (lf 7674593206973476683784) (lf 1007707) (lf 1007707))) (node (node (lf 702645114753925252) (lf 14227767307) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93696104730988573316399126) (lf 954857685043019820) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691900407449987481624) (lf 16643981418) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3277079) (lf 693631314334793740) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 7379535382582227583000) (lf 1302559) (lf 1302559)) (node (lf 17248559281) (lf 1117009263874179126) (lf 17248559281) (lf 17248559281)) (node (lf 15906709669) (lf 1130496975293464602) (lf 15906709669) (lf 15906709669)) (node (lf 3195205) (lf 7674701299961603538964) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79790579942186610048679940) (lf 3359103) (lf 828759099599880230) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 9150449837458353291292) (lf 26940786663433) (lf 26940786663433)) (node (lf 113263389532354) (lf 954868682575216704) (lf 113263389532354) (lf 113263389532354)) (node (lf 131407076245678) (lf 1130534361910591562) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1140957193) (lf 112155286749191) (lf 104459510792254) (lf 1140957193)) (node (lf 7449600047) (lf 1008922871206674472) (lf 7449600047) (lf 7449600047)) (node (lf 941365585509941392) (lf 1117004866230616140) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 69826438225983) (lf 936849886690279432) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48929945346057) (lf 15033491552) (lf 48929945346057) (lf 48929945346057)) (node (lf 103916399583387) (lf 126455380754476) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241869853) (lf 1130514566271811592) (lf 6241869853) (lf 6241869853)) (node (lf 3227941) (lf 855785093665898508) (lf 3227941) (lf 3227941))) (node (node (lf 14966841503) (lf 900803496814116888) (lf 14966841503) (lf 14966841503)) (node (lf 46734412128261) (lf 126452293746742) (lf 46734412128261) (lf 46734412128261)) (node (lf 108203214782563847118798918) (lf 137999715713060) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178833) (lf 6493992586751244533782) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 548869) (lf 3391829) (lf 747680007421476886) (lf 548869)) (node (lf 15100797081) (lf 954846691000483864) (lf 15100797081) (lf 15100797081)) (node (lf 13490495683) (lf 1032246) (lf 13490495683) (lf 13490495683)) (node (lf 135805726957799) (lf 1130496976098770982) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 684626317392527492) (lf 3539327) (lf 855785095410728998) (lf 684626317392527492)) (node (lf 57727112224777) (lf 8265042150715703230492) (lf 57727112224777) (lf 57727112224777)) (node (lf 113263322349706) (lf 105561572720704) (lf 113263322349706) (lf 113263322349706)) (node (lf 1007699) (lf 1130531064717836382) (lf 1007699) (lf 1007699))) (node (node (lf 5436219409) (lf 123154631229494) (lf 936856480001867844) (lf 5436219409)) (node (lf 11745452199) (lf 126450683035688) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 1117009263874228308) (lf 6107603027) (lf 6107603027)) (node (lf 115457101795695841518534718) (lf 8560145008904202862600) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10268893333) (lf 15436144742) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150619963546) (lf 11543756844) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820701) (lf 1130534357481406472) (lf 6241820701) (lf 6241820701)) (node (lf 3260711) (lf 909804095509413900) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204359) (lf 3318163) (lf 6272631660065350516762) (lf 1204359)) (node (lf 1335331) (lf 85765531172892) (lf 1335331) (lf 1335331)) (node (lf 12027628456416746422278) (lf 9150485882748046737466) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1621353597059530792) (lf 138000118366250) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 42334217805837) (lf 1116976279532273688) (lf 8781695105466144456742) (lf 42334217805837)) (node (lf 837764100167843978) (lf 10469720092) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323595) (lf 954873078205808712) (lf 130306155323595) (lf 130306155323595)) (node (lf 1126035161941164210) (lf 7674512142180183867400) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5570256915) (lf 954865381221548043) (lf 1044946171204403274) (lf 5570256915)) (node (lf 11215908654132681310224) (lf 94564040228908) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12544200349672429731860) (lf 123152416637018) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3514795) (lf 5534689831825006821388) (lf 3514795) (lf 3514795))) (node (node (lf 85231410240267290920763402) (lf 702645108377616408) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705591) (lf 105559156588598) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 1130485979774369812) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 6493929535256949604372) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483134469) (lf 3539307) (lf 936833390794637338) (lf 2483134469)) (node (lf 15235113123) (lf 94568469331996) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874309) (lf 12482986042) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288176133265261609034) (lf 16845832262) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 253969) (lf 1116978478555529244) (lf 8560145030894435418160) (lf 253969)) (node (lf 97318390292621) (lf 900814488306286632) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 1117002666804592712) (lf 7449747535) (lf 7449747535)) (node (lf 141303956300009) (lf 6272631650169745866760) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5704458261) (lf 1116998270033264704) (lf 5704458261) (lf 5704458261)) (node (lf 12550824083) (lf 900814489514475564) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332425) (lf 9150621011627589025888) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260687) (lf 6051207673089068548108) (lf 3260687) (lf 3260687))) (node (node (lf 1279072873654468620) (lf 8486276976612030644248) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115691389105) (lf 1008918473160097846) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181459491) (lf 1130500273559961622) (lf 7181459491) (lf 7181459491)) (node (lf 3277119) (lf 8560036929110215540756) (lf 3277119) (lf 3277119)))) (node (node (node (lf 73735) (lf 3506553) (lf 8560081973902582349860) (lf 73735)) (node (lf 88859811084653856798556166) (lf 8264979100320919928860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127557309112456) (lf 7822338327135587500096) (lf 127557309112456) (lf 127557309112456)) (node (lf 69826438324303) (lf 138001863344196) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302667) (lf 954857684640038923) (lf 12348751942) (lf 1302667)) (node (lf 8707709976289488437388) (lf 102263037575208) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553310987325458780586000) (lf 1008918473831350348) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 893021) (lf 765686709349597192) (lf 893021) (lf 893021))) (node (node (lf 954848893111279748) (lf 123154631229530) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 16644513944) (lf 954857687458938924) (lf 16644513944) (lf 16644513944)) (node (lf 51133398212635) (lf 1130484879457419272) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522841) (lf 738667310608580620) (lf 3522841) (lf 3522841))) (node (node (lf 6375596055) (lf 102264782405656) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 737334) (lf 5033746499) (lf 5033746499)) (node (lf 127558517031076) (lf 137999044624410) (lf 127558517031076) (lf 127558517031076)) (node (lf 3227975) (lf 936830091722801172) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286731) (lf 3178841) (lf 792716003695263766) (lf 286731)) (node (lf 12953297041) (lf 1008889885857890328) (lf 12953297041) (lf 12953297041)) (node (lf 117111747322053) (lf 7822284280641524072506) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805726941351) (lf 1130507971215212582) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 900803498022609030) (lf 702645113813434392) (lf 936849888703545382) (lf 900803498022609030)) (node (lf 1400875) (lf 918820093004709916) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 126456722931776) (lf 59928820162635) (lf 59928820162635)) (node (lf 679987) (lf 6272523563778688778248) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 9329000502) (lf 7674755369545411149892) (lf 14026940557)) (node (lf 16040452263) (lf 123152416636968) (lf 16040452263) (lf 16040452263)) (node (lf 6107586579) (lf 123159530176596) (lf 6107586579) (lf 6107586579)) (node (lf 141303889002688) (lf 882780299661443080) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12416393367) (lf 868363) (lf 12416393367) (lf 12416393367)) (node (lf 12685107373) (lf 918836583665713206) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701915) (lf 1130488178260787212) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 1044912086343794700) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335435) (lf 3490145) (lf 828753601236353050) (lf 1335435)) (node (lf 2886000675) (lf 954848888546983964) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 8265060181606887161914) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835915977) (lf 1130525563669954602) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000834017453136196747268) (lf 837755301926486044) (lf 855785095679164458) (lf 81000834017453136196747268)) (node (lf 26941055131661) (lf 123155772080156) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 954873080621727816) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121147447) (lf 6493929528659879837704) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 1008908580441292858) (lf 1071971067906162768) (lf 14161191059)) (node (lf 864788446912544912) (lf 1116987273641377836) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295908548) (lf 126450951569498) (lf 14295908548) (lf 14295908548)) (node (lf 3211529) (lf 6272559594774731063308) (lf 3211529) (lf 3211529))) (node (node (lf 102815008792731) (lf 702645110793535512) (lf 102815008792731) (lf 102815008792731)) (node (lf 96114251522628260181950494) (lf 1116998268757737526) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457348688) (lf 1130500273425743892) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522869) (lf 6125012668180596998164) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630814725) (lf 3342703) (lf 747687702794911780) (lf 4630814725)) (node (lf 3020202019) (lf 918820090991263772) (lf 3020202019) (lf 3020202019)) (node (lf 57729259970569) (lf 9150593969139103825978) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288176132714901618730) (lf 138003608961118) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 385035) (lf 102263909990440) (lf 909823887658270768) (lf 385035)) (node (lf 130303739125901) (lf 11543085096) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 954875277229064268) (lf 6375989319) (lf 6375989319)) (node (lf 1153058410315186360) (lf 7674584199774221926408) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 83418980732527781374738436) (lf 109960223506504) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 169328146415636) (lf 9150485875051465343020) (lf 169328146415636) (lf 169328146415636)) (node (lf 48933972287513) (lf 136354475212896) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195157) (lf 675616915825278988) (lf 3195157) (lf 3195157))) (node (node (lf 10537361549) (lf 864774695634255896) (lf 10537361549) (lf 10537361549)) (node (lf 17248559295) (lf 1117004865827602486) (lf 17248559295) (lf 17248559295)) (node (lf 1859747) (lf 1130514567211335702) (lf 1859747) (lf 1859747)) (node (lf 3408193) (lf 8560081965106489327636) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122439) (lf 3375485) (lf 855774093852000292) (lf 1122439)) (node (lf 1035923583015338118) (lf 7527136358968959959068) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979639883) (lf 112163071557696) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503584176538449985582) (lf 138002668585030) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1433735) (lf 11543085067) (lf 114361558040656) (lf 1433735)) (node (lf 4228259887) (lf 954873077803057192) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632368042000) (lf 126457528238156) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056381) (lf 7674638242969750470664) (lf 2056381) (lf 2056381))) (node (node (lf 10256632915856673923078) (lf 136347495645191) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 34638576050203) (lf 11543461932) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357961290) (lf 1130494775062216712) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326235) (lf 747674509863337996) (lf 3326235) (lf 3326235))) (node (node (lf 1564831) (lf 105563317338136) (lf 1564831) (lf 1564831)) (node (lf 14161584323) (lf 123152416636982) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616163) (lf 1130525562596212762) (lf 61029942616163) (lf 61029942616163)) (node (lf 3195211) (lf 909808494495481876) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548899) (lf 3359067) (lf 101165136805910) (lf 548899)) (node (lf 15100747921) (lf 83571340165144) (lf 15100747921) (lf 15100747921)) (node (lf 117111478853765) (lf 105565599039546) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108013067185963174) (lf 1130517866820010022) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 352267) (lf 900803497418096664) (lf 1071957877524906022) (lf 352267)) (node (lf 90068884478223274941366282) (lf 8265096193911231774748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 136352327729216) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023635) (lf 5534689829625983565832) (lf 2023635) (lf 2023635))) (node (node (lf 1450129) (lf 136347495350279) (lf 1044946171204288582) (lf 1450129)) (node (lf 26941189365801) (lf 15435874344) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728707) (lf 126458065109076) (lf 1728707) (lf 1728707)) (node (lf 3227907) (lf 999873890375745544) (lf 3227907) (lf 3227907))) (node (node (lf 12416393353) (lf 16644104312) (lf 12416393353) (lf 12416393353)) (node (lf 12684992669) (lf 1035930175722176566) (lf 12684992669) (lf 12684992669)) (node (lf 69825364451359) (lf 1130500272888872972) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309867) (lf 936825694213242892) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597603) (lf 3424615) (lf 792718202718519322) (lf 1597603)) (node (lf 11208532131) (lf 10469310492) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 918836587021303866) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030211084363) (lf 1130507971886301232) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 112711552835717) (lf 954848891969896476) (lf 999892582073565226) (lf 112711552835717)) (node (lf 26941055082509) (lf 10469851164) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027697860) (lf 1008916274808094792) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16712130791) (lf 7674521149379438624776) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 102263037575175) (lf 12013756563) (lf 12013756563)) (node (lf 105564995944592) (lf 102266124582956) (lf 105564995944592) (lf 105564995944592)) (node (lf 14967005335) (lf 868442) (lf 14967005335) (lf 14967005335)) (node (lf 3326217) (lf 7231790286609372577804) (lf 3326217) (lf 3326217))) (node (node (lf 837756402579759242) (lf 9150287705672744402968) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 864796144299262110) (lf 109957203165238) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 17248821471) (lf 137998641971220) (lf 17248821471) (lf 17248821471)) (node (lf 3473719) (lf 6125057704176870785044) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221568645) (lf 3424627) (lf 7010528450110397169700) (lf 13221568645)) (node (lf 10773096719422698307588) (lf 85769020948508) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57730333745161) (lf 1035930177333149754) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315497005) (lf 1130514569895690302) (lf 7315497005) (lf 7315497005))) (node (node (lf 647199) (lf 123154631229480) (lf 104465953390654) (lf 647199)) (node (lf 103915728511117) (lf 6040240168) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966989007) (lf 9150539935839179931724) (lf 14966989007) (lf 14966989007)) (node (lf 2056315) (lf 828753600028393480) (lf 2056315) (lf 2056315))) (node (node (lf 117108525703317) (lf 116557561413716) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437512784544503578662) (lf 112161729380396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769369) (lf 136354877866086) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162391) (lf 7010456379322219577356) (lf 3162391) (lf 3162391))) (node (node (lf 12684861589) (lf 83569997692952) (lf 12684861589) (lf 12684861589)) (node (lf 12953526449) (lf 1035944469373550646) (lf 12953526449) (lf 12953526449)) (node (lf 15638225061) (lf 1130534358420930582) (lf 15638225061) (lf 15638225061)) (node (lf 3522881) (lf 101165002588180) (lf 3522881) (lf 3522881)))) (node (node (node (lf 22541666230281) (lf 3473789) (lf 936838888352776228) (lf 22541666230281)) (node (lf 26940786663461) (lf 8486367050803601473564) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385855918090) (lf 954868681233039424) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407076245678) (lf 1130517869235929162) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695919) (lf 102263909990454) (lf 127555697705048) (lf 1695919)) (node (lf 7449468971) (lf 13690830888) (lf 7449468971) (lf 7449468971)) (node (lf 123709085524113) (lf 112158642618444) (lf 123709085524113) (lf 123709085524113)) (node (lf 140754267504828) (lf 855785093397463048) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1253401) (lf 8456454155) (lf 1253401) (lf 1253401)) (node (lf 11585104749883086422042) (lf 123156845821996) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321755) (lf 1130507969201946632) (lf 6510321755) (lf 6510321755)) (node (lf 3490077) (lf 828759097855049740) (lf 3490077) (lf 3490077))) (node (node (lf 14966579355) (lf 900803494398197784) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 126450951569462) (lf 1613893) (lf 1613893)) (node (lf 65428391780423) (lf 1130500274499485732) (lf 65428391780423) (lf 65428391780423)) (node (lf 3375437) (lf 6272586621870053474326) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1044917583901933590) (lf 1204357)) (node (lf 1008911880251736216) (lf 1116976278525526040) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 13758931077) (lf 900822186095870010) (lf 13758931077) (lf 13758931077)) (node (lf 66527500755017) (lf 1130500274902138922) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1400971) (lf 83572212580376) (lf 1044926379994955814) (lf 1400971)) (node (lf 102815948431523) (lf 9150539909450900865052) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939109294114947084) (lf 918844281186779208) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056371) (lf 828743704423596040) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 9329164342) (lf 122052099637318) (lf 1543675923)) (node (lf 35737416572945) (lf 1032232) (lf 35737416572945) (lf 35737416572945)) (node (lf 51132995624981) (lf 116556689129556) (lf 51132995624981) (lf 51132995624981)) (node (lf 3318163) (lf 936823495189987336) (lf 3318163) (lf 3318163))) (node (node (lf 50029859676187) (lf 1106046) (lf 50029859676187) (lf 50029859676187)) (node (lf 69823350956091) (lf 102263037575222) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357382577569822) (lf 1130517865075179532) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211569) (lf 1071933684510818316) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 3359083) (lf 7674701303260138422298) (lf 1409359877)) (node (lf 11476983971) (lf 7822194192156302082076) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745223) (lf 954865384040333370) (lf 57730333745223) (lf 57730333745223)) (node (lf 59930564976683) (lf 138000521166896) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 7527046280383705464964) (lf 85771235967004) (lf 1044936280431722544) (lf 7527046280383705464964)) (node (lf 11068262641749675245580) (lf 10470015004) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1695823) (lf 126457259802696) (lf 1695823) (lf 1695823)) (node (lf 1693419988264484952) (lf 693629114103578632) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1946329107) (lf 105562445135936) (lf 1946329107) (lf 1946329107)) (node (lf 417827) (lf 105564659515436) (lf 417827) (lf 417827)) (node (lf 135254830104726) (lf 1032282) (lf 135254830104726) (lf 135254830104726)) (node (lf 3326221) (lf 666609716570521612) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 7084324427007554584600) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028272) (lf 1117002666804314166) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181492323) (lf 1130534358286712852) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 6494001592850987663380) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 828759099465662500) (lf 11074183301)) (node (lf 1368103) (lf 7084387479601361141788) (lf 1368103) (lf 1368103)) (node (lf 128107132035209) (lf 12483280954) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 1130531062570352702) (lf 1957999) (lf 1957999))) (node (node (lf 1187975) (lf 1105960) (lf 107764488273988) (lf 1187975)) (node (lf 8707709976289488486564) (lf 1008908577555300392) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845519) (lf 13690945612) (lf 16040845519) (lf 16040845519)) (node (lf 1007675) (lf 747672310840082440) (lf 1007675) (lf 1007675))) (node (node (lf 7822122132367603810436) (lf 1117009264881107028) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 136902151184537) (lf 8265096202707324796972) (lf 136902151184537) (lf 136902151184537)) (node (lf 12691900403601361141784) (lf 1032298) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3293463) (lf 8191048000041778364428) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 7527109335172172431384) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545776) (lf 116556688949302) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15637979301) (lf 1130500273828397082) (lf 15637979301) (lf 15637979301)) (node (lf 3227973) (lf 855765298966937620) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79791760533807327459983364) (lf 3383707) (lf 7010555472807673069606) (lf 79791760533807327459983364)) (node (lf 57727649128487) (lf 864776898818342940) (lf 57727649128487) (lf 57727649128487)) (node (lf 927853687049044106) (lf 1008911876090445888) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007735) (lf 114357464399952) (lf 1007735) (lf 1007735))) (node (node (lf 3288473613) (lf 112155286749195) (lf 1044939574134489150) (lf 3288473613)) (node (lf 11879702699) (lf 116555346772008) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322190992) (lf 1008922871206723668) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 14093884496544902529118) (lf 101164197281800) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 48929945329673) (lf 15033171979) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015911276699) (lf 11543593004) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321749) (lf 1130517864806744072) (lf 6510321749) (lf 6510321749)) (node (lf 3260709) (lf 936849886958714892) (lf 3260709) (lf 3260709))) (node (node (lf 10671595673) (lf 7822338305145354944536) (lf 10671595673) (lf 10671595673)) (node (lf 97926090784102505085681668) (lf 868406) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 1130514568150859812) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211601) (lf 738672806958759958) (lf 3211601) (lf 3211601)))))))
set_option maxRecDepth 524288 in
private def p37286 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b96377805100a6076a971c03d0e3e0204133872d002e1c4c3f18428a4a7135492952e1899a134473652a98fda1c8e06d87230e951c7e3c087890e261c7c39687eb25514b7e3a280daa5bb4a9417886e1254e37747138d7109a234c462a81a50e33036c3a087450e261c6439687e725534aa404052db87c64b6606d84290e8a4b5e42d87e6a5ab1e2441387eaa5a701ac0368e12a5a3025c17886e125a2131c6aa8d3118aa0a4c191879d0e261d043c080db259e06946ed52d19c2e39bc96784d10f121c7c3f5842ca59f08bc13352cd8bf24b22929c09b24a54b2e0ea821aa5930f9c21752c780660aa2962c30905514b0e2688e38a47f027491f52c196fa2dfc3308b86a57f2c641498ae4a57b01f4001816aa31301548c44325820e131c19252aba556131c6bf52bb8e761e7e436879ea573028426a80f8a56f4acc06d52b1a562036a95ac85b0eb54ace3ad885b0e894ac63a392afa36205aa956c0db0e8a1c643ad8170a5570bc4952832581b61d2419287a38e3e1e8a954c00708514a9e04a80971bb94a9608381031afd4a8e11b805b04b948d604d81d524694a864358756a4cf01a4933529f82ee021a94ec07d2537036c91cd2390e594a66039826ca52f212c3b64ae18dc20a4c573866115c14a56186922ea5271b841e383b2a5230c241dd528f85da01ac370923d077a0eca946c30d0775495e92b8780a517073c935528990d61e02943c06f010d4a169379280a50721b43b452818dde1bb437082e305ce027c184927ca4ff0b9c93ec239055149ee43587e2a4f3036c3a292778e3249d63f38426a4e71da4938c86d0e8549be0f786e124db0c0c1e683b6a4d71b84934c09d036d499e091926581b6498e3a287190eb605b2930c6e10775497e0fa9210a4bb04a40ba525b8eba212c3c3525982d601f43ab925790d61cb292ac86d0e9d4926370809f2491494e2548482a34f02848d352518e3e1e22927c881249b21cc420524b8f12036c38f8748a47f1b8491f524986120a92923ce51248b1b84921c3c9076549061178264a47f04c40dd523d864248ee06d879d247321ac3a05237820e0c843ce87130e82036c2618e74a46b016405d5233899e39d2918c6e101da03bc1dd522f8dc20eec0fe81f9245b1a748b9522b8dc248a607080e30775489e039830d244b08dc136408d80de0232911c6ed0d36015402b85e8a443450435f521f804600dc12e521d80ae459290dc6b124331c0490bc87d0e5621be43786e8a42b04440435213882a14ba908c6e1241f02740dd51438d56450a1dac69d0d2615021d9c3b501e60eca3dcc40f0a5d1ca639487b8a3d747ac3dd42438482090c353520d8c5e1b32393c52710161b0c3938866a417160c2d6520983460712903c6ab23dd47868f087baa40b217c3d3c8730f4d1c9643087250fa20efa8f9c6e90b5e47cc4385203905e1c9c3ea83c0a40308f401c51ff8d661c0a8fec72b23f71f341e051f987820d648fbc7cd0f6321fc3d851f5900e47ce439882aa3e314440ab8530a3df1b6438147a98f520f0439287d0a3db21f48f5c87f0f4947a61a691ab8dd246ac3d4485790ae1a428f3c7751013218c4044817902e21fc3b847658e4e1d928f2c81f10621f028f1c87f102d478643f885ca3bf1c943da8358a3bb1b841c28387068a0a8a8edc77523b3218c3d451d786120a828eac3070545474e32c841b096d143e283850f07fe00643ed886b0e2120b62d5850390c2218c41644f989f2039428151d18d660e841ab51cf803e00d421151cd847608e48df51cb870a46fc04f823906120a8a8e4c06f0226021a8e3c12d02b947160c3812902b946de8db8f1f08763c528dbd1b71e4210fc78951c3864647063c0886b0f390e26370838f071146fe3708388a37b038407285a4a3771ae436947c590d61f128dcc3930ded46de22884391e3146d6037811103260222000c007000600042618439084e05b48d9c7e92363212c3ae51af83e216928d6c0eb01e200e28d5c86310e908f611d823d0d4d46a60508d83234f136c24351a58d721b328d1cb8523430e3c62e519f822207b40c6821aa33b137c07c519b8d2a1a8429f46d58e161b528ccc6b70da5465e26084eaa32b163c2d75193822207b40c6821ca3230444037918f832e021a8c6c19502cd462e0c3812902bd089606f80ed0441087e11280e1043d2d065a0838f18314626037845f0115461e2da84d70a01461619a918381e608828c0c6e118b545fe0378113011545f6037845d011545ee08b83d7066945e627387e322ef21ac3fe5175860a19ea8b9c6930a7d150e2a186970a7945c62dc86f6a2df16cc37b516d89ae140407085a4a2d735f42b58d82a2d307c410d821d22cf1c3437b447f81420fb423f516580de045422d808aa2c707c42da84d70b494586037811508b6022223fc4a509aa11fa8afc6e9077e21c443987cea2bb1abc2ab86c2a2b7197434e9159872e1bda8abc3950ded45562bd86dd08da194c8a9c56f22a31ba440b914f90fe21ba8a6c23f0541192e36e865308da192a160c2c10dd21e6c4288876a2971a748a4c65d0ded451e36e857b08da15d28a2c5770ae1450e36087012283217489fc87f10f944f6187826ca27718942a986c4a2731abc36145158a26145401c51378d8644d6342834aa2671b7c1a1839d06e109d611f830704e9) (ReplayFast.packedGroup 6 0x4eb607a80f30cf14eae98b87a0a75317b433e53a79c664df470253a585ea0bac71b534b807a00fc6c9934b1b554e8e17e8e32a4b3019c95e88270f120994009800524b14af603387350ebe4af2919c4d324654e863708beb073e2e4a3e3c84b0f8d4e7e07080f306694e7671b83531b8d4e6e370830326714e6695a876a982b2eac60a52718032036c9388714a72f209c3cb527d8dc237dc70f809f24f94e569ca8df0a6fb08e49be539586de38ca3efc85b0fbd4cbe094932ea7271f2c3f65391878e0cd29c7c09b0dc20b1c152538d860a19e28e2c1d523894ba697480daa717016c1659389847209729c3c74301b549ce1b780db24e6069a9c2c0db09da45dc3a053839c3e0dbc71b5381813e281a9bfca2107854df6370809f058a0a9a9bdc06701fa02a403f9379a62e1cf29bbc12302d54dd61b78294a44b01cc9125373812e0a529b8c30305bd4dae0bf817d1b4d4d7e18d83c2a6bb045c981c3d71b514bd61cf83bea4731bbc37686e105ce0b94911c2ff0551281e3708a068f7b21cc3de479590961e528b9c117066937e64018db38f961cfa6d4c3010669325604d810d05a64bd2601d26f1bbd288643087d08e471c8c4014a07847e0c1c15449b39366050c0a38a9a9367281c0a589b2932b10dc6f2490d860209b2485c6c112131ba442f887310e11e363d5835590a21e320dbc1b706aa37e49b0890b17564d7c37786ed121236a491f81eb24224a2c6d380331b160d4c6d98dab07ae09b41838daf1b5a0b8c1578c9492134d846fc83a706aa1a749b58df926c22eac9af8355074e24240a38a2092131a741058abb0a62052c68f43a98d261a7429d41b786aa4d846fc8bab26be1b844848c03121a2f9448783a9075626548b981770416081410c81b717de36a42c7803f1bde16948b184bf1bd6379c082843d242b036c91c807ea2e726544878be518060d546fc936112162eac9af8b190dc245cc6d481eb242206dc01982131b662fbc1eb858f1b5e36f413e85a51b5603dc13651739bf24d84510899512162eac9af8b1902f205fc9ae83d71bda243c5f28c030dc248fc0f592111b8e06dc019827d0426370c5f7826d0b1e03dc2d28dd4932b26546fc936118060eac1d4890f17ca24345d5935f0dc235ac91f81eb24224a2c6b481b7023a35941098bef0b1e35d46c183d70b4a35cc25f80ff25592656487835526c237e45d5935f0dc21a7408889950416081452b81b70a6236a40a58bd8932b242c911808686ab0d5491f917286ab37e45d5935f07361bbc375921506aa06541ef43559bf22eac9af9215032635ac0c38dc1027a4d844858de106be0d52485c995074e242a1aad36116320d546018c01067a0d343d787d910d24dbc14382811bb248946ed4355a6c237e458c8343074e0d541a98d611bb60d3491287af1bb21f641439302a42b4d846fc93711b8228849b98d6b00de014c90a537382fa37b2510c9d7074e28829b8c07102524db60f681748e4f141c2a885790e4d489618092249bf337e49b18169076945ce34e812b242207dc8b94df98dc22c641d9937103ea0eec1868303248a4db47068e3504ee37e29b8c3c91bc14dbe35586c0a6db37840f7926f24be4a2c019801f2502097240cc88110e620629b5c5311a3d4da68e8827706954d9e35786c106ae09fc1df51fd8d261a742c5853e8f7747f43dd486190c621829b2c74901b54d8e6f1923f1b954d766e4923f1bc1201e4398806a3030cf41a64bab877a1b845d5935d23014d7e370935ea6c31b8462c535f9756305264ac6e1166a2e0c1d38b2a97572eac1ce83a719292eae601839f17554d761d08b98a6b74b3c9acc5ed0ce54d5e19e834aa6ab395c2668e60a6a7027437082a7054a00cc0799210a6a3089c153534f83d64a2a91fc1f3247d4d2e04e86e126954d3604e86e1007a00fc6cc8db5269704ac0e981b8a6930d0c1d38372a46b042c91a534786224d1626c867890fb21fc43e92068e9f1d3c436872ea68737743218de8a58348bc94a92470d361a4c960534182220634043516ba2d635aa99fc4df0cf14cf626c80f8a677133c709533983ea0eea99bc2831be54cd608492e6a6670c4433c5331846e0972917c311245d4cbe03881f902e94cb607a8678a65712fc33c5329832e0f24088821aa55f065c90a466ba55e01ac3a3878701b619ac135478f90d61e3a981c8690d8137d66fa93031b294c9e0848086a583186c960471380d60bc406d87410e261e74993528f813e0c2437082a505564a3a993c6e107660ef4193532589064c24244803d01554c8e42d8784a64337146d68d71263f05e40b5531d820603fc6b2531b84ee09f46b64df5856e0abc6fa53198322021a98bc85b0e614c06035827d26014c56034816ca627190c70a531189a2384a956c06925594c3e08380daa61b21fc3dd530b81ea0eea984c0a10906366c2548e6ea60f0d2c982d2050d811e7e3c8879f06454c0e1568d90a36b014c8da5301807e01f297fce150bf239b295dd2bb01594bf6436873aa47748ec19152fb9bb617e46f35217820e458c70b514f8d221ba48a788528e07485c38152f9a42e481a395c72b10fa47ba97bc10f25eb016c05d52f3812e01ac11792cf052e1e0c978c86d0f214bbe03592cea5db069462a52eb9c2a35f4967810323854ba63a0886b0e714b9e04d80510175)) (q (ReplayFast.packedGroup 6 0x216c3c2874310da1e441b783a90b161b5c37094491c2a38ec117827d05360a5496786550b7e191c2fd884110e6220437f8ae6a893384417a809503c2019c06d874510b61f9c3a1886d0f221da4147839b075211c473592bb1d0a0c4c9ac842ea88f384417a809503c2019c06d874510b61f9c3a1886d0f221da41d484711cd63a12a21c3a928864f7c73e54439c220bd404a81e100ce036c3a2885b0fce1d0c43687910ed20ea42388e6b1d0a0c14a13d437084d3a1603392bb084e10bc22085ed0cfa3a1295dc4d709be3a0a735c067288538460f083a9012a1b84a1380a109b6120c2438489006e0fb4708943f140e4fb415482a705fe0aac7358e751c2638e473184c704fa010c98492bb288d39ae26884c31cd64f74a05804326f202b2a1fce270986458c7154e1189b6028424383ed07c200ac01b839b00ce1b84a1f8a0727da0aa49dd82ff01b61d043a2886b10b61cb43f3940b1c2251247094e1180ce109c21784370bf23842a1fc4db0142121c1f080671c4e512c3f3885b0e8a036c17493ef2745509e1d49427287e131c266944fa2c639daa1fd42705fa078404a806701b61d1442d87e7287e4e047148e27289b4e041f3944b80ce109c2208e2ca88710f4213543fa84e0bf40f092cd08d650fc0f080951c260bf403380db288603bca24c09f0e8a216c3c2874110d61e7439682fd276e019c3708e3904fa511c15582a70066089c11c82651bfa0d4c9d78dcd02ee05d2a23c2fd0645510e04f86e1054a0aaca215445821603e2a21c74110d61e7417e8e39288309f4191543f85fa02540f0806701b61d1442d87850fce507c70a92ff1c7609f41338017085d507e04a806701b61d1442d87e707ce3644a0f8426a87b027c3a0886b0e5a019c37082a9047237cc02082830102507e2208e189b230f9c03380db0e8a216c3f3941e88d7027c04a806701b61b8417f937d271e0a9415482ab044e36442358e6ca83b045c07c446b8e8621b438a874110d61ce404a80671bfa366c020846a9b23025403380db0e8621b438a874110d61ce46c88041287238546c983e7283950e603385f904f2492a6c8c74310da1c543a0886b0e7202540338dff1b220f9c01e941da83a02a2966c2fd012a078403380db0e8a216c3f38e291c0e389c03392cca84f0ea4a138e7d28721304a1dd1631d0550e6719809f140e0e6c9dd81e1012a019c06d874510b61f9c73a943587ce50d4a1bc4411d0950d60338426a8671d1442d87850e8221ac3968e33013e281c70e839b27764edc03386e1274e0bfc13c8229275e0aa41328177005200cc1a981751bad509e26f9427285f0c3c33c5427a7be50b4a179426a8630d4c92c542fa85e39b471384c127ce39baa17c4c9098638a49f38e76a85b0bbc17c8e08a84f4f7c26f81e1012a019c06d874510b61f9c3c294271c4e50a418593a8a853019c3708e131c4e38e404f830b055209f41138266a84f137c03393e307ce10bc21385ed088219f41858e2ca7c738a49f393e2a7bf137c9c653cf82463a1e1a992ac9c073a1c04a81e106de380a743c0fd020a4f7a701ce8905ee509c73984d1279e39047018e698dc2317c3308c589c07019c06d874510b61f9c38c842927960a0c1f18e871c06177c73453cfa84e3a2473984d105ee019c06d874110d61d1442d87e7285201cc3fe93b706024fcc740942d279e5002a16c0a107c250ae242848909d150a67448e7309a2019c70d85f90859509e7398437087a39a423f8e80a84b186ca11c5f918a54e3e17f938ea84319048a7541f8bf210ba235d409015211aca0ec1a10031505e1579416a83302840339418a837036c3a0886b0ffa1d1442d87e70142506621e84e90912109c1f08484a82f4f54a045245a48a3832a0ace55076e0f1c7235413a76e1b84a06ce0f281a0eda9f9c0a127e550461f6940f821a12f29f9c4d502364fcc243540d878e3832730d2471cc1502e0338e1d1cea390c735827d008610dc0405409807a02b2a03c0e506691c4e13e8712a80b0eec72b5403820613249e553ff8982019c1f393fea803019c9ffc43d08514ff62f68674a7f7040c07e8d96a7c34f8406d53f98ffa13a29fbc067087a10b29fac015084d4fce01580f8a7e30c441dd53ef89ba19e29f6c6e127d7027c18582a9006e137424353e380ce1b847148e77013e281c185810527c54fa61748678a7cf13649f2c30b0cf14f8e154843d1c2a08e417c8dff01b609e402093e18e8a4c5c04053df9b46494c74053dd9b4a494c74153db9bae39840918c5b86de06b237cc74b01b508ce62d8299053611d437c8232a7b3216c38b53d7a746388c17b8e608b3f1bf42cf53d58912120a9e9c17902d94f4607080f306654f3e2f68272a79b06dc9a18df088f3190c23c53a385ea4e8a11ad317100108ce11a82330cae453a238c2f506de005400b81ad08e20a6a9e5c28908861c660338718a7934aa4216499587c20fb44ca8426a78f0ab459c52e1a5c239d42648e7ca78b1d0406d53c3a74a0bbc71153c1a54e3774117924aa77f133c6f353bd899e39529ddd3bb05f60bf470753bb9c3a0be473053b99c4638a437e856b1a694ede0f681f12459492e9258266a76b190c711485590e6215434853b3845e0dbc1558294a7431b849d0839d0742312a9d8c6e1174e321c1d38c10a75f019c13c804100f9) (q (ReplayFast.packedGroup 6 0x216c3e587e70e9610b406d81a51cd111f621e84c3280a0ea49db82990b4a169c119809500ce507c7308c33282a069406d927708f950567349414a83f10f426180670cf20ba4188830b1c46383c71b822f04fa503421383e107ce513c72b540d8fd6209c3c4935904cd50161d4823328a6507c18093b705324c9411986e1280a019c14c83a9276e16942d3843d09865032a2ac10d28a1504e2f69412a83f08cc1d4941f28a7458c9378e589c3313440338e1907c20f9ca2792ff0c7210b2a27c0a1090d48c691880f89c3313440338427085e11042fc8e18a83f08cc14c938d1cc2507c2fc926f1c1d507e033829907524edc2d285a704664e34730843d282b1344a09d2d1085911f626887410e8a21ac42d87fd0fce139c213842d09120f8423e92fea81b0f9c21392d18fc621ac235c7fd09d90a6611983a90d361a4c26f8e61053239542358e39252a384c247c61b04fa2c5c58c8661163d11ae9db80f70dc208cca0a829984660ea426f8e6109ae1a6c34982991cb211ac71e92951c2e186c2fc827d162d11ae9db80f70dc208cc1d484d7053239641db83c71c950a6611983a909be398426d84bf0b16025403386d70dc210f423582f705324a5472b85670c8631646af81a501b61d043a2886b10b61ff43f384e927fe123c2fb870285330ea426f84d7053208cc730846b05ee10f426d84bf012a066c033869b0d261b8430d92d10c8649dc06d81a518b14b460338e3b1c2a4bfc13e92d0a4ef1d1442d87e71cd710f403392dc853308cc1d484db0532395c9498e488533503473582330752137c730846b05ee10f425f80e501ee03c404a806707ce190c14c826f044e0a6c93b8792853317b49ff87e5066621b41558791053150361d484db01ee08cc9db86e1280a12fc04a82330752137c730846b05ee019c0d293dd81b61d1442d87e7087a4b761f384269cd708cc1d4846b09b603dc9db86e11cd64b7472b83b7078e392296ec3a909be1a4c34d861b0466398407b93b70dc2190c62985f9281939ae11983a909be398423582f709b612fc07b8095276e019c37081a501b61d1442d87e7282617e49ff940488d708cc2359381252a388a235c3a909be135c235843d0466398426d84bf01ee03ac0cd869b0d261b8430d8c31054a0aac61b81a51cd231563708c54986f30cc04a8067283e38ec70a827d247530ce17882fb1c1130c603380751c3e381c13e85f925b911ae119846b270230ca235c2330752137c73084db09ae1a6c349861b08d621046118c31271e30ce9378e22986308cc9378d9898471bb405184910972308a420c6e11081308e3708c33186e1984618446b846612fc07b8095276e1b840d281a318460fa4235938f1c460edc1e38e2088d708cc1d484df1cc2136c25f8d9508d6364a611c2330752137c73084db097e38a470a846b85f611aa1f4c03d07ce1244055873d10b61f9c735423387520fa40828233289513be26b8e6e84670ea41f480fd020a513c04d8103287650941b780fb276e01d434d86930dc208cca28938d09de4f7430d92530906385c25685f908de118c611545180e60c0407c42338752136c119544fa2c6367a277d38d22c639dc741864309dd50ee8b18e3ca84b458c733cd9f271e38aa708ce33271e3692119c3e9020a03f408180cb0752019c26b92bb1cee38f46cf83e7271e38ac1b78643046621b43f284270dc201e457142338ed21e443f7823289df1a6c34986e1284a385a1f4c3a907d2136c7338e1109de512c73cc4c7285e39d2277c0a10752136c24383ed1cc64edc2d285a7090612247098e79271a38e4a25827d0086019c22480810e62216c40084ee9cf339d4263944a9c23399c1d483e909b6384426884c31cf250bc732c0a109b6121c1f683e1006a00ac9db85a509060dbc370938d1cca13d42378c249ccb02549db80671c2e38f4732822f04fa010c21b80810e5a21ac38880190242048c6dd8dd102ea062c7254e79a8760ea2733c3a9276e0fa426d85a50b4e028424383ed07c2120c2448e1105ea078404a806701b61d043a2886b10b61ce43fe87e71cce398c0218e791c264c9471c940f26120abc056540f8892139a992c0a1090e0fb401584830dda0c049f9940f01f139e61f480a10752136c24383ed276e1694241848907c2384417a809503c2019c06d874110d61ff43a2885b0fce399c73180430e8621b438a87390b4e08bc00c81a1264a39c422984e69ccf019c213846f888210dc73343e987520fa473c8e6d1c220fa41b786e108de3162a25d1631cdd39e626484c3289d0fa670882f503c2025403380db0e8621b43b487910fde0fa473c82331cd939e61f483a90bf639d4a178e78a8930c0433c4e79875217ec70882f5012a0784709822f1cea39e4a23c6732887019c2f6924b04fa38e273cc3051cf14f3e0f08095279d39e62fd86791ce917ee26f8e7487d3384417a809503c2019c06d874510b61f9c3a1886d0fde1e443b4836f0752162c36b85fb046618e41f484268c73110473c43e98f221da404a8015002e0fa40d3829b0afa18e48a9423386de0bd40f080950dae1b842b6856708e2190c1194841a5fe31522fdc3a90bf6210473e942789be50ba420ce1105ea02540f0806701b61d1442d87e70e8621b43c8876908e2511c18794268bf7510c70882f5012a078403380db0e8a) (ReplayFast.packedGroup 6 0x50ce04a806708ee4e04180819d07d219e49eb80db00e608cc9db86e128660dbc625892d0dfa03e408d8e8287d3067423b9381012a019c1f4944927ae036ca2e8e5909ae3972a2ec74310da1fbc0ce944908ee4e04119809528ba380c26b84db257611e473b544989be136474044e19c46396473093f308f2395a1f4c58b0751067623b830100e608cc04a93b70dc21384a2481e124de045c07c809b014224b472a8d991cae06741f45449a89211dc9db830124c151262708477289250bca308e54a76b4ed472b5461a70208cc9db86e11cea4c94713836f188a51663218e6ca893138423b9381046602549db8067087a51249eb80db0e8621b43f78c5b1c46398423c93251cad316e3a2885b0fce1d0c436876908ee08cc04a93b700ce4c94213944d002a316a701c233012a3a247178e0308f239eaa24d44908ed138623b8301276e1b841dd84e088f30f9c23c543783c23952270c4e11caa11dc9c084e104661b84981ce2706de311a270c4e108ee08cc04a8067087a50dc0f094011cc2136c72b83e728b24c0c3f8543788ee4e0427093d7286d51769c08e2f09b651363a2885b0fce4e04a268e28a86f10f423b809500ce036c3a2930390b61f9c98154338e8e212c41282330b3e50ca981c30100e609cc2f6842c89c311dc9c08233012a019c36b86e109be1374a0093031caa389c7398e6d06de0bd46228c4b01b618fc32286fb0e8621b43b487910fde06ac0d6847109c211caa00c1e103c63972981c09500ce500406d9303286e0bd4722543788ee4e049818e20a8034c0c26e843d280a3912981c0e5260611da9fad3fd24db1d1442d87e70e8621b43b493ff28020a6472b4477a76e1b849368476a4830bcc9204c1fa82a397223bcc1f046611dc9c693f51ca94ed604f93b512d14fd67308e0f0d361a4c9fa447788ee307c72c8e0f04661a6c34984d91caa186c7318e60983f11dc1199437097e51749c6944b097e4edc2d2823303361b8426892e11d06028424193f308fe13d417f846f272a307aa2ed46124663a24268945ca8c312fc9c65437875211dca3081e1012a019c9c693bb01b61d1442d87e71b663864a254db380ce39d4a1b8db2a8c308cc34d869309ae137c95d84ef1c2e4fd630d8e62a5a3046c7384e638bf234c2270c589024e04948a744779cc611dc70784e1276e4fd42d2938d0b4e395421e92d11bf94fd6119809509be136c72a8e611cae17e41f393ff28b24f263f293b390da1fba23bc4771cc712fc26184c7271a39d223bc4e108ee4e349dd8e629ce3027c17f80f89cc74edc9c6809503c2019c06d874510b61f9c6fe874310da1fbc3c887690e8221ac3fe872d0b4a169c7098e751ce2114c27384891cc639b4735c0a10905398e11980952792124423c8d9b271e389a6fec067087a36ca23bc1e109c2025403384df09b64eec06d874510b61f9c23b8e131cd6385223bc09503c2019c06d874310da1fbc3c8874110d61ce426d80f701d608cc3708dfd087a17ec7368e6308ee11cc3218007276537f604a81e100ce036c3a1886d0fde1e443b4874110d61cb426f84db046637f47368e63279211ca6fec09503c2019c06d874510b61f9c3a1886d0ed208cc6fe836f259b4fd40d64dfd812a078403380db0e8a216c3f39433259a17e49be871927fe09e46ff44e189c237f472a545f898a39ca6fecdfd09c208cc9c6945d9ce639d437e8d3ea8b7019c06d874110d61cb40408005249537f62708dfd1ca91236246914ea8b311e42398e2309224e3c6cc4dfd89c2019c119945904661b847398e131cea1bf4625836f1c4e4df46fe8279161951660f084bf01ee03ac04a86e109ba39b470982f901b61d043a1886b10da1ce43b487910fde398c239800708e24ece713938f054a366c15580ac9cc70be407280eb012a122424584911cc6366c9c7805d1c4e4ecc05f53c983c20254033800708e20204713827926fa37f2270c09500ce130c21e84e1271a4eeca2c8e5d03c64f22a2cc4e1271a4eec21e84c3012a019c0f093c981b61d1442d87e71b654bfe703938f1b2536ce213842d07c20f9ca2792ff1cf9138621e84c3012a019c2708e5d1c1e078c6d98e61277617e49e44db381ee130c119809500ce137472b83e71b664ff49ff4db38fca1f9c436885b0fde1d1423980db09220bcc3f6cd99271e388a270c4c309c6025403381e10fda4eec27080db0e8a216c3f3874310da1da43a0886b0ffa1cb40f080e501d610f42618233012a4edc033842707c2001c00a848500fe06a42448177037a139c2d3821c8fdb13740f080f701d610f4261809500ce1b84a0280db05ea0be49f18e0707ce4e3c15284271b260aac3f684911b665022a02c0670e861d14436885b0ed21f9c213829983c208cc04a801507ce06b41b793e284670ea4119829902060414a0a926f287511f69998e6085330a6494a9404853311f411982991cc25014937848f8d361a4c709848f1c71501623e82331ca90a66119829908fa4ccc72a447d875208cc23e9405252a5052a2bc007084d501623e9405053208cc1d4809500ce515c73084d11c3230cc3f3885b0e8a036c0d291630d261a6c30d8e170bf23152a2bc47d053208cc1d48679062250568b18e5888fb0ea49db82990b4a169c119809500ce130c21e847d270250bc73092951c460bdc27688011006)))) (q (q (ReplayFast.packedGroup 6 0x25403393bb01b61d0c43687ef091e1b8407580f709ae135431c8471054918e67198e030bf24ee223bc6930d36186c70b8e631d050a6609283e9033a025414c86390df64e9471f884108ee383a420c09500ce036c3a1886d0f221da40928639091e067411986e106de24b40d681ab002606f414a82ab055e0ab4a2388409c7f04941f48095033a1bec9d282990c7211dc70b46fb824a0fa414c863927ca389a1f4c1e1282a500214cc29907d206749d2848f0466025403386e101b61d0c43687690f221bec707836f125a06b40d58013037a0a5415582af055a21066c992f71be51bee3a2885b0f0a1364033827d26b50fa6247812504661b8470b83e91cb10a662478233012a019c37d84d927ce4fa471181e101b621043a18431086e21b471287690fde11fc14c867927c6038c239848909f91bee24781250dc2385c7158e5905f2027c18582a503c211c61558470891f04940ce82331c7a123c37d8b6b96d638e26fec34b18671aac9824b6ba52a382472186ef0d361a4c37686e10bf2186c6978c43160e09e4619828f0c860a4c71d8b6b24a60b8a619ce1f061249f237dc48f073604940ce8e3d0cbe136423e448f833a38e40ce8e3703c2025403386fb1c860bf406d874510b61f9c092823318664e042474c339c8638f493684d71c311bee0ce8e39033a38dc0f081251c7a4f9c247ce1f24c2110471f4125833a049425f84c3098e39d473c93331c72131c26184c11cea517c11986e11c263954736827d27da4fd4a1f43e984fa4fd2093c27d248904961f4819d024a049c94a848f248d049e1f482330dc2049c9c093031ca9049e09283e90466049a246d23b24960aac9a84471812a019c119827d274248f2093c69b0d2630cc73a4125a76e1b849f883e9033a08cc04a80670dae1b846fe92dd270250bc9e184df09ba50047368e731caa389c06d836f0e863114625886d0c7e191437d87690f221fbc23881ad08e6049c092848ca5bb0fa4a1b83e91bfa4b740ce809526b2383c9f282ed08ee388a9acc3e91bfa0bbc96683e91bfa4b7433985ed012a019c06d874510b61e140ce9428a5bb067404a806701ee137ca008e131caa0be413e80db0e8a216c3c293fd1c26019c96794289bfb067471c4477845e511a1f4c2330d361a4c1f48477252a491c619c61b186111de1f48477087a08cc9db806718660784a008e610b4a30c42d3941298670fa4619938127ae08cc23b843d012a019c06d87410e8621ac43687fd0fde37f47308e2308f225b427493d51cad37f61f48c3327024f5c04a806701b61d0443587fd046611dc21e93b71bfa4b361b792dc9bfb38cc69f84ed0dfa169c2d28e2e98670fa423b8233012a019c34d86932776186c6fe8c3301b537f63a2885b0fce37f2936c6930d36186c71b8e091c86390469ac6fd0bf234d21f4c4772666067423b942f07d20784a0f43e9887a067404a806707d24e9406d87410e8a21ac42d872d0fce498496e836f1c1e09f4a2b8080a4c30254033819d274a036c3a2885b0fce1d0c4368769051e08cc9c192cc87d306741f49261285a0bb4707526187d211dc21e809500ce036c42093ed06164ea49364841812a381c13e935928b50fa60ce8e371c3e4fb41f44477846621049c08477252a49840f094011cc2388c26d8e570c8634da930c23310824e0423b929527ae10f404a806701b61d1442d87e724c24b741b78e611a7e34dc330842ca5bb08cc93bc6e1188d49867118e331a7e34dc37e86611c5e4ffc26d8e2888ef03dc9db86e109be4ed407b93b70dc20eec26e819d012a019c23b93a501b61d1442d87e7087a019ca0292dd1cad11de26e8841270210f423b484184661a6c34992610c362104619c1e11cc230c669f8d370cc234c2420c0f7276e1b841dd819d24c230cc618828f012a019c06d86930d36186c21e8233286a5134a158e1b1c1e387426d836f24ee2102a26c6930d36186c3708e092706390c2fc8c42a86b0a3c0ce8c33046630dca158e0f1d0a3872a15c09500ce036c3a1886d0ed21d04435872d0466066c13e945b010217e40018e61272a06b261bce371d0a390a619d3bb1866491a618c19d01ee03ac370819b09c610f49308c31054a0aa41558037012a019c06d87410e8a21ac42d87fd0fce50ac61b94351cf950ae21e942a98631a4c34d861b186238ca930c0f7276e1b8426f9261276b0eeca005261a4c24ed2a24c08128671cb443587e3084d49869db80f724c14fd61b78adca76b137407b80eb087a067404a80670dc24fd49da82a904720fa47078e371bf60bb413e804127c10fa621e819d012a019ca1683e8a7eb137407b819d012a019c9d293f501b54ed626e8477833a02540338e1f1c460bbc1f4d40501b506769db84770602067425f83e9276a19e4919944b1ce54ed61f484bf0602132499293f3271a4b82992d3251ced0fa625f84c309824c94736419d833a0fa40f0926f28a650021f4c47706024edc37083bb07d2067423b8301270201cc11993b709de19e4a308e591cc2046c9f993b501f113be2778e2718b639547398e858dc20dbc37e8c4a98b739d431cc4d91cdd0fa623b8301276e1b841dd83e889c3036c9d9874287d3067423b8301270208cc04a93b700ce0fa433c93d701b61d0c3a2886d10b61fbc3f384e12866316c7019325289a18e41f384791d09) (ReplayFast.packedGroup 6 0x363c13c92e2925301e46f88ddb0bf21a4c34d861b05fa041425f8067046637bc37e898d01b61d1442d87e727ed067603c93b70dc20c142778c37033a378c72c809d0376009ca0e807926c6378c370809d276e06ec0958db502f24d3403384bf09ba395c72a83e712510676182867909de01e4349869d09be2dac0ce892d925a37aa5b5c07909be08cc25f80f101d613bc61b8305276e019c370848f1bce025c17a923f0376036c6e6811d02561d146db885b02f21d6c0b58b6b06a6384a0cec07909be1374349869d033a37a4496d23f0a890676496938100f2137c11984bf01e203ac2778c37060a4edc03386e1033a48fc0dd8033023a04ac13785ed27fe04943f482f5109637146d6875d27a50676496938100f2137c11984bf09de30dc1828ddd05ea0672496c07909be08cc26e84bf01d613bc61b8305276e1b846228e15091a37a417c80971259311603c84df046612fc0758305276e1b8462281bb00660aa469782f51b670be47034d2f87ce026421e84ef186e019c93c4c4580f2137c11984bf09de30dc1828ddb05f20672621c09d0376009ca0e4c3780f24edc07e81051b3e4a2c6f54c1fa7a636ea5b5c079276e1b846f38a07837600cc486492da47e06ec6e7811d1d0d24a621e943300fd210693d872c89df13649c6447980f24edc3708de31c46027423c448f80f24edc3708de708f2389a246c079276e1b846f48e2908f34b1c0dd423383ca07a46ea923f1bdd06769fe812580ce026495493fe80f34edc119812501f6040c0828079033a4fec71e809b16d60c4426c9230833b49bc03cc125020a040c119819d091e01e4a1d8c371c8101e624793b70466049408180fd020a067424684ef06024fcc4208e611cae190c584809504660494065848f033a21047308105276e13bc1808e55020603f424693f31cae11e43f8885b0fce0f9c0338079084d2106247836f276e08cc092810301fa04140ce848d01f613bc370892d28a2135c1d444ef891e4edc1198125020603f4082819d091a13bc6cc8e6124a6395c32186399c1e398434d86930c3639542fc8d2e89df1b84119848f06de067434d86930c36310c56e819d04661b846228c4b0cc238741308b92891f08cc0928103020a067424793fb2876387c04d8a0724da38e2247c12501fa0414a1283a8891b1a6c34986e11c7a39647418e6706de3a146228c4b1d02190c3308e771886136c992861a833b067426c938d024a040c082943b07510676092810501fa040c07d8233276e1b8471e8e591b3e399c182836f013624a407c812789be0ea2092c233033a049c09284ef248e4a54247931104fa1232277c125024e12fc99942999c76132c7204125824e08cc3708299108248cc31c812506de311462586670f09049609388412466049473084ef1cb921060938841061e4caa420c127024a21049de8c1e908336cc8b18e190dc208cc14c836f1082386c13e8adc9c33049c420933b04fa0a641b786e104662b72701c2af166536ce14c81251cb239bc09384bf285e049426484cf1cee39947404841824e12fca17819d1c6e0a644208e38960f4e849d84841824e04940ce84c9099e38ec7328e408533049c14c92330c721e1426891631ce51e168b18e888c73049c91981251d063a04277c4d12895123e9618e428533049c0d58e27099e50fc71741ab897e4f92093c233091e06ac14c9247252a049c246c69b0d262c3458486610c362c1a238c0f707750a6691781ab846611c40d5848d1ca906ae23881ab024a0fa404a8067091e067414c93812786036c3a1886d0fde1d044358739046613bc72c8e6108f2395c050925309aa505c6cc44efa59a11c2246c36f24ed11c614c93811c4e0a649c081251c56388c0d58e3307d20254033848f033a4f0c06d8747109620943a1886d0fde08cc8b1859f1c0506ae09283e9012a019c247819d05324e049e180db0e8621b43c88769061e11c40d58e5909b219f42f686091caa4f2c72f41ab861e049411980950dc20dbc49681ad0356004c09081bd052a0aac15782ad268a36ec6cf8e01285e017c07280ba88e30c3c9c08e2b09b219f42f686091c4e4f2c7184299824a0fa4247809500ce0a649dd80db0e821d0c3a2886b10da216c396879d0ed21e443c28471091a39541198125051e13bc9dd83e9012a1b841b78c45035a004c14a82af261218e437dd3131c3918e609283e9012a08cc1b781ad00060474370892918964edc033827d259e01f431c817702ea4f6a246c4711caa11c47098471024a0fa404a806705324eec06d874110d61e74247823304fa123423b8e75161a18e63708661188a0e7c193448d88e2389a23bc09f01b61d04435879d0dc2492c11393a1054e0aac1904471824a0fa404a806705324eec06d874510b61e143a1886d0f221da43a0886b0e5a123c119847708e212341b78e0f1cc209f42fc92ce891b1a4c34d861b033a08cc04a86e1188a312c49681ad0356310c0098121037a198414a8dbf28160aac15780611b4a043c05d447185324eec09283e9091e025403386e108e2383c7118e6104fa027c2fc848c88e3049414c83e9012a019c9dd80db0e8a216c3f3848f08e238747038e1901ee50f2238c12505320fa49dd84710d261a6c30d82331862025403380db0e8a216c3f38db288e308cc092829908ee1a4c34d861b07d2)) (q (ReplayFast.packedGroup 6 0x38a40bc80970eba036c25f8e79246639dc8b18e7a8ebb019c931466b819a0eac9c0848d0dc202749db81bb025604740928c43247e4e8c03380990cd61e1406d466b80f206dc9c086fb00ce1d1442d875b0cd6190c3ae466b8e8a216c3ad806712590eae0ce866b247e0eac0f28dcc87570494066819d277619ac370809d276e06ec0958c43247e0eac6978e38875703349dd8125033a19ac1d587890f0b132c26684c10f0a3a0a3c4d35305560264370809d276e06ec095811d24d606f4621923f00ce036c3a0874510d6216c39c872d0eb61e24503934b1b8636ac05481791b2601f41659336940f026403380db0e8221ac3ce82ab28811e260338dc71b5e38c470443ab940e39d20cec0cd024a01e40db819d2702123491f8c431c7e4e8c24686e1013a4edc0dd812b023a48fc9708079036e019c1d5809901b61d1442d875b0df61e24321892da7a636fa3c4c0670ebb4f4c6d646fb8df6375a1d5c0671c52373c6dc809702f2499214cce3b1c3e190c721419d824a03349dd8dbb0d261a6c30d92e100f237c46f48ddb0bf2067462a83ab1ab1067604c80791bbe040c6c840cd833a50bc61b819d024a01e49db86e10cd6027491f926b037606f4095867906160a6406681e50466371c6d38dc5007e4a2c8b18dd31b1a39bc9b582af08a64dea14cc125033a30dc335809d247e4edc62186e1037604ac33c830b023a50b403382990f12381c6e18dab1c2a025c0bc816d0eae1d74435884b0e5a1d1c49680da8f1306743c48672958b2b14561839f15a11e260ce93b70532049461b866b013a48fc62186e1037604ac33c830b023a50b403385ed18b609f470c92cf012e08bc3c49443104e1cd43af892d1b9e0d4c0b8492d824a13048b1892c98b7049471c4299986e384c092819d186e19ac04e923f276e310c37081bb025619e4185811d285a0a6413e8e190ce637546e78c5b1b7136de6e68c5b1b6d3756117809700ce17b4a2192cf09961e246ea8dbd104e0d4c0bc92bc8533049471d939d1b8e0a6404c92ac9c3336b462d8dc4986f30dc6ddd23f076934be70a8dcf1b7209f462dc35302f24962621d3b725164fea247c6e1013a4edc0dd812b247e387c6d68dc5091e381a61bc19d00f237a4a1783e70992049403c8ddf05de376c13e8679061637741178ded00ce11045b5d40d084d26369d293c31c3d24b661b8e171ba236ec71e848f82f24c020cec12509be386403c84df0466136461b84bf00ce377c6f48deb1bce0bbc04c93dc824b01e40db93b700ce1b840ce81251bc64d8c730809d03764d3401a812b1b6a05e4247809705ee190c72b84871caa12fc26a84db186e396472e843d03ce4852247c12508f20bfc7114125833a4edc3768125131a4e04180892d091e123427180a10906121ca089450931b049403c93b70dc226345b580a1090e379c01a81ba96d726340ce93bb024a01e40db93b70cd624b417f8e7528b248fc7148dc503ca281e370809d276e06ec095811d247e01e40db8067013213343218e071b5a37140bc835302d61d74425874701b603f49458d94931b06740928079276e019c4c680a10906121c244803507c20fb49088de51be24bec021843709a210bc3f1886b0fb610024c6c19d27761a4c34e898d247e15024c6d2e100f2019c6f88ddb1bd212342fc83e726fa10bc6ec87eb045209e4413878904cd24b63708c42891b01e49e64125824a123407b80f1033a4e0424786e101d64edc50345fb812e4ab2247c079036e4edc6f58df127e64d0a246c079024a123c07b80eb036e4edc370848d18b6379c0dd80330552389c3218e6d27e639ba247c0f701d601e40db93b70dc2135c95d84db1bd639dc0dd864300660aa4715448d8d26049407b8079276e1a7424693f31259123603c8233033a4eec07b80eb036e4edc370848f247e06ec019811d02560aa424680fd0bf634bc321928b1b3917ee349869b0c3638bc6228b6a891f12fc07b80eb00f206dc3708df11bb637a49a1809926fa4e3c1548dd91b1e089c07e9438824b03c407593b70dc204942478a070cd5123e03c8125091e08cc0ce93bb1319123e07b80eb00f206dc2fd84db28b2123a4c6c105097e03dc07593b700ce1b84335923f037600cc08e812b0552389c7098dcd1b6e025c1a981792561123625f8079036e019c246809701b61d1442d875b131a190c70a8dcf1c6236e24c6c0671bae36fc7188e1c891b12fc07b80eb00ce01d42468e071b8a02641a980db25664c82335c0791bcd049607b80f101d6067403c81b7276e1b844c6923f037600cc09582a9274619ac13785ed1cbe136c71f843d020a12fc07b80eb00ce04942468dcf1b72025c01f81792429397e0ce8e19131919ae37080f701d64edc0dd8033055204ac08e923f00f206dc70c84db0cd638fe0f28dd71b9e1bee3218dc48cd74e8c08284bf00f206dc033866b188a025c06d874510b61d6c37d80670bf2375c6df8e3186a64c7a335c6930d36186c08284bf01ee03ac03381251cfa38542468dcf1b7208bc04b866a9c3348fc9164d2fa5163692335c35302f219ac5fe4c459c6617e47034b6b9c66381c6e286fd06a62ff24c6c105097e01e40db80671be20bf44c69381254e4d0c26d82332835263603c8df105fa10f408284bf036e376c2fc898d2686136c494498d80f2019c9be938f1bb2) (q (ReplayFast.packedGroup 6 0x35ac370819d013e0bfc15486631bc1123e0ce828f091e1fb49be8dfb008e383c035812726aa398472b80950dc2027c17f82a9044e39541f385f90cce372c09180190e2a21b43f292c88ccf01e46bb819d0dc2027c17f82a9006600a43c446638226199a247c1e1012a049c9dd86e1033a027c17f82a900524e3c970866b0eb61e142478e151b9e39dc6ce8101279d123e376938f0972027c9be82ff0dc20a9415582a9005202540f086630d261a6c30d92d3044e0a3c3a987ef11b6123c70648db8dda12e41a98dd11b1a37342488c230bf20e9c67847efa71e0a3c3f188db25fe1fbc70b47e38fc62f8a46dc5f91cde366c3f7c491179619845e847e397ee11b45e44753812a375c7418e11274e39d409187528eb702540f086930d3a19ac2a24663a5c24b4c03c8d7d0cc61e143ad466b824e4b8496986e1033a027c17f82a9006600a415282ab271e4df41d487850cd61e260c681748f0b046c3aec4d701f11d6e349869b0c3601e46b78d871af645ac69a8d82824f067409382ff0cf11d5e08092ac8ea70f9c0238491020202b400c93d90e791c4e2488c2d19c60e9c5e2466b80f2198c6be46678052008498c466380f235bc6bf8d6d1aca0be40238491020218e697480ac833b1a6c34986e1033a198c9e681e11cae383c7118e610c86186c72a86390bf2069462946638cc6378c9ef82328cc74f7ca00448f82260f5c246c197043611c69728086833b0ed40ce8471279a120c0c6807108f1121e3218c58890701e434d86930dc235bc6bb8d7d1b0e0dbc321861b284635ea23cc175003e4d02238c12727190676038816d254e01e46b88e291c0e01ac0ce8e33099a063423c80db08e2377423ec47d1c5d11e67148e33099a381c035874510b61f9c23c4471a2c611c4715447d9c661a6c3498e270c3631149dc41898312021a23cce2707ce3114217419d80f235c4038818d271a38a42778e2b0982381c03580791ae205b495384df033a036c238c1011b2a0eae0289326833b38a471383e71bba38bc2b584c100f235c4953874310da1fbc239848b092238946ca8057264d05b60b682f505e6383a0b6cdb31c45049672480d58ad6393a066c305066901e637093b7019a4a3406693b70dc205b40508079037600d4238848680f3033403c93b70dc203549488ddc81ab049403c8ddf1bb609f40b68de7033a035c06380d5019a06dc033869b0d260eac923861b25f62b8456592cf25021c7c929843d1bd50eae066831127dd05b606693b70dc205b404e81bb00664b14370816d013a4edc0dd801f006604940668079036e0eac14c928b25024b0412e8df488df212c3a943aba45e03320b6c0cd276e1b8494880cd276e1b840b6419d819a0eac94a819c875711e4066419d875602849db86e1033a06ec01a848701ee11ba0cec3ab024a033403c80670d361a4c6ed8de71bbe09f4176819d248e186c26885f92782236c94743ab819a4edc370928d019a0eac23cc4792736310a23cc103019a01e460143ab819a4edc37083ab05d20eea1d5c0cd276e1b841d5809d037600cc9628479024a033403c81b700ce01d4370847d248e0a6426884cd2622198c3338e2704fa2b9c14992ea88fb11e425f9333019911e6066846f061211e404b80991c5111e603c81b7024a03341d5846f06120c4414c924700ce036c3a0886b0e5a123c32187131c2911be37093b7077603321d5c125019a0e6c03c8ddf1bd2376c1d584bf099a11f21d5c27d00f237a404c80cd276e1b84947816da7e21232092d26f019b01e49db80670dc204940668de326c6027491f81bb188600cc01a811d025605b472b8487090a395407b84bf09ba135426d848908f20aa49eb8e5d012e079c3ad80da82db01e40668de30dc202749db81bb004e00cc0db816d1c1e4e047118643227a39820b6c09900f203349b18de30dc202749db81bb025636d40bc926b037a0494621934d1c6e4c04397886d0e7605b40f38e5d282a4a2c6cc8491015505b609280cd1c6e01e49b18de30dc202749db81bb025636d40bc8c4326021cb44358757023a019c0b640cd824a01e49db8067019a02841d59381131a1e0433580c701ae08cc26d85a5289e120c1da83e107da122491f8de708de16d42138deb0fc645dc494466b814201e49db86930dc21a74335875d1bcd19ae05093b70d261b8434e87890cd61e123adc0670e821d14435885b0ffa1d6c4948c1f1ba124a621e84e88f0b01e403387848f1301e4033923f0f0b377c9538df10206134406d87410e8a21ac42d87fd0fce1e144ca944e8f0b01e46f884d11bbe040c26a94191bd51e0626e942e87570334092807900ce0eac06380d70466136ca2783b507c20fb491f8de51bbe379c6ed846f008609f4a2443ab824a50b406680a100f24edc37083ab1c72379c7098103247e06ec13e812b1b6d0eae09280cd01424edc34986e10d3a0eac3aed23f0cd706ec01a848709b615121d5d42d033a01e40338df11bbe376c97d84d1020609f41d5944f07da379421b945b0e3e003c13343ab80f2135426d89291bd5067603c93b700ce13749f6944f006a0fb49088de51bbe379c6ed8ddd008610dc081827d01021cb4435878126b5033603c81b7019a0eac9c0848d247e38fc06683ab27021234370809d276e06ec095811d024a310c91f93a3033a019c3358dcf1b72) (ReplayFast.packedGroup 6 0xa6449482a5822201bc10d822325ca169c15242999c7601e46be86ef0dd60ef41ef83270ea609dc6ff429581aa049c1d491630b1650b40f080950dae0a6414a84cd091a11f41d587130ace121c5d58e0d1c9618dc236806b020e2654374874110e221ac43987fd1056465c27485ad0872391a243c6e1182e32641d38bac8757049c06a83a903e2458c14c8295091a11f4266942d03c2025403c86e1090e0eac6b792171c2e01bc08881970436088c97285a7011210c427688030f961d2c4ca8931073e26721d5c09503c2049ca1680d50752458c14c81f1052a123423e83ab00d613348b192a501b61d1442d87e700f2458c6bf806b099a35ec1f385f9085210e46c044878b2a121a23ec47d1c6906760ce839f17a1123609380d50752458c14c8295091a3884247c6e106de123a246d16303e20a5423b83ab822201bc2464295a85a078404a8e431c3a3a0c03584c1020e036c3a1886d0ed21e4414a8e5100f216546c342a5811210c4276429580f2361c08881e1012a38cc9ca822f052a0aac1578da525ce48d40de87ed1b7d0a663759163285a078404a86ef077a0f7c15284cd053211f4243819700de0eac3a98197022201bc04f86ef0dda1b843cb4487813e01e43708d6f254a01ac06d92ab0e820aac43582a70f3a08e498d8326864b15b42b3914e853302540f0942d0dd61bbc1ef82a50dda1b8414c84770ea60b7c1928e071be60dbc1568b36864b458c23b8753032e01bc26683bd03c202541d5806b1bea0c946cf8e0104ee1d6a23bc0790dc235c41b7848685331b8414c938318b10a961de916303e201e46c38e431c3a3a0c08887530982041c702866308ee369415582ad25ce38cc10982a50b490ea606a812700f20ea46be8e7d1cf61bf433385951c91199e03c8d7d0cd61d4c72443a98cce01e41d487491b06393c2cac11100de027c37081970ea61654043466781aa049ca1681e1012a01e437786eb077a0f7c3338d7d1c2a38ec73d806f0ea601ac9198dff04ee1d6c2418d9c8cd737fc71d86ef0dda1b8471482df06de4f1a333c6eb024e1bbc1ef80d500f20ea433387ef1ade386c037856b0dfa25d4241866a8fdf199c23e806b0cd61fbc03c916b1b061bf4586938b263519ae266847d013e50b40f080950dde1bb437081ab01de038c33581970ea61e5e17382a70042021a3adc2b701fe48f2335c07922d6360c98e80db0e8e212c412859e8ccf11f41de942d03c2025403c8d871d1201bc0cb87532466198c1d58da48cc7381407f82b708ed11f604f80790dc235cc08881970ea611f42cac02100a248e4153447d80f24a1c6b943a9824e01e423e8d6f07521e5a241c0510cd511f606a812708fa120c1d4866688ef3874702806b04ee48f2152c06b013e1b8407b92bb054a0aac165923704ee38120d5c09f0dde1bb4370927f0549035609380790dde1bb43708595013e0c2c15282a9004200a411c82e7035603546be866b1c9106ae2ca830b2659035637686ef024e165404f830b0dc20a94154823905ce042c0148021285a078404a81ab01f2136426f92d30cc611dc33580d50e2511de370830b013e0aa411c80791ade45ac952931b27fa11da331c0791ae61d6c7204595a75a049ca1681e1012a01e43318d7d1c2a38a4035822f06de165402891911c9124a60cb8e488b2b38a471d86ef0dda1b841718d9d055e03fc599829516721e44436874301b6165473d91631cee130c73646638cc60ea68b183a891b701e4370916b1c0635923f7c05123211f8e3a380da8e9315ac5834663824e198c3a48e0706de1f8c02891911c191f8e7048e071c2e1bbc37686e105c612e46c98491055e2cc23cbc8db1c351d260938663285a078404a806b0cce137c2d287e300a21fbc1b7822f131a0aac494829523221e5c41387491c962656260930e931b014404d811100de1a6c34986ed25ce02fc10684b70112117430b86729253464471a47efa85a078404a8e1f1c5638b408387ee8fc7137c2d285a700d650b437786ed0dc20b8c25c892906de1f8c71e8d9f055e2cd4599892d88da2cc23f1c06b03c20254260892d1b2e368408380db0e8a216c3f18d9a925b13041b7811100d601bc0f080950dc2040424880db279e2cc43a082af056621ac6e38df70ffa063402a84e708620222494d42d03c2025470f8d951c5638b407f87ef8982036c3a28e2710b61f8e1f3843924e9199e035942d03c2199c3f1836f045e236c74084c10fdd236e33380510ad6464438947ef82220254720810701b61d0c43687690f220a5415592e7246a06f46de87ed8242069a3f1c05100de38bc3adc56b0e2619ae0cb93268ccf1bbc37686e105c612e4333836f0eb619ac71e8e81055e15ac599475b8dde1bb417186e11b2e368c2b58b331bea1c4c3a9c05523211c4e37786eb07be2c1a335c6e109222cc461682af0ad63902333c6e11b2a38bc715856b0e25198ea1681e1012a01e46b78d7f1ae235cc035810709820dbc11780db0e8621b43b48791052a0aac15782ad1aca35b404d805b246a042c6b380bb024206f40d3448f8c8630520cec6e117322e4c2368b8e824f049c0f8922d03da049e0ce809f0dc20bfc154802900f2123c6b5811301f2049c6f88ddb1bd2378c9c7869b0d261bb430d8de70bf2198c6e083530fc62ff425c86fd09ae37ba331c48f00f2))))) (q (q (q (ReplayFast.packedGroup 6 0x27c8eb492980be471a486c119230d030604d80c0817f026c05f448181421202242c0a1090909c6039827084df01cc137427380e609ca154c09f05510a8604f82a08547027c15148db813e4532153c09f054d0e16370838482eb01c40ba408980de0222047c06f011d02f604d80bc8177026c05d408b80de022a1c5c6e107150e1e370838687071b841c141b5813a06d20d9c09d036506e604e81b8837711a40dd4125813e04923fac05522fd1fbe08a918884eb01cc13a47ed80f2361a3f3c0791b051f2603c8d808f3b01e46bf479b80f235f23cbc0791af51e5603c8d788f2301e46b9478980f235c23b6c0791add1da603c8d6c8eb701e46b3475780f235923a5c0791ad51d2603c8d768e8f01e46c2474586224cf23a1c07100a24d023a0c07103da063c0ba473b83da01c40c3925c8e631cc442d87a1064d1c4e428879a8df7040c98046d7896645c2335c6590ded1656085809b017a02ec10d85950cba0e4c16f4667843a11dc10d46638e1a46e22cac10b013602f405d821d0436197416d9166890701c40f6878888fb197416f447980e207b40c6847888ef1c341c9914888e309dc19143ab80a20424037929e85330784035835326ed09b63ca876c8467209c3e441b7a11a0d4c809419d833a06da0ddd26f010d0676618936103462ada0c4c7cb0fe9036e02a91c881ab014c0c4408781b6392404380db1c89021e06a80db03d6066c0db808727021b8404e81bb004e00cc136830f0905021e06a819b0d2648fc06d81b70dd6021c37783df03d64a2c376869d08e211dc25c91630a7d036e04380d5013a01e437081eb0376009c00f92af1afa35dc04c81eb24d607340de928b247e01e46b98d69263a35946b382ef00d20794022819d01521cec4368743132a036c6bf84cb22c6360a0cec07905560abc9a98d7082db0b940868334810f021c03980d5247e1a4c34e890d00660a64908408781aa027437081eb037600cc04381258dc2488a043c6e101aa02740f581bb003e009c08b807902da021c1d58d76810f1b8404e81eb0376047400f802724d6045c945819b036e48fc34d86ed033a123c045808702ee082c2388233024a459422f85e2824b049437684b908fa38a473e8dcf1cee367404b81e502d6131c08092b684671b8404e81bb023a009c0cd81b7247e1bb418284ef01f212e425f84df046611dc7148dcf1cee367404b875688ef11dc583447188e23722247c0791ae9067608b83d7231e2c1c03c86ed1ade35f46b48d7106a611b4321819d1b0e13bc25c44839c42190c728447d960e1bec236819d06a6381c3218e1c88ef11b40ce447186a638320cec19d17450a660fb853e824b01a40358dc281ab03540928de91bce01b426482991bbe378c6f080791ad604449c08ddd05ea4a9c03981970ea6021c6ec801f0076014402b82ad090e363c6f28dc101fe12540f28638824b0494722812501aa11c471b80791aee04449c08e231cae01cc37786ed032e1d4c0438dfb05be014c02892e500ae0ab46da8d9908fa394a238c0791aee04449c080730dde1bb4912847105ca01441d5c087032e3912092c48301aa01cc23b848f0b2a04941d58e50824b0c3c583933f0249165608886930dd6065c047808725ca087c10d836b03e21b3422f85ba891f11dc08880d5053201cc37786eb07be065c0478087004201cc34986eb06ce4834138448780e64db223bc48306de0a6406a938100f21bbc37686e11ae611dc243848f15ba304418d8b3305be15b611b848c891f01e4a13916a890f03542468021090d11de03c8d7d08ee361a243d381090e042c04d80791ae601cc37786ed0dc20c3c24682371ada0b7c15680bb166608048ce916a891b0c3c94c448780f235cc6be86ef0dda1b841718d6511b60abc8b18b35166612e4496448381aa4e0414c80731c4201e46b881111c52387c37786ed032e1d4c04382df00a6014497280571b5a36546fa8e2508fb12ec0df849514790eae2478e4885330354039938105321bbc91286ed08e20eac1724471822e0c041994299822e0c0414c8334875701449a083b4854b07b407c429980f20f5c6ba412781b61d1c42588250b31035609380d51bd20a6415293cd1bc201e42ca8d6a854b377c8b18deb00f235ac0888ddb00d601bc04c8de3285a0eac152899503ca37040c68471233d0a968b18deb020e13040f880791ad61d0443587fd1bc2065c15243ab89be37b46ef91631bd6130403c8d6b00d61bbc37583df0ea6376411482770756379a14cc0d51bd202640938de31bb650b414c8de11bbe01e46b586ef0dda1b843a985951bb2377416f8277055a2b1214ccde30466377c0358def277e01e46b5806f0dde1bac1de83df0ea6376413b875b0906363a06ac127012a035472b8e0f1c6e11f49aa8299282a041c24684871c8912367308e0f0d361a4c30d8e55186217e40d28c54890f01e46bb87531bf609dc176806b24760ab42ca8e2288fb383c71b80791aee0a64a0a8e5b08fa37ec3a98e4488fb137c26082ed00d608a413b8e5507570f9c21c8b6a8533383c72e856b053239121d4c05722c10a6671b80791aee1d4c6fd82770b2a38dc6fd86ef0dda388c16f82ad15910a5603780550115035604a812700f20784a1680d5075207c48b182951afa385471d8e7d1cee01ac263810701b61d04435879d0ffa) (ReplayFast.packedGroup 6 0x1d3c03f4e75823e048c794474f8e9e053a739c1ef077139be3e783c09cdb07bc07183b89ccf01a49324e65823e06fc611c1df18461dac0d34e6380c600e272fc0e501c619e272ec5e90cb2196c0604e5985d608ac15682969caf13442f884289c2307d41c08e10925b0e044964e558c92394e1cd828f07050cde08680be86630cdc07183309ca347643e84e4f874e44e48a091ee9c97122c2d54e4984c2421a0b3c70b0ded05860b3801f02c1391e31891a49c870fdc2924e418a5e38fe35085e29c7b0c241dc4e3b821e02fa71cc05d095a0fb42114e3786761ebc1a54e35901621c2719c33b07424da41df45ad8b1e15dc2d64375873e0dd2718c4150a6938b638685ba9c570cec1d083589c4f214c41f864c9c4b14442984e23883617a2710c7bf23b2460270fc5cf007138762c785729c37025404c8de11c33141c70bc81b1c2b20242934e138d561b0a708c309076d383e42f86c29c0b38141a64e0982b614ca703c5cf0b9a00e26f2c5831bc9381634286c29c07152429283f7097a138c2d84e01871e1bda6f0c5791bc137fe51083c09bf7084410180f88393052c0e44df7a61a1dc26fac6e90cfe1b0a6f9c9090d7d37be19e83769bdb08e41514deb92121b0a6f2c0950126071a6f1c81b10c21b0a6f0c5070ae9377e18483812671376603587eb25ae494496f800f04cd375e04d94449bab007c12e4dd380ba02f26e8ce6b289e0fb425e4d7f823235fa6e7d2fd0fc937362148dcb908202026e3cdc71dd60bf477a475d83e204643ae487980d221e48d981709b93010c0818289089e02026e3c2f105de3c226e1d03d1fb606fc7c14dc180a202f26dfc131090536f60f98131036536ee32e84ba9b73044c6dbc05722f905ae0f2835302d51e7e156879e85b3045c16c92ca9b6b07b41e682229b67046c19942d9a46a0b641ea4daf83da05d26d6c09705ea49ca14cc3530532496c13241b7836e43526d5c303078e366a6d3cda707ab0f741ea86f69b4f07648b88335066e03dc05c84fe9b4b14442974d8783aa361a259c2d90965368e1818117079a0cba6d0c1f90771367e11493af24ae09926cdc11b066936662638f949b2f03841d84d938b6a088a1e8c3d10ded364603f8d8fa6f202aa0c5c129031605720fdc1fb02e936360fc8303078e0ec26c3c18704350a9603882a49b0b12240554d83860645ca6c0c2f725bd35fe2da82209afb0c0c0fe87849ae707f46b947b98a221ee26bdc3e3084d1d160fc80710e8935e62c286e89aef137c69a4d75802e109a6b9c3112339175e2eb86a69ae30cf41b84d6f892e02aa6b6c34b0f4e1f3c1df4d6ba62a35a68d8871a8daf042c36b46f98fb21be439693930102001c2134d6784ce1e2c9c9842a9acb1f649fc4d35862219ea697c523029d33c68e6825c98b706541b04c53a62e0202622c7210f49310e02a9286896712cc05f42e183be048c98a42dd85c21bd416e4c3786da0ef41d84c2d821e12c405f4c23a56a4c5260fc3c906c11e7e175822b0f3e0a5a1f8c6e90fae0f021f7c3f107de1a9a60ac1e30fb1300e365836297570c441dc4b8fa5424c525b5c1111667064c0299286960f21c441785aa95cf1fec4384ae18f0e46c40b846d78a021b5c27e459580b207542ca4adda5aa10a2568c12302e118e604986388e0701ac925450f8db21c0a286c50d0a1d2b2e04c94028e3f01b438f4ac9812e4dd243fc105281d167e269859e90f70be49e7487989964b2243bc6d925f121d6049937a90e71b648a1486d8c3a46da435c6e12395218e08b918490b7024ca04485985e64bca42bc6df2691214636c91fe909f017c8c6408180ce020203ec06700f9020e033808280ff019c03f408580ce0212327c6db0c9d193636d864c8c931b6c32446478db6191a2b9c6dd0ae515be36e856e834f02540d3426580d60992056c093015902be04980ae852f025c14b41a9812a06a20d6c095035910ae036842a885301b421440a9812602a223ac09908e9109e0368426885f01b4217442d80da10b2135c06b04d5099e035826684d301ac134417180d205c20b7c06902dd05ae034816a88e7026423940ab812602aa14dc09705351bfe36c86fe86e31b7c1b845758dba15d22b8c6dd0ae1213636e914486ef1b7c1bb43758dbe0dd21b9c6df06e51c0636c87008e0f1b6438347058db21c1206ac07101a9121e0c78486908b218c42b483790c620da3dac8630f6920c643988588ee721cc3b9471790b61c5a408c85b10211df642d877c8ea3216c3a847d990d64f12388c86b0e211f5e3ec87d68f871f643e147af8fb21eba3bcc7d90ef11d9e3ec8766905f20c4417481f9062207a405c83110151fee41887fa8eef20c43bb483f90a2211241cc85110711fe642887f88e4321fc390483d90fe20fa41ac87f10691f2e3e5884e90531f2c41e48278f9620a240ac7cb1029200e3e588028fc31f2c3f045c9904e1722425c827109920ee413883a904b212c41248139096204a38ac86d0e291f7643687dc8ef721b43bd46e990f61ba2438c8790dd1216643886e890a721dc374483390ea1ba2348c8590d211c8642986908b9320cc2e440198e42006238ec71d00311c6e38d80188e2f1c5c00c47158e2a0062388c71100312b160359240940f04240289286933b01bc9a0499583de4ca24c6c6b90da125d604f91d4925b)) (q (ReplayFast.packedGroup 6 0x60649a818106ba03a407383bb01d200bc94c80eb0142027c48a89a3036e0e9c85789910cf2190c86c48eb8b96185a474c83323b20d2a472c62d0bc5235e35a85bf229d234e15b8f708d231a4440585249177217c3d391808303060445d88f0919f0d34466c7af10d21b0a45dc3d7117522fe32d86f691770e4c456c09b013e196c171488d8676050c1a6471d86760d320c0c1811269159e1d3887283030d740c08895003a0f5c1e491910ace1c7414989908e3b03a40179299013e02747fb902d206240cc75d83531119159e2b3871d04320d9a446c27d11991c761e983db07920f5c074802f25321c7445d888d115922ee36f88cd120e243c2c18251115f46ac9ab48ad85560074017825d0136027c45786f70cb222ec0538f691e920d4c7b9488d85262232455c85f0f4e4d5a38ec2ab003a00bc12e80e92532026c04f88ad1156094438e88af06de3d94157906091770944469489581d2039c05083bb010d223644688be8acf082c1b341818e1606041ca83c90426225405083950792021c10983d70e16026c04e86f703b6194409e85670cb6239447488eb0dbe46042bb91aa8acf194419d801d005e0aac12e834d0f5e25b436e85670dd122e62368646915f415c7fd83532091159e050809f0aee24bc46b82510e3a25ec2b3829320b5227e2a5889b8a0e149a44ac8f7120e0cf444a834d0f5e1b7c05080870dee2414328891e912b026c04e813d03b506061af8181005a0074448c15d1c4906061af8891030223dc480833d069a1eb43bb88ad0b0e07140d18904912322440a1814b11352246448814711710606074802f25320d7444a88af06860d343d6876506be2244016801d02ba0374943809f013a0f240c088bb127d2256016835f003a0574074802f25320374943835d113e2254467833b069a1eb43b283d70792060445d8fa304fa3e9a45dc95702fa0d4c7e2418183023a841a98e9a913f00b41af801d02ba0d74074802f25320d7c44f80dd003a4a1c1ae80e901ce027c04e83bb117624fe49f8faa917702744ab8353129222ea4abcea102fa3f7a4a4c1a31f5d24fe7d2836f1f41227e1a1809d113e0d340d187a51f423ebc986835306e524f62c08832923f15dc374491b8a4e23ce1a688c98f5e203238ec09b013e02747a89027055e40a22cbc01d005e09721aec0e901ce23cc1ae859712360eec01680e702ea063c36888c90e761c7248dc59706ba23cc49a802d01ce05d407483b1031e246a301c6030d4d246e48d88c9013a25cc0d190389237039c06e898d0e1208822cbc9350b2e0d7449a891f0e16246a48fc0e7005a05d447c835d1335246e48d83a7134923e61af898c8b2f165c48f839f11f122ee4bc83a7120922d617180e901ba0cd2446c1a312d11c7604d809d1ef917262e4871c86bb039c479893501d21cec1ae88bb111a0eec073802d120a38940ba8967013622d410c8957117b3f7c0df8f84916b0274820821912ad223649a890502d2251c49f435d81ce00b439d8e2511e624d4074809d117a0ec41ae88ad11f2068c48f839f0e8240e21aec02d01ce05d40bb896506ba165e1ce91d686bb05a445a81a30afa1abc1a180a10136024404f809d1b860dcc7d990331eae1efc3e080450f6a207c4a3835d127a22348cf82f30a0e153475e8571129203f403f84cb0b2e4a6a45ac6af06861b7c45c88b50a0e15e41ce83590f661ef442a8831226618f445f49658d5e0d0c0b48965116a0e7490b4965805a1d048ce48bd81ce00b40ba8219117925668ef8882917b00b439d8e2511e624d40b4809b013a1d0445e8959238e465a4acc02d02d238943a088bd12b21abc1a181a302d247fc01687411c4a0e9c8ce854912c922f645688bd117215247d8839b13253ec63578343242d256604e88bd12b2068c0a58fb0a42f0d6436192158e5221a28ffc37323be1efa487c655121d475e1d38948a3ab140425c51cb867a47a28e4c58f0ae1259e1d38978928b00f403f937910b523ce49a802d01ce05d40b4894511e5255e4ab854912cd25161058944a38f24042a48906928b24544a389449327027c04e903b21620dbc86b49478d5e0d0c1ce91f891e700b40738175031e24d407491c70de60e5c1ca83b1013e263448d894711e60e7485782931325471e04d809d0e76076a8dcc8451105385670a8832a36f38d4292519d813602748cb46d18d721c2c3684f7da0723df40df8fd0a32f3f5c81d81bf1f01463e1809184a31b017405f42bd8f4e20c415e8350a3131b6432a86612435091612282470d4d461e04b82eb26c9461611b826e9c7738ec1cb80bca2ff045c1eb832ea2fb13341f385f9085d45de2fc842ca2d7026426587d8a2cf0a2484a516585f207a496f516182fa05ba8a6c1f5070206ca8a2c6b10e01450e08b914183de03e289ec3d70661435608b903d83e203e2199c2ff0665404e11c82a098870444621487d90fa21727edc0710a853e6648491389f2b3cfc0be8f269f2305e40bf900e8033062400c4f838e121ae41b086d09e1304640858f3c9b97372c2164d999b323e642668f909deb15ac2394d9989823662744c05f02c53a1e0ef8123034d3a1628391549d074de40544e81905e21c26c2c0fd007a35fc2da84fb037a361273ec1050982399a697c04d1a5d39ee082845300fd39e62268e778a46156a3a7c44d0a46) (q (ReplayFast.packedGroup 6 0x235425890708cfb076437b45958a36053a1e8c02705da0be417990c3229a42aa1bdcf1923fe09e4831422580de0d5477d8f1500de01c475a843102f649f428d85231e160f447fa806f0f2e0dec37b83db044a0df62db8fda86f701bc0388eb5023e01cc76d80f101de03b401383d30b2a4c543ac875f25e208cc92889911d7e06cc1bd836d06fa3c0c77282f906a60ebc117829b04d619842f6867d1e35264603780711d6a047c98a875925fa00ac00d8423091201cc76d80df012a26447498e39096202ec7888f13059a0b5c2608eed24da041c9334991808a39940df80af06da0aac1cc43d1886249f428d802b003601bc2918f0b084612247fa80711d6a05ec08f813d01de06f41e88e93008a264475f81db03be0e5c98a875925fa02ac07f917e932301bc3cb81d10dee442c0378f170b6e43621e8c4310056006c2118ff500e601bc76d80711d6a1e5c71c84b101723c44789809909820f4477682ed020e399c0ef89911d7d49f609e8e2512b545fe8bf8eeca4eb01140df814e86f703b4013837a8b2b01bc0388eb501da009c0f281df1e063afc1bdc1d106f606ca16cc6a10a650b3e16c9235059e1652939c07324df1aec30b526d85da0bcc771512b8d761512890c2b7015944762e585e2904f16641ecc8270ec10f4645b83d907a11c8e39184eaa2370a4c899511380e2466a886c7af06a10d561aa910b8b163f6a874c6c1240a0d32790c10304fa0bb43ec8e670e5a000c03e486da4da16e62dc8441087a43ba2dcd0e708a643922d9c06f0b6621b42dc84391e4141c6838910908ae4432838c44d089e44822d9c4410b6516e6037886d1e4916ce21e844322590ed6013801b072e05721aac3b50b72110421e835521b216cc935926f21dd224e11787028b6716cc4498441086e01e421886f7095e16d488948938882110c21b843d00f244b493991108b730d5486c83b50b6601c42dc88d51d5643a42268453220e439480d85df02fa41c40ca8892a1d3235403c90e72232112493a91088b730d5486c83b50b6a16e2839c2f325dd413e07880df09f912be07880df095d3db678c810300e6413c7b68041056e216c9bc807c9e330c5413e91fe8b7316cc03c843101e2037c88f90e9089a114c885911b24de41ca2d9c5b3087a11042db85b9225516ce78c90e721d2114c2d990e49e331c2438683629d9b0794a1843b5a1b20d5403783b524d621b4936927d1e2a3aac7898f19088a3c2c2ef8ecd24ea1c3445b911d1dd949f6936806f10da3f6c1da927f1e3e3c94219927d1e1d49fe936806f10da3f6c1da8439086a3c84786927d8b6e49d293bc87d26dd49d693792738bb61bda937c195004e006c0eb815ca4db01bc77d8eff08723bf2935d0d924cb16d47ed51f9856e48ea88ec27711bd0ed603883b4a0e71bdc257c4af09f906ee0dd879a913715e444d48cd919a46027fac02b003619642114feb8d0a0d327e1c85f1f7b1e9c38e4eab80e642748fc909a9d4b41cc229907091ab235422984552241235688c845722390d561aa806f1d4a23547f384531fd123561aa8feb0b6a495a1aaceab088611047fa8eab06aa10c49328fa5086e10f47f188d50bbe3ef246ac0731f8609e446a52659d56110421e8ff30b6a3fc2755c06f1d5649ac2188fa524c949ae03785b524cb3aa421c8ea686ab169c86c428d8f560d5414652638b961792779c6a10d2a1502770cef31dc1498631985cb0bd1497617c9430a3af475c13346198f4e0d4230ac6190d2a185292cc43721b9495e2188fa4a4971aac37f489384f2224a922c1951c49490632e80b9097948e61cf9206a46f0f9c239523383be499a918c85f0f4e0d2a45dc8bb0d8948be90d8efa800b005c0028dcca45b010c03f922388021f743974fe1887a11247f04ea39d4a10cc751521b887a112486d52178e5a49ec2134dcf9b9e02aa6b6c33b1ad947fe039806f1db6413c1419080a3f301cc037843908a63b6a8efc27704f23bc28ebc0ed00e2408c88c83530bf2440c5d5912e9d5f3abc0bd8e9ca33b03c406f919ca38f14442a048d98bf209dc46c519d8c62140286ccfdb20c303c407685a495c32b84135505b804e006c0b1505784460e5410e504987422144819c3bf20631f5c4434ef384ee3bca816c7a7069922de07780df0669223e45b888e9f9f3f3c74e82811f7d40a64649180a04f09f413c905e9fef09f44494fb1808610dc43a4faf80e623aa7d2c0f101be14027d1c7330fd210f4213800700fd1c7e38f82669f43077c0f091f884931a8435282489efb0e3c1c24f7387c610d42134f7184523da617d82669ecb14bc0b14c5389ce314c4004f518fbe1fc275dc4ad1b870fb42404ad184864a624d2c3910ded268e2b581ac9327077c56849918216073c05d497b85e609aa4bcc1e502e125ce084808a92d30a5c3cc87cb0cd9259e210805f0bd1207641f881c911f223c0a58898916f050c0a388b692cb01cc137802f01f1205e40b81c692af1b841c686f69293195c24e493f80a6023248dc6830d0a246a49ad247062219d2497c6ab0d7d23962e588e4923f195c05384a390a61fe4251491580721454298815502a6086a487c5770b1e15ba483c3970cba02e41714407880e106401c490587420f02060c05d0181240676b9089086e422a47bd07b211a190c84b48f184c242520dbc70b2349) (ReplayFast.packedGroup 6 0x17a27d1c86126dd3e4655e814b1a413e3e8ec834c9f1b07ac07c4f8b84960d427c4c83110be4dba713c6db1c4d24be36c883110be24ba7c3c5470a92331a7bcc2ff06693db635d86329ed308fc18382a89e9b04ac0b24f2383d6088278dc5271e331a3c1a64f178db21aac6f5490992121b12629c10518a5247e2c4891e9c9f1acc7274f11820a3e8a167c6ed059d23c631088f09e07041c1934eef80d6459243cc1e710f136d608b8db49ddb048493a4ee7808e448244fc579113d268e0f189a29dcb13448bb4d6f820235ba767c3032285308e0918c229c3b15dc70e4ac985ea2b22760c16923f9167e0f4859e90eb00f443a4ebf8aee465270dc24104e111ce26084728efb07dc3be4df183ee06d26f4c30522f5379e1d088509bbb07f45d54ddb8af2386a6bfc1f11afd12ce08784b290b703f442d407980f246a2470c095013237a46f380971bba4e046ed93ed1be21a6c34988e083731b840dc803524d203d4a2781f5010d3ade384898c92e701444b94eb586be1b4246dc30711b5225637088949d570fb42994ea58bf20012749c6a5237d3a0e04a80971bdd0b0e161898e9d03137c18580f891c317e430d89888587196c36d865111de214c04980970e260b0c12888e09ccb18ac3664e3b846e4a626e0c30104e536b611b82709b3f0d2c34785249b0f040c0024d8580aa4cc2601c3e308551c7e26e830b0ced0016002871e935707f42d2497b845e25ea4c8c05f02c922f645e904092eb26b44d5854d136d25868df82c510d5222e01e888a92bf496c0b7493b84520be4132410982123702496c101098e18e246cc57d2411235635383ef0ba7174c01c48c78d56488437f447387ca122c23948a7822a117c044488f847e25d2445c0fd1d0601f2436c1ed0216361a3bec4db0b4919d635d86108ce719cc07b86748ef70bbc08393848daf111424b80490202130c1f18f730fca4b5c3ee880107fe152c27345b9812a048c0ef92708b67015c22e808889f70874331821a895f0cec8a7416b8bf23da2014c071086205ac01484af088210f48118fa500e200a40b584af088210f4811910b0b6a4092257c07100de3ae421c926b1d6d0e8e39e877d04ad0df60e780bc86f715e4283852486ab04f471242999d0216c20ecc25d0bd101969b99397230d00a61aa816b00e600a42208437087a05e486c926b0b6642848888065043222dc86881030df609f4176872d2512177c83b8d9f0452475a032c16b005210f4220926b06aa12bc0328e6521a1019603990a102f23fda014d0d902d600a421a843900de49ac78685b306aa05ec257806503b201cc0378edd01e203bc2ef8ecf0c5645ec33d8eef11b23c8a0ecc13d114e083471288c70296257a032c16b005210d421c806f24d63c340398edd0b660d540bd843f027a03b403880270a9a150c712858b1132177c4b08219041a3b3c93b936f127606d411483a310d23b0414c87d704ee0f0a014c0ed00de0d54257811f005205ac75f8f1f098607647828065054303bc1dc41d980de01cc0ec8ede80cb01cc0378edf00ca0f5c1e48ef11e0a0bb4083835303ca222c958402980de05ac1aa843101da037c0bb80291e1e10cc78f82a124ca088a150c13d1f4a14d4447402980de05dc0398edf095e03b406f802904460f2478281d986a62442014c43106aa04f4257806f0f9200a41ed83d305421bda014c43102d601bc1aa813d02ee0dec78f80ed01be086c01481d9054338947fa41d980de1f241be86f6805306f4261806f023e03bc0768065005207640e8839707223a5476182a10202077c7738dad07623c12257cebf10d90f4608f9314844b079c98a416b844a05ac21885b906f749947d2416b844a0d5409e843100e200ac00d8e651d2605ac7c890cb08a6115c86490cd1d9a01bc3cb86d71ef203f4039908109120dec39793af0bbe418a1bdc0fd00e240340399081007e009c97e80ab015a177c0de81bf06f6418c81a82b307a242ac6cf914d06a6430a0b5c4311d260d54112803f00de1e5c06f801b1dca05e408f816b095e1b5c755827d0df61cbc92a877b0bbe3a9411484fb096a095c15580bb03b21bdc2cac3db180513ee06f802b003602f421181bd0b2912be0378797086203c406f801b1322235425784fb1c7645c20b5cee5023e05e4081843101e203b406f807300ca24b446a8f0308fe3ad422b909f222e0bb437d872d0e5e4a8497e816b21fe0f246c28eed22453ad60bc810301e203b406f807300ca427475a911505da1bec1e4872d0e5e4bf46c28eed223d3c0e7c784571f1524b677281791cca00fc218892d1d5609f437d872f0ef6177c7528f031f12114c7c54f0384520adc12b492d827a00ac00d892d1d9b3894211492d925a177c1bd492d894a12240bc8103007e01f4396872f25424bf42ef8f6d05da24b44868f02925b00a405580ad037e448415582af1d9a40ac49690589e0701947c68f871ddb079c8b54ee5820600fc0378797086201cc0389005203a09f4229817f08ae406c03e901f0e5e4bf436b8f4d209e122405682b70bbe3ffa36bc0f101be006c36b84b11c753b360388fff20de047c0b54e93844a3a4c75fd26524ad223e10c8213111d3ad6081807300e2407484e90fd04fa0bb476644af8862235425790709d273a4c229844d220d3a4e8848449223139961eb88b69323)))) (q (q (ReplayFast.packedGroup 6 0x194c5ab490fa6da243a326c5770c99243e5528e090caa0e4436d890f1d5620cc4308c071ac645748f88a249d5715dc99f8d4126b22faa487c65507221b6c2348eab10a61ba4419883f0f5e2184974864d17ce34f4698833b26324dbc2e5834b090a187412583ed0bcd193636d886f23c6214c41f858f1c3a243c0cd868b0d061934287828f26713aae1c885810aee2f9c69e931919bd38265bb8aa50caa3ffc36d86e90f5e0e445f8833b1d560cec32c841b1c124b142f4536997c215ec5e353598d5e196420d8e090676178c2f4861d04964c1a7ffcfff07221b846948d510af633a432c81671a9e2fc498ccdfd1c131a847044fff87224db47ff4eab869a121409e83f31d553ffe370870f0dee19649b44e198db6195437487d71aa2322c4828bf098031b6436e8d3a954b4dac55283f72702352470c937d1802346a70cc3f70822346c2bf9071198a151c295880d1ffe2ffa600c57f20e24b0c70c4b1b98022c6c865c25125dd42ae36e9318a1031f3c1e14e3fa6b2072a70cc71d17fd2a969c0936b08d22a949be90ab1a912a9623486591a92346c6af90cb154a41c46ae8d371c3233143188e3f2101432e68d8aa520e2432c69b4bf78d5a1abc5fb53858496172c9c1c61d0bcd4e069b58d4927024e149be9382a70b35241c886e10cb21bdc68d93850e1635729c2cd5f08d234dc649858f209e207c4428de717fd4e0e23490ab9a06346c69b90ab1abd4e069b593811a91340e2bf85771a054e062348d1b1a6e378c6af48d58dc200e41a288d4a6ff0adc1a8537d99e6195c5bf537b8b0616045475377883614ba9bac3ed09094db62889080a6d74d8c9b4c48507e60fb42974e09883614cc32c802b0d46173c1fa9343289e04ac07a84d51c1206d299bd3370cfe1a244675363883636929b0c059017537f619d841b0cb2388c2f1824b0c3a37f230cc6190d8933762c0857719b92a962c1857715494d6e0ab8534a6b31dd43bc91d90dd21a241a653558b0237aa9a8c58303894d360a192c8a6974d2c2bd857719d54d2e695858119c14d262c7931c95634d24695857d15614d262bb8583155138260508e0900720fb425e81d30a654d0e8df838506120a8a99fd33f0aee160467153418676233a99fcced0af634b299dca730aee29d299cc39b070d2dee09e871c962b2dec1288b14a66f37ac7c7c8330d0a3e3a999c3c120622142537ca6f18d2162453a4a6f8b02160c5374a338b1228ca927c66125d2493c8a253319a1215ec66c532d96ba15dc5af4a97a65a15dc2be8a96a65b33fc2c18a948e4b1c94360532b874235b2994d2e9249e4c72551c58715454c9e0a38526a64b1ebc89a4aa38af215fc55153218af21614671531f910a4c7633086b10dfd4c6628391b69c1f0cec42a8e0e99b715e42c2857f19b54c4e0a3911ea62306fc250530f867246fa984c8f30a554c0e347834ea603094457f4c458d6a311297fc33b0d6a1c8270fc5eb0bca107c70f52fb8d4621aa97cc7d726bd48c6079821a934b48c489c47678dc226920c1c80d0ece060a97bc6bb0a754bce36d8b5116c2194c97552ef86760d2a886d10d0dd14bae429883f25d316fc33086469c6f38dc37452e789ba03e2971c0a710e21fec2504a8d8a92052c88f4a8b951a4b8c5458581152d4b8e2c1858919a12a362c2857f0b0e2a32970c05b01794b7619d92c4a59f0e841f852cd862a0b7a965c549223f246c88f52c987424452963c68f0a51481690286bea58b092c1a552c38f5a1ebc40586e90d0e14a295ecf190a51389e3298e26a57719848a252b788c2015c23352b397a60e8468452af8a0e43fa918c33b24614aae2e592a98d761a9a953c4a509aa14bc289944e9c031b84700529f8e76150a94dc6190d854a46a2784d509794a3e34191eea51b00d4a274e09883a3822945c39302cd49fe1ce8ff6929b00a44a6527d87423fda93ad2610bd549c617f82a8a4db00cc01a82a901ee513a8bbc0f301ea45da935c1f5076d499e01a802302c5380e2a48e030d8949961cd8356a4af0cec1a75221a2722ffa8cac147069900ae0159194a4131c2437b51ff862a0f0a8fed37f0d851c9e0a38726a3af1acc1d08700a35307fc07c519581e2513a701c85f10ce201c4178e02a30f1aec30d50ff8db616fc356885521fd45fe36f91ca986730cc8c04247848e08e42f25177855200dca274de38d5615246f1904e9f473e8c441516b8a92153465b51658a9245462a68cb8988b0cec622871ca2871a8434a853aa2471044472512187ee178a88fc6c31e37217c3d388071e35447612583f70bd1445e08c8500a22b1ea438e510b8db23e2287fc85f0d8143366b08d3921571b6485550cba09e141c2a48e169fd720c4419885f23b23fac36050778c56172c83b4e198a8e386482750c98c564472861ce350a5142ae8a8904ea13f066c1cd884506723df2840c6b90a7541de35b8610a0e32adc0a58d1aa0df198465f50638cc2351282cc6611a2d26e60a581471371389e2df8e268c33186442f504f8a0e243a81ac039068e40ae28c86a69acb1c7472883c29a87041c6b24a21878628843604b0f9a862fbc6a588f1161d40962a4852aa03f0cb4173501d8676235a80dcdef23d64d5a43ec87d0d8540362df86610c9d401620885e89f873f0c89c4fff8f5e1c727fbcdff22713fd620f8fa584b6) (q (ReplayFast.packedGroup 6 0x243a8e6c46d209d47269a191138042378a87dc3fb21552136283884c9f0f33ac9be8d2b228e352a6f1c1db021602fa6a3cb131bc233f42368d609a67141c8a34d2d804200dc2114d278dba1b6c6934ccf9a5a16042bb8cce9a5b33442bd8cfe90d74e8443585e499833c5c2a98c9d194e33746554c01993a16046544b7988da378a5a7c6db180127e650a87af13f20d2a589c50723912c3e58786530caa2d4a587cce70cae2dd2478ccd10ca6343246ac5cf0b9a37d2439c391274219642f185e5081647346fa46879a3619545b245258d5e1ab45eb43cb8cb24e941e583912742382405a8cf10bd2102c1e791dc8797196405a911311aa178c2f283912772489c937839b08220fdc0fe83cb2672287c690939d11d234cc283932d0a8e3e1c6608b4f231233321e5c659274a02d488988d50bc617941c893b9244e49bc70483cb073610441fb8873244223c42a4857f0d86217c403837b0a4a4d643438dea91e32c3c4788aef9622189465c48f18ce643ec9d890630a0e34b2439c5e5049607f4937922110e623c4577888111061e9c430834b0d860cec9b448f197be2c0c4788d1895df346c82c8700816b196401180b5083e27ca474ca1f17e6351c9be901d1a9523569d39113277a104430e86332226027420586bb03622354282841107ee07f45779339143e34849ce932d276a23a42a38cc891d30cec5898b7904a223a2996d39d236d2bbe889809d08161aec0d888d5082207f4996916515de4e3e6898553195d2bbe577936f10be1e9c687855325de2ed2996c50507ee4ebc362885f0f4e348c5ed833b06964cb478b939516c92bbe9c7855315dd4ef632c83910bd24ee69c4825d068a0e0a9dacbf30a8e2efa699cd411a722dc48c48d32a76345949d7c6c510be201c292857f275315e46944aef95de09445a251ad86761abc1ab5113836206bc04e85cf0b9a46b48898df4a74f38241e793a58e1e38229d1c73b0a794e8635185cf268521ce4398d131a161984686539d8afe15e469553958caa4c029c7cafd04a22d7a996d32d04a22bec2bb8afca0c31b8435390611a7547761c88385070e00941a291dca71b196437086a719ee0d1c8d6944f0972026c69d80ed05414e2e18d83be90e7344c6858ca90c3e21ca9becd2b0a0e34429b5cd2b1a2215e429453698aa62ed299fcbd50a9a2ee28eac09b0142037407591d4912f00a444b4025813a00948b650258afe4092948c24723b9235667b88d5235a01cc07786790c3547768ee8df48057037c01552218d5603c635786ad17f900ae078802b0a0212da0ecc037004617340ec4f6d9eda1a9a889c5a52225477607782a2a2db0e141c3809f1a7539f606e80e7044537d61c88d3b007206c49a14d3b868a0d1c01c4b07813a026c0ed4ae7813239f250fc6dd0db634e250ac8691be927e634486851bd527ce94884ba92930bfc15147f98db62f849b48bc70ac721bc8f1914685331aac46741fd83fa0a643fc856316b64cfc4f991dd13f236946a08d6107ee105436e8ae7129127ce69d8da48ac71b640fe82990ff247c42c583911b4a105469d8563143e27dc4f9934b19f233749cd8cb5160e285266ec46d0c9927ce20a89f2943f1b6466e89f726d633d450f8cc7271a2c1e2aa8b069a77108420685110d724364298815519ee00e48d680e70b4933de37083450b9e1a9a3fcd1d30f7245b214cc29917121fe25adccf70ca619545ad4cf79706195c67b4b899abe19545c347f9853247744fc8da508364cfc3fc936d1a811fe636e841508360fdc42987f91a764db44a4ccfd1712333423684e5129134ee9b68d6093f327e46d2841b267e34fc36d88530ff2105420d83f719f611b424e84e5199527f68f889fc93f3300469d8577106621846d2841513f2488214ccda508360a644fbd37d0ca619545ab42999b4a47744fb938b271e0a6420a939526da32d29cac55526da285214cd395082a0a649cdc4e519650a6636c93950b020a629cac41b26da33829c7c3910c9a11b420d936d19f128568f88a14a71727dc6d2841b23ba33749c5936d1a714e2e20a86d90b1e4e2c9c691f29e333c642b8538d89ca33129c5c41b26da33d24fbcda5082a106c8ee936b13e727cc66f89f70b023c5a4fbc5570aa647c44fb53818b7e198472a914493e715dc1c8864d08da3c5c2ab855323e227ca9b5c6ab0db2337441988610d8627e62ab855323e227e29accd370caa2dba99ccd5d0caa2e1298cd3190ca619545ac53199702195c67a52fba6fa194c66f52e98caa2cb28eec5631aa1448e19c834aa067066c1c245638ac634a270cd0330e012c161a582511609158e6d28d490ac60e4470c4fff84a20d2a70cc41b1bfa1b643708ce91c32353c236857b02ce1c2c42985db107e4ba46a286b70d993e2e2f192fb0bd5158e6fe856307ee106c20a8dfd0db233a465c846d1ffd38665bb8ce90af638626fec65516ed158e7c586ab0cb2448c36c885f10ba4934418913f0ac6172c6fe8bf08ac7418c6a2924b0ac64ba27c5c6d91f1615ec6744f8b8dd2442c29787af0c3a1a8429a85e7027a3e2a891c6c10c3a39027ffc57b10a63c5c88587f9121f114424e41fd8722028448784db0efa169407981fd23b93aae32c91229c1319643b34aa5a3ae0e84819490fa6da243c5c3890f1c122a945b78391170a2cb4234864d2632) (ReplayFast.packedGroup 6 0x4bcc5a8846d16b912368df8e3d07090d160528e090d961b1c318865923aa12bc31581a703fa0e4405a89710336123435286a3068a09742f4840b1a7641847ed4971816a029470486c70c6219648ea8391274233c42f4840b23ba25c43528d3b233a4e324b8c39112df46fc1848e72891b123447cc6e70d0e2e249ac86551626163c5be881f263d123636d88f90afe21c440f848d170e24662bf8b1316dd1236198891719322c7c2468cca922f1b6c2bf886f107a21c440f88f1162634c247cc87316ca23a669186db10de20f44788d1690e715dc68244af895e27dc0d381fd169e128c2e2c8311abe22042e286ff97fe379c64944af834e07f40528e090d96346c31884ae8b8b163c69b44af86622dfc6498b19198a123618d85472179069e05281fd091a1c2c7048b0f034e344c6768d4d17ea161436d86e90f5e0cec58a834a834f1b64052848d0e16382458785c50dd21ebc5bb8bf10676069a246cd51095e2c3c36c848d10621f3c6458b7726be2c42246c1fd091a343a257cd510722196425780b50dfe1fe67c5841f081603b407783b923b91bfe05a80a5095e17146a486db072219646fe883111024e843158cf120c617a420591dd073645146a2441f8cb20e447c58411083e475443944af814a07f469384af0e16382458784a30dfe343c0cd8d2910e2207c3858507228e1fe419d88d719ca1c4635c8e648dff1c2c6938d0d17de0cec47c8a19028e47a22e3c6f12349142e37886cc895f17142858d491a4e37f4438881f106222040cd8d291aa2322c2838de117e21acc8eb8641095d17169d4850a8b2320c444086fe891b1614674444789b612021e5c5cb0ce909560a3889e834f0d2c1288b10814b0f2c0528255034e34f21fcc48d0ce9069e50f931903fa128c1c888710ff6207c22385070b8a0fe42c885c7228e11b48aa819b0b1616a424e849f0a4625bc1fe81a7165d0ff619d91e8834f0ff42369319143e20cc8ec81a717f60d0471382b3069d171e98c883323b22d645e7833b1ffe2be22c8c1fd0946287c22383f90a0e4c64438881f072233ac7c391550336162c4b788e887f34c642e341a78a0e287c98c8871103e0e440de836d179e245c48c914707f211b48aa819b0b1616444b781a717f61dac71382910e2d171e41991d916362e022e2c44703fa128c50f931910e2202c2838527027a21bc89f881f0722171c6a78d470336171419c898308da4554827858b1812235c4b78d5a8b8f42ac50f8871105e352c6b08cf5219a163c725444783fa348212ac3cb014a09540fe84a325f6111c2e385490e221b6c3248f99236e0fdc6f586a90d5a2f8c2e5862d0bce185c6c284648e234bec5f28b6d067628543d7834b04a22c22324c6831bd5171e0fe8d048943154498944479a4e2da441991d917c20cec58242558796029432482550a92141c36e81fd094610c41c8844710e220cc7cc90ab1016207c8ec886107ee149c09e8141029a171c388819b2742171419c86c509420d2a388c5490a0e451c36186c5226e4e145fb46818b96179a2e3c3f70a920e4459285c703364e8489b84a10d89171e47e88ff0a9237841f284010fb61c441279136888f1b7422345c58722472212acd49161e141c36e81fd09460e44438886f103e20f4674846d22aa451c2c5819b274217144b8825512de2dca2e2c6810d5e1ab43238bed0cbe18b433a42558dba21c440f8507228e02540cd91550b1611b441991d910de1ec41c881bd06da1c9c611897113020cec8a7834b23d20d6c2e3825500d617124c0c96f17d925c62df8e270e420a3c987496fa74218b435d86170a76223c74948f1a31219842df8e548cd31b7441991d925de012c19d8871103e12bc2e385c48c93192428581fd121e1b7425188f108da19a45b38bdf067620cc8ec834b04a22c0a478c6dd16c62f6419d883323b24c041a5466987221932324c1fd19a9171636e9155108a451c0f185c5024232a2285c1fd1a1d128e66d8cce814b0f2c05244a184964e0a223c651125e1abc4c040a583fa0e444788cdb09422d3c1c88447263221c4374886f0ff6202c41787af107a2cac65a8be91a7225bc4b88b7119c235042a383fb09ca0cec8db852b094616ac24e868b0a12142c0a680a50996164c1a5824f05661c5c324866925bd2cae437913f10e2207c6a3898316562d6e2a390fa965733348e68cc6930733d467e8bcf0c9a1acc2c7833b064a190437f4447969e1524223865116b64bec3558981125f24bc32b865316552606283833b0d86217c3d3880710aa0d2c1bd85bd223924be5e586551649111e2a48b4f1f32111c78b8bea888f21c441785491f3242ac22383fb17822de45dd444797a22ecc497858f088e16aa250c39103fa23c40de8b0f19b62d3c1b688710ff6202c40f8ca717e633ac65d8d53130626049be8d2b1a963e1c19d83fb0d6645548a7846d09424dac0f185c70b8a01140a08ca9834e4a5c38d4ca7969e454466d887110163e645e38bb917c20fec1bd48f1969e333c478890f195234246538d070d56154c6f54ca9921e32a2416c82d0d8532a666b8ca90aa633046574cd79a3a335c66e8d2499532d3c6548f9917b233745ef4ca999823362487c90f0cae194c5b1490f99a619545a848f1999e2d3c6688d1117aa344c6548cff1a1a23c423686af1bd621c488587fb0896))) (q (ReplayFast.packedGroup 6 0x39c07483b9004930062e6840d0bc5183e30786a6939b0e7c4e64bdd980215fc2c28ca0976b2ed45ee4d97890a021a6c2c5cf04b21792123c2470551326e0f5920e977f2efc64d4d6f807206c48b64c6b9dfe41ac6358279212133d63c88cf50ead358619e8d029ab7094c9ab4d4b855a0efa6a3c6dd0dbe312a69cc40d0a2614ca699c6570caa31b2693c6bb205532a60f78ca90445347e04e809f237d234e85488d320a9347685890bd055e3e02676c0a119d9344e68990ad1ef60acc8324d139a260ab415b8f749a273d9c157905c9a070e7c1b94d0185260dc267ec0630bc533d692492c1055e1e22285c0491add08ee351823b0a1507ce0f9813102e933c60198dd499db0fb401c4c1d983a30842a68c3a983b152460e4ceb890a17341f685e899c30c241544cdd8c860a5a66dc0370066483c92f80f519b3513c0434cd787e612025dad33f0aa62ed2667c7a9069515a63de88550ad20dca60cc6b31c552efe630839d18112ee61cf83c0976b2ed45dc8549177d2fbe5f78fde97972f2c60c4ccd873e2e32663c03f00fd2f965f28ecb204e4132145c251051530762a98c1c998709449ab4ca981c6365a5a4d0bd20d60ab48584b45969215245a24c2d80ba30b25f2cca917c933068638f0704fa4262468c02911a132ee0358f20996b160465a4c1998320e9c5d74cb589ca16c2657c65318d132a614182771dad329e78090bf04fa4252611c515007205542984bfb98462fec9c74c75817212e2635ceff11163e025eed3b517b9308e6668d250a8e354a5fdc54d0a9232f25f7cbef20312fde1ce89e897df05e47824be5a0fa409c7744be380c2058a5e8cc0f074e2e925e5c3a1073e2e725e4cccb09ca33ea5d5c7b5110504b6096812f0d4d2e0607280f50445082610491a896f32cbc83e82811dd122ae455936e96e709848e84b718f524d5a5b6c39f17352d6e603839d18bd2d6635381330a812cbe13f82891dad2cae7d1924a93874c8499849c1938615342a889c093872d142ac89c286930d2429446138d76184a58dc54103f614ea58ac467256e4a1a589c6ab0d5e301a582c2b711152be60e68e2494331aac69f4a158db21b6c68f49839a0a15ec66a44eb9bf213aa4c0c213005525c6818870092df1adc384920c8ba7144419d85d30a61158e36d857b0ac5174e09e91e88ba31aec35385d10ba524661cd90330ae121f6355887c908b0cec3598844922f141c4784903820e13a247cc6a30ce90196175806491e7041c178923a91e31abc70748ed919214a2474d0631aa1235e19d919491ab05e4807489f9bce47b497748739f1e143a435c66116f920ae2bf8872903b1b7436d8b6c90330f043fcce5106991bfe13085fe8d97378440e86468d8f11b424e46698b521272326c14707f9171e088808e8b8b01640b145ab861e2b42285c5e300c609720fec3f3090906de08c822301ea13fa0d3c0291295029692a87e48057029401581b7014a00ac0d381fd0e16382425186310c560e444fb8b4f1062220428585c50b8e16ac6598cdd199516ae2a385aa8b8f348c66e8d048b57139437487af106220ac2d585c707f642ac8db8b6f16161a3c7ff45c79a46163c68245c59a3633145ad8d368a1733cc67d8cdf269233ba257c4e51959107e6f1834580ba076a0ecc14711e6227a0d7cbe716de0cec48b402b868a069c05281fd095e00ac20f84a30b961adc0d78391169e27dc438881f0dd21ebc69188e90336171c2e241af969e27dc0d788310f9e2f9c4828c82835f27dc438881f106222041c886c70336142a015c4af169e069c0fe802b094606bc6918d3f13ee141c6ac81d90676301a0ecc8d7180d06be5a789f703fa128c4188881072206bc0ec42a1880e178a0eccd310cc2320c8eb8be6835f19342c7846d263a31ac6f38bc8805712bc1a281a70722196405a8669013a06bc015841103b2178c94886a311aa0a841c1402b83fa02d4334819b11f202745a7802b07ee1fe469f81fd169e02d4334819b11f2027401583f70ff2102c0d881af0cb21bfc36588190d4634ec2f28903049638da40ccb4f10de20f4438881f0cb202d4948839107060ee40778e1f0496246471b88f117c51fe62bb883110e2220440f87f91a46141c85585471782407466147f98aee163c589931d20b22f5c8eb8c74805702d432c802b11aa178a37fc1fd0afe3412365cb5d1a0231c495991888d8f1934589858f08da319c6f38bc2895f0d1425781a68a171ba43d783910a16171643585e506724b1220fc0a50d6e3ebc2e583910cb202d4755841f0bca178c8ea81af081637d49dc82371756184a257c1fd1a062d3c25789f70b8912be0fe80b50cd2066c2578d030d0e2e249ac858f1626206437f46698cb20e443fc44af9a062d3c438881f1a3634dc5898d5e868b02941a289f7095e1b6c31581a703fa06f41b684a30dd21ebc363833912de02543348b871ffe2c7a334c6db13ee20c444086cb0db61ba43d791e912e22d5c5968b6f11da1acc283866892e30d2c48b82510a0e163c8aa8af692df1b6c4fb8871103e25bc4748d2292df1b6c438881f0dd21ebc41888810c561b2c48c8b13122f3ffc58546cba0b231e48eb8bda8d8f0e44363819b12de0e12363c6db13ee21c440f86c70d9623a667d8d331a7d1b2e4748b668d8f1b6c438881f0d8e245c48c46c791d2) (q (ReplayFast.packedGroup 6 0x180a5fed38b1ca23ffa5fbcbf71e1e10f48884bf7886610dc78f4ba998fa306c6438e9314fd2e5e5d48c57073a2ff24edcba907420e7c5cb49cd939a2fdc4f849cd939a276a5dfcbcb177d3d1e7a382b3055a3d2a7a3cf47055e3ff253ac549029629d2836cc7b029629f2506c9b914193fb68368fed092a3cf2836c49709163cea3bfc75925e22b22237c46f0efd3f3e0ea8fc6928b03f44a24fc780b20592771c06102c93b56082845309da08d403f4ecb9bf213a2764c275231e0b92653c015084d2de65bc906d212a09e47804b7996f20a0413d8eca96f341341438ed6953326c40a38a98939f2de465349cd939a273a70bc5071c2e15ba5cac39f07422e52756cfcf1d923ab413e8fc69da704dc0d94ec9a6fe09fc74d4ec59da63b547718ec51da63b547718ec893eb148c21a89f4999b0e8466652c797be30fc1ce8c7c9dab3b4c142828704f63b52762c27f1d894aa6089898b80ae022a471c14b258e47a22b1c6530ac5088628892a881d3187411080e9005e4a6407580e90cf21852110c22111c618844c5538584964432996c14b265939f632c8e7ca3c344e48f09132a3ab10547204e7d8836383a369c4151b4908864cd91d501ce037430e91a50e16088438586b91cfa1b3436986f3032a2c1a9c1c09b013e1bc437982e4a6ff0a041448fbea6fb0acc1578fbaa3ab18748f2899aa09719748ac47f9867a1fe2771c28105120a1c8254e91a5ae42fa747c65923aa10447074e8d9d1e3b8c74682ad1d213b8e15782b31d913b1e2f6842e9d1f3a3c76382b71dc5387e32c8e1e851b0a341a7533b8cb2178a16cc41b05b2388a620c6db0ca616244184c39987215f42bc8a62987329942c38c3894cf299c620858314c9299e2be857714cd31fe99d85830afa31fa7d2c65b08423e92086c2e5021a02f2953c5cf04b2388a4b8c41b24824a9c5514341873e25c45dc413f868204fc1a649d3873e41545dc49a793a6052c4d34231845208c41a5536b8d5e4c14977525fa4be01fa9b4d27b101d4d6642090bea6930bb41335343898645e68bc90bea67f12c46e94dcf820242fc2488dcea66707941e84f87820a3e1a998c3a11bff1abc6ff4a9f828e2a7a855caaf0a922a723c6c04d21550dde19e829306ed1bfe35a86fe85171e34145483586761ad41308fff0bfe20d43d252cd873a44cc1df828f25994cb62c391e8a42b0fcca27508588da12148875067853e0e22829c65b0bc939ce26f8e72a04f0e9c35786211dc248549b74ee184c2409a769d0531dc23b4a829d05304fa09e48335053a0a60a0c842433f867e0d32193c10305120c9a990c06702060bac3f14321a4de0a0c190524b8b1e492a7a8c3e508ea3d44200531f99b20fb4043418b8a223894297806103154c4e71280610a5d470e1d3834306e13c5e15b80ff2385324632c85ea9827027c1858f1684d30be41344ba99922304c1d38ba89d4b1344752522380860f9424a922301fa0202987c30b0551403e35a8261201d4c0608c85baa5f7161c41852f3886a0f8c11784d115b90e8e02382b707463b9a937c04124dd4b161448084a58333c40ae52b780660572959c57b154d4ac609181a886434eac19052918c0a1a9a937c28300f91d2e0dc874aa4bf1ccc409855a90e700f403f437386860dca3f0c6d910e50c9e17583268e7f1f8439f524980aa097432d85e28977045422f850112e613e426a84baa477172c31585e4a46708fc18392989ee3044c6d448298be63dc43c588290c4d1c0e00880170e0545d6182940722e9483632a866ca3db0fb422351dd80d201ac1ad4d6986b647740348d68a3cf052c2c3911ea3cb1c248d251dd86ae0d6c0f29314a37346e48f751cd8d4a1a6429f48218b3206a49418820a39314642a051bf8afa20c28d4d1a70a7546760318ceca32b1c243665189a3ca15c26c3c2ed1b0d45ae58c91518ca62bda4acc6b312b2214238dc3e5009e1c6a8a7c1d3036944de03393e08487090c138511d83ce0f4287dc4cf1ee543362618f72a18f027c18380f8a17f13241f384269b23113424a8d90a16304c46f8474f807e1d3a1e2c3cf078a1bda856c1e702e142ae1f184350a460ffa240c10f09aa12a405e80230901415682a87cea15342441a990d6a133040c04050818afe4b2a7decfbd110141ae1d09332a063379c8188bb8a0c70e74815426384c617fa830c39107094176268822915b941563de902aa067052c38e502b867a0dca813c34306ad407e2c3852aa03b475c5d591d0a01f0d0c1ce83569feb196c7d7c2d90bd13c462618f109e070bc47814aa3817236ea54bcaa3152d3e8e32e8ff49c4719647114ee781fe3b9a6c2c65b1b09351e36c8d4699b71b8466d4f8f80d24ac26d3c10f1b4d3e2e025843f07c6148c2014add8bf22b740b54f878892010c03f46e3812a48ca15ecf8705771b8c15d82bd21013e1e41888330f9e47649bf83c2865b0cb419580f89eeb15ec4194f6782964602790c06108453c5e08c933c9e0f2364774d1db230137fe6ff86c09d2715f428381450a4e479c46c4e73860a43523fcc7f9177139963128b18995745ac65585531a1939566ae865319f1392e7eb8eff02f2405a71ec2e705ca0cac1544e2b8b1e2142058c0b1203d389e02b808c9c1f026c05084ba9beb0cf41cf8cce9bc71a5c34c813a9bab1a642a040258722) (ReplayFast.packedGroup 6 0x18147a18443074a1c62067c0cf05d20626019929881a3183430740cf9e5a0be479a82ed1e6200b406780271d9d033e79682f91e6a0ba406d83bb05f63d1426e8f3b1e720f9c26f8f41004e497479e82f31e5e0bb479882f91e6a036406880cf023a00d400f802d06da34ec1c083791e5215ac4d1876b0ede4b5c0c484731e6e258479582290e2e01047458db9271e4e6292ec2fb1e8a036c26c92d0a2f71374a274c1f82ee307c7994ed58b52131476a513d89a23ce284ccf3503ca3d2c7934adb85fe2b6a7c7c27d21312166182933c8c2b1854796826b1b423cc230ac04307c6134421a85ed08524e4c39b92d700da4d747988103050601fc7958f95244e3cd49198f4b05ea3cba135c5ed0cbe00ec745811b01b6362c796861505f6216413c8f331e5636ac8bd913d07ae0b5416282d11e6a03dc7979171045e088c280818f08b23c9c79b835304d64b5474948599e5a17b4799917b227a0bfc1558f2f10b24bcc3218e759e6e36ce23f8f3a9b1310cc96d4cdd85ee33724afcdc11e590ad61a9895f04d105be928897a81cf114c79f40db82de3cf406d84c50569036e0b78f3d15be039c79681dd01b607b40f581ef1d163c9c7948e751e6a025417c8353273a3e3a56fc10504092b0e0218f36927710cc6bd416f840a2b0c9e3939d01ce3cb41a981dd02de039c79680f30ebe494449d827d27563cc249dc0e71e5a0d4c0ee80f324ba24ec56281031e563cbc7988adb858a36ca561c1ef1e6928a612282a89377129427e42b583e23d02120c10304090826081926e840b00ec74540e780763a2c9ce80e681eb3cbc7958f3105ba0ab456140e781e64a640f78f3503d63ca49e280f501e603b40738d89048208dc11f8f2b1e5e0e2c1b789bb040e08241028adf14522b6c2c181cb0ef21ddc37487d5056a2b0c8ff82dc9e1f3c3c94353c580764f129e3c1ed1e4d4f1674580e101e64a6411b8f2b05063cc419a8e8b1e660a0c1eb8f309807300c79b53c3a5323cb22ced0fb0b3a4e9641287e8a73b07b47ca51c1a466025c7974d67822e3cc261bd3a7050e20a69128f2a8b67130c40092d71ee500ee7999191004200ec7a1939d1e7a48743a980db0d0209c206dcf2d00763d0c08885b31e8a30dc79893a501b6023c795843104f620a261bd3a500763d0c13f8111011e310c21888291e5516ce79685b31e623ce49d2803b1e8609fc79f939d1e7a487479b83e3087e17d41768c431e5608a46b345b3860a04449d4833480773ce42d98f45186e00ec23c8f26986f3ccc6f48f3095c307940348353001a4b7c9569323002609aa006c00d001e2b82238c10705d20c341848f2d1e5e240c6d08f2b20e647042384ac785ba0ab41418ac686470bac156832286430bac1568321186e4dca6dfc1e703c63c9c7948dbf1d0f3a1c74553c1a4f609d479c85ed0c1210b42218f42a77f489c79553bd802a005c98a925b04cd3b3602b8ecca7731fa43f591b124a24c540098266a76b01bc08980f885eb025c17a92dea763063c79952d185da0bcc79892d11e5d398e1f78e62a71b0bb408384df09ba3d049c68f3aa75f4b7c96b938f217d4e3604c84c300da4e3c85f92d725be079c0f1938ca73310a42fa8f429d0f4e3c798810705060104040872d24f63a1c796884b27313a1e9c78f31020e0a0c02080810e6a1e8c396927b1d0e17b47f693999e8a137485f8f3a9fdb3cc4141810705e209d419182ad1e5d3a1e9ff8f3b09ba4e2c7a24d8382223c24745938f050601049d345b9878e3cca01dcd831e5a0bb4088806d1b6e3cfc79b83e31e66065c3a99191011e3cac01d845f045209dc79e84c3020e43342dc87e50fd63ca4978925104ca0d4c79a8e87079238447974d838b663d14187860904de00849cc45b388f23c9c6c18f31274a16ca6c1d3a51b723cdc2688f3f1ee61fac92880db1e56360c18093aa9b073cb417d85f9045209ac799835307ae360c79a45b382224a1c08885b31e6e1344011808f1e7e10c422f8f731e7a4b5c083880109d213b42448fed0b52111c7a053aba2e64ea61eb8f32a74f0414040539d8c3a0444271939d08c2023c9d2c1971e654e8640a8560a73b015c9ccd1911e654e5608384eca71f10e479f4471855a11c29c6cf271b7e3ca2424c9031e5a08dc42492d7271617b4138538b887a1344216537f81060a041438f2d241b38ec795496985ee25a2449c09711253c0e7978e111e51368613f827704fa3d0c7958e8b12061fbc79e490390963a2c3a98f3290ef17e426892d7264610a400b816a9097041c17d827d087a3a9241dcf271f2a50c2314c4db014201cc0ee8107098618a421492d71002240c27684890b4e111c3be80351e5207840ef8f351e4e0c3407c8da1042a05d2314c3e1234d189e79383a59e963cca008d37f00220e94781401180220e9614482851d163ccc3a98f2a802317c421d84c3002210a43f5883b0c4d0046178810726fe0c8c2f8843b098601b4008842d0fd64b5c41d884b10024b7c3148671241a240c27683a50b26160443b537f8be210ec26187a1231f4b5c21648a783f2463c0ba801f1e7e10e4220843f1e7a3a2c4538f42a31f3ccc0c891119d163ff62208f3e9e971d040c781311e52078460f8f349e1f06447994e938bf20f8c268842e9d0f08ac156937318af3884815460793264e6474346038c0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb401d8e731d1609f4798416b81ea00347a0816b1e62005c79380771e5a03440678f390bf20e920b5cf3900ee3cb40068f4101ea009c016803b0eba3a2c4258f3c81eb01dc7968f39002e3c9c06780f502d63d142fc8ae11e6a0c0c1848f311e5e368423890731e7a1e2c9c9917d1d2639d207ac0f700ee3cb40068f411e72005c793811d018e2b7c1208f3d1e6203d418282ff02e23d14797875f0bf205ba0b5c0771e5a005c79380cf023a0c441858f351e5e07941a985fa80ef00ec74580770bda005c793806903120c047988241019e0c1c7978097061a3cd40f292df25ae06b47948139026e3ce46c5842d0d76110c35386051e850346013802d01b603ec56f80f909ae3cf2006c00d1e5a005c2c581ad1e5204e4019912b04e1003600b8f27001a0d4c1c58f34801b09ac7988f39065e3d142fc80d1002e3c9c0f380cf023a05ac00692ac871709ac7988f39065e3d142fc838b01a3005c793811d05fe0c0c7978f3506a6034485643a595c23cd41c5cf33078e45ca197c26b1e62005c79381e7035a3ca4067811d01b60c14239829b1cce4ab40bb83531e6a0f3408b83b10362086a14dc035053509ae1358204854717e46d0826684d7090400b8f2703ce3ce4067803504fa099c2fc8f4504d60a6e04c917b1e7509ae00b8f27019e079c08e8f951ccd099e6ec8703085d06b600b819b1bc647220b5cf39002e3c9c08e8027005a036c07d8adf01f23cf426b84d51e8221e479d413587ce10ba07ac0171e4e009c01680db1afa046c79a945106a63cb2068d25b12f501de0198270802f3ce400b80771e8a0c3c79680d106163cbc11780cf003e038c1828f3102d6099c2fa8f4300d604c479483111e6a0dbc120813307160a8c04a8135023a362c07a826b035a4a5c3f184cf1e8214e42eb426b803e005c07180771e8a0c3c79683051e6205ac1858f2f01a23ccc11780cf04ce09ac745806b04820a8c0988f29012a0a6c39793870992130c2128f3b1e7a3e3c23f8ac28537005c03b8f45060a0c44099813106160e2c7948f351e5e0dbc00f80e31e620c3c796816b01ea0344799822f019e099c2fa8f4304d63a2c07b803525e21f7414d944f0bbe3cec79b83e708da10dc021840084d70644943416b84fa3c3c74540d1802e01dc7a2830f1e5a01ac0988f29060a3cc412082a301ee0254067803526461dbc96f40778546005c0988f29012a033c0688f3106020cbc03b8f391e5a01ac268938715be3cf41358f3e80ef0cbc3c1801701a23cc41808f2d00d604c479483031e6a0bfc797836f045e04cc1c582a3012a033c89e93871e7217e40b584791e663a2c03b818f13c90cbe0988f29002e034479883031e6a0bfc797836f06023cb411780f7019e00d4978829b0c861daa068cf39065e3cb412083a51d1600cc0998135077604c47948133026a033c01980d104e10eee6c582891e8609c43059290874b005c071801f1e1d0cbe1978da11e710e2622b8f3e865f44f41208205054601ac0988f29012a033c96f8f391ffa21da151c01701ee038c0988f29019e009c01680c703c607847a08f351ae600ec767830d1e8a3a2c7988f2d04fa3ce47fe8ea4802f3ce41978f45054600b401380db002e03e40c48f2d019e03ec01d8f09271e3a94745432f802e19e2151cf39005a009c06d801701f20a8c79a81891e5a0cbc7a28da11e623ccc1e38e6c865f00b40c48f2d002e183c7a181350266362c301867a802f0a8c79a81891e5a01ac0988f29012a04cc067802d01ca12fc1d2801707763ce41978f450e8a137c26e85b91e790cbe6d08f311e6636341e38389065d0eee79c83bb1e7a062479683a5002e3cbc25f806b02623ca404a80cf0b3e3d1426f84dd0b733d0479d81e3275d167e11784bf02623ca4067816b0bf21e2c449939303c6167c7a083e709b63cea1ddc3a5002e3cbc25f80e505463cd40c48f2d02623ca4067802d0e8a135c79c8f451e8217e40f18892874b0a8c79a81891e5a04c47948adf08e63cf47a284d709aa3ce47a08f3b0bf215ac01d8e8b02063cc479f844104d632c40b984f31b690de66d58f32802f0e9425f80e505463cd40c48f2d00d604c47948095019e1f8c9b292df252e494496b83791e8a0eec26a8f391e7a17e42cf801702d6368479885b90669167e25f938f08510eee0988f29012a033c25f81891e5a01ac3f1929706f23d1496f92d705463cd479d8f390bf20f9c453842886f3047401984df09ba3d0479d837913450a8e0988f2902660474019839b0776167c94b860d09be13747a08f3b13460dbc151460d877611cc0988f29073606247968135026600b40198d8b0c1a17b43018f391e86183c15181e1019e00d4449876f89921daea278f3a8c1f036c13f82811e624ed4745460d8cf60eea2cfc3bb08e604c479481e103123cb40358095019e1f8c2cf84c31e71167e1dd81311e52078404a80cf03123cb403584730fc600b401380db097e3c2407c4473804e00b406d80fb15be03e426c8f3c877704c479481891e5a009c01680db1e8a0eec07d8adf01f23cf426b84d51e723d0479d856b08e50a8e1518f2e88e745f49d2859e87773d140988f2903c20624796806b012a033c89e92df25ae05cc79c8e931dca3cdc2188e2722210a8e1548f7d05450de61b682a881a3362c0688f4509a217b404a86bb0d4e) (ReplayFast.packedGroup 6 0x20479580f505123d0c79984591e723cfc79b861502e103d617483071e5e0c3479a843101ee090401d8e8b001a03d409a872d010a3ccc2438f94826b025c120803b1d16019c06d87d903d23d042da85a481eb0c3c89e8f448103010414180810e6a1e8c19140d1819a0c1c797830f1e8a01d4120803b1d1603447a1828901ea3cac3cf83230c861e8479d931708fe372479b40f580ea03447a1803b1d160a24039800d046e03d48ce8f37089e2bca07ac07500763a2c14480cd060e3cbc1878f451e76190c79c844315e1034679c80d11b6603341838f2f061e3d1432180d101ee01d401d8e8b026a177c795828701e904d601d8e8b05060ad2068c03b1d163cdc21b80d1019a0c1c7978075062a36b45638f2a81a303341878f4509a20c1c07b8075048200ec74585ed026a3cec16a8f3700860f8c21b80d11b9904d67a28f2f062a00ec745864301a22bc421b8f370bbe3cac16e82ad1599034601d8e8b05063cac79985df1e6e185479f40cd80e601d401d8e8b01b605ac79e92b91e763ce417c816b1e7a01cc06d80d11e82135c86380f91e5e03a406480cc81a300ec7458ffd099202640b58f3d00e601d4120803b1d1604d40648f4505e2034438c91370bda01048c28f2a81a300ec745800d01b607a40f38f351e4e03440ba872d02ee021209ac07500763a2c06d80e901f213647a285f105e22b2c09a8f3282d701cc03a80db02d63d0c07480f9035a3ce4008823f04dd06b67a18f390bda12fc01d8e8b08aa01d4144824101b600447a284dd1e764ffc3f592d727261e8c4008737272a4b142d3817704460ef419383291e5e0aac447416b80ea00ec7458f3902d617b43048f45035a0bd417cc28324190bd601d8e8b019e010c0208f37056b177c79541ad80763a2c396927b271505ae79c8075062a00ec74580db230a3cac0208283019e1cd43d18fed04de08fc4b2407580ea3cc209acf4b03ce3c9a066cf450c86237203ad3a9035a01d47a1816b026a3ce401d8e8b05ea3cec16a8f37086e3ce403a8f43026a05ac17a8f3b05aa3cdc1f180c91e8a033415a42d588b226ea066cf3900ea05ac0648f4509a23d0c09a80cd00763a2c06d8d8b04f20de41988f2b1e663cd416a82d122e214041118459031e3cfc79b8f2707c60d4c0f2842f2366458217acf3900ea05ac0648f4509a203341f3828708521f94978833506620bfc1558f2f045e337215ac4d115ba41741178f2b15b63cba143c03b222106b66d48f2c82d73ce479e84c300763a2c21e8adf026a033403393a902d63cbc19a8f3306063cd484c918f05e905ae06d88b71ce104d607b93aa819f10f49d340cd819e3cb49d480cd1e8a17e479c40cf8bda370203ac0750bda257c03a85f51e7101d679980cf00ea03bc9c8407580763a2c0398f2d050201c403a8f3505f206b2067c03b1d16033c140828710523cb2067c2b51e8a03a401d8e8b01b6033c796832f1ce203e4797813520e64a24396816b00760e2474540cf856a3d14074803b1d16003406d94511e72110c1d88f3d09aa3cec1f380cf27261cdc9128f2b00820e94041829b00e90ec656f8829074b00ec7458443008212fc6e5416b810a05dc0b58f94865f0bec01d8e8b097e0cbc79c838b88860012197c03b1d1605bc03a42b581d2036c18280f901b603a403b8f3d00763a2c26e8f3b1e724ffc9c9873725ae026426f8f41097e115456f8305056a3cb461b803b1d16010441442b581b63bbc79a83cd077109ae02b9286840b3ce479682b51e5609ac7a2884b04090ad6176806d15be12fc4818f4509ba137c79d8f4101320f9c9c79279001a036c0f38f2700763a2c85f93930e6e021414dc17702e909ae18a938d1d0d08fe18a8f4509ba3cec26f8f41271e0f9c04c806d15be12fc11b823f1e563cbc1758dbf24f106b679381e5107505c679f82f1048211046d68f2d1b423a9207ac04105e2090475280811e5a1cb4039878f01b60bc472c8ea51e5e431c79640c99e863ccc0648f3109b2036c01d81191d1603d413e8f2d061e18244b240f59e7e090426c817104d63cbc39681ad1e5a0c3c07a426b80763a2c006826b010a1d047ca426b88823ce20d6c00d251241cc56285ed0e823c9c1a981899a6a3cd20b8c03b1d16046426c80db013e0c2c60982a500523ce47ca8085108242fc79d871f0bda11fc60140f58c1219da064cde91e6501d67ca8f2701d209047988adf1e7a036c03a81351e72110c06580c7019203d47a0878509ae01cc796860f0bea4ef49dc842881eb3e547938075026a3ce422180cb02e203d421680730bea3cb20b8c4430fd24e4c8d88737044a000c9bf41359d1604d40b7d3b102d7003406d8174826b3c9c7ca82411e620c0479683031e6a0a041828f450be6031c15a40f581b603ec56f8f3d01d2090479888591e8a03e479c84d5019e0f9c79d40d181ea3cbc0688f3881eb133413a927b0bda04d479c40d1861a0f9c93d878f099a190c0688e591e563b1c8c240d1899a0f9c93d8f311d8e3702067c4431cad01de08d8858801b3ce40068017899e130c7a091631e790036013802d01b600347a080f502d63d1426f80f91e123ce403b8f2d271e00b4013816b1e8a00347a08e731e6205bc01d8e8b1b0e17b400b8f27019e01a407a80d105361be40f28d771e6905be0b58f4500ee3cb40068f41004e)) (q (ReplayFast.packedGroup 6 0x51c4d447838296050c4f0476f987a052c534476b86760e7440c475da0662a420c5c6b9131a062c2a0474f972a322a1a7c8c9069d1d161cf887c8e7f054c0ac803888571ac421547358af2385a398c09726411c7e0f88d9281630e5405847198db221120e4c5870391071e2c181c68e0709f48b346f9899248da33cc4c3127519de9408cf48ce3026ca2a466d81fa21ca314c4dd27c9189e0bd911c803b00c400e426983aa09a2136c1cd04d9185628893128c1f043c99f45698dbe15a2306c3911add182e1c98e3c804b131c479401d803a0092304c5871519181641383d08c07042c6e9437d82160df22ffc05f240117ee26a89ba8be703fc8fc430b861637b20b5c16b17ee110421c84351e1905ae0b585f3089a111478945f3a20e114c785416b82d644222f8d22f21c90c3618682728b7316e401545d78f6a0d5a2dcc65d0ecd169635a8ee08b3f1adc83b88eb0ada498a2a2c1690a8914ae32f8b2a89d3172c71144bf9c4a14449d1416b82d64462243c14b203d11e60a58587038911ce0a592c888e334fc0d18abe889f35040d18ac08893355c3308d5c888709dc78b442d8d761502215c5bf0cc217fa214cc7d029629fa190c3211e8e3d22212c54102522c6a200c33d069d0f361a191b8878f47dc1ab43bb8d5e242a1d8c8370dfd0d26403834910a90e9626184e8871701241ff873f01550e26709832f10d10de62ab8e12865f1f5c5dc43298aa6384a193c143028e29c2191c41119210c860518f471ff60adc804431181460abc469430781c648c217cc033006e387c69642f59532052c0a18a0485d71c344ab42d58fca1cbc21380cb00fd0ad61ce83a718c90a8e090874e850f132c77a426d825607ac0da42698216099e02c80bc84cb2f2c60442418a9237ca046c0550119004631688eb0cb6498c00885e2828b161c0a28e14847f00d4011815c8447051c0a18a9c840b051c0a18a94835b0284039830f25cd062605084db207905c627a84bc82df392c0b78fa902fe3ac20b7c17d02f63a7a0b5cbf708923c5209ac073002103d62c3814b205214aa073c65725c5036e32d85e881a31a5c90940c9a356432a042d1c310ae0a5c13681a881030a4c8e1403b8cba00aa00bc65d18e9004e26281e90fb1003e1889140801b12b49ba40058256453a001c0050006045c79882eb1e5e0bc47a282ed1e5a036401d8e8b001a4f04396400d8006045c7988f39000a0bbc79a82ed1e5a360c9df4005800a005c79c4005800a003c796800d000600ec74592271e560a0c6b3400d800a307c0018013010a1cb43c7816f1e4e077c7948005001e3cb40648f3101f6038c01d8e8b001a036c0688f2f01024efa068d14d041e3842040c22b0641004e002800f1e5a004c00180fb00763a2c03380812539004e04b80951e5e3ca41c08f68801f05bc01d8e8b1f2a004c00180fb01923cc400783bd0e62004c042400f81923cc4002816f1e4e000c01d8e8b001e03440f38f411e123ce44258ddd1e8902160018f0901f600ec74580e7010903460648f3102de3c9c01d8cbb1d15032608b80028027000c01d8e8b04fa359a007c097012a3c0a002c0031ace00ec7458005050609f40648f2b046e3cb2002c00301f600ec745806702de3c9c79a81e5000a4b7c99192b5001e3cb41a980d1002625e2040c0411e5608dc001807581c64a62007c16f1e4e3cd40f2803b1d16019c00180fb000a1f6439680e31c7601d479540059e6a05bc793800301c6037c00680970132003c7978f3b01023cac11c919d1e6e0324002872d2512034471d8f2c81a30d4c13240c98006038c01d8e8b04fa4f0a002c00300763a2c0028f08810305bc7938f3500763a2c14191c11e5a0d4c46540758006360c79c4011846e398a001c0031e7100160218449274d000e00280d7000500160088f2d01023cf4064807505da00ec745827d04823ff400240cd89aa0b52064c5f90191000e001807101a213240668f3a81a3020479e807500223cb4176803b1d1609f41208267054603262fa80c91e8903360408f3d00763a2c06d92b91ffa020479e807500223cb4176803b1d1609f41208ea51e8a032418585f51e5e41cc3c5928927261cb421580071f1d000e0408f3d00ea004479682ed00763a2c13e82411e4e03342f680d11e8a032430e80e908860e2c2678f4100063cd46b98ef324e5000e13e835304d21e1c94491b10e5a25e40018f8e81a301d40088f2d05da090406840cd80ea004479682ed048203347a280d189a20a8a066c0811e7a01d40088f2d05da00ec745827d048203242fa844315963cec38f8f2f20e64a243968f950109020603a80111e5a0bb401d8e8b04fa090406d884b040a10f42618f45000a17b40408f2f013e0c2c07c80711e4e034444480cc81a307940688f3481030044796803b1d1601d413e82ed0986090421e80050bda212c7a2820501020622068c1e71aee3d02066c0670df102060088f2d012e130c01d8e8b087a01d4176827d0482019c37c81e50c4d004603a824100763a2c03380cd05d20c3c183830d1e8a3cbc79a809701a23cf42638f39087a00440408f431e56212407a85ed0ce219b437e86431e823cec2ef86291b123cda07ac03b1d1601d412080cd060e3cbc0688f3d1e7210f40408dad1e55034606683071e5e0c3c7a28075048200ec74580d10862) (q (ReplayFast.packedGroup 6 0x68617091b11e2243f20cfd269181e297c49089231822052c07c8fb51d523eb47f8873505d206840cf8ae683bb1bcc10383b30b76162c93481dd059a297c5c58b4118360cec357826f10f90b365cd906b18c229ac19d8ff70d5e233c09e82d683bb0774166839d1fee4104818844e859b07741668beb14ba068c820903b064e065416bc14b1c4a4b1a166c745073e296c5f481a3208107760ee8bb1175e292c355887d067a09be467813d029638945e841dd83ba06547128209074e393c8368fde8413321c63e842910b1077681d90d700d20e9c0d18c86830705940cc4127805a0e3c1cb820724d2049c1c9903b1afe06b2093c02d024e08fc0c790bd005a08fc0c7818d0e76066c0bb83931b360b4416b82ab0602465c6354127871e0e4c1d9802d0b6a05dc2d3839707260aac0c18481059a0b6c0ee81e1024e09bc1da8209216e0c1c80543b5a0f24004183c56b0996209c170420982ee08ac5648793262e4ad410482e11d72065c80b426fa16a41d4810822b0efe0b82093c18f031a43b417781e11dfe019c08190f5012a15ac265812683bb441488090b303c615ac26585991046209495a873105c23c148cf9018830700b42da81830a86063c86b4183805a1bcc2da82072602066c0bb8397071e0e4c0c180ff03ba09bc18390170e7643d48cb856b00d22992183c2ef0dc6132c87a426f805a07740cd8177055608fc39d818d21da11fc77f90df232e3ec4873423f8b6a150a0eec02d0b6a06b60c7854283070bbc0bb8f9b1f0206540c7819700063d3c74a82e1020646c437187330996134c37d8f931f3e06b47b74069905201a453f40f5a39e3b8a034c3a7149500b61cb838f07261bcc15581830c2a38940ae83b5047e00cc0168129025603d47fc83d900d2369430a85bb208e168c2d08307122a375c1db90d501f604447ae9041206e3b0c17781e5007a07748228dc3091218e4261904281eb060c71283970c2a0574094802d006608fc1da851101ea0e3c1c986f3060e0f642dd858b0b46168486a8915076e044422a861d085a09bc0c5865f118e0d945e590d6885b1444216426f9c4a18540ae80330a22062c1b2826f21de3bfc87390f92122212c85e445587260e5c15581831c4a0ed418386f301ea18540ae812907b216ec2d085a31bae0e3c1db8527006608fc01689150222435404a8da50a22169c22a84cd0a7a4d8c6e144cd885a19ea22ac0fb1cbe11a42938095099a3e5c7a78e951f3a3dec7c28d9900d211543bd44cd899a03646e3859b092213ac42d459ba2060bbc868453da19e3c748949125224e0a240338024899b149c29e84c10999149e0f081df203113368118f1f225e077c26685268a7b02542938f1f1d72124403487228a4f0254033803d25be077495a902322064344896899305120e8491e43d9a2c614f20c1c0f503060e5c0b088790b46168429380710b363fa4036838f072e49a47da807107261bbc37a82ab060e16d427d919f1bae0edc7f880fb022e3aa445e800309863f3401e81e105de077431c83d91fdd166e1c7839724d205841c983071bae166c1db88bc8c0f08140a58a028a4f0e3c1c983b3071e0e5c43c85a324d216840b080f503060e4c37786f50556458c27d80fb0222042c08b88bd0a4e166e3c1839f02861e1a293cfb51f5a3f347f88ea90006078403482ef007a07747f783d90c72130c7f443d98912125c6e18fe483bb1244354414590ee0a6207ac1830b4e0e5c1c783930de603d4424829903ba07b40f78145028614f40b08ba91f6a3f7c7d68ff307b2312c61f889b101a1ebc29343d9873a068c4c983d90b35051650b89e90346273482040f5871e351c1cb85a324d2162c0c183930dde1bcc37a82ab060e16d427d83b701f60444085811701ea24dc4f48c4b02860c9c0cf86071c4a3fc475488bd00063f3461f803d05de141c0a2873509321aa626086388c0f060c1c786f50de61bbc1c983970b4613ec08580f513d2050c0b085110c0e1ebc4348b9f2272062c6304607871e149e38e8b9e864f15f40e287750ee247648f18f1881eb168c18383b70b6a351c93480f5190e27c42be81a30286070e77481c481eb0cf4193816110823fc40018fb51e0e070c68491e901ea12641fb84bd19c50c9e2888e25027a0c9c82081a310e6062c6a043279c4a04f41ce8f0717d50a66980821a83070e3c1c983b3071e0e5c43c85a324d2162c37783930d5226d437a82ab0b6a13ec0888117053205840c18327067a2ee41cf89d30ff21f3466791031e0a431404a8205227e0a0c03381a5004a1c120c1ca651872298c3c186070a0e149c0b4818285331bcc2888e25027a062c14c83651492297c1d090d685330cf43fc829914f921e637986ef072e1bd498084fb10ef07b42a1432794e629c419388588c0f297c3c18fad1fbe3ed41d086068d532aac535833d10ee2a8430a8e25027a05741a681290f5e21a48e386a90d721b0c560453d8a2214f243bc9b910b121ce1e087cf0fa21e9c4308e0490b340a444d4849872e1bbc37986f5260207ac27d4845908a050c54f48459416052c4db41c18382274a420c143141920ee1ce8bf48f0b0e7c3c248378b0216245574829873e0e7452e47eb8b0e052c8e547a39856152461747a181fe18e23cfc4d30c091e2e77484788f0f052c4f5478587422e6a3c1c78314c6) (ReplayFast.packedGroup 6 0xfdc06d85cb14f243fc53b41278bd6498c2f283f714ee16f4356869081b30e4c1cb802d029629cc0088a7504de4d5c3d687af101621a41bd86c50d860fdc09386ad035a29da016c0d9029604f4712802d17b5070e31692628383346c3298cd4835b1bd447240d9827a00441cb80d91c4a06b45598549154106b609e8e2504de0e5c1cf81ad0a922dc451781c10b1e2a520e0c39f247249dc44387d7050a4bd20d6c011072e00b452a40d984de00441cb80d907122aca06cc39704de06b406c8abe835b0e245554127824e0e5c5444127872e189451b40d98b1e1d12042d055078100b609e8e25005a049a034c5bf0dfd00b60088393072e00b409e80691c4a29d463c406980220e4c1cb802d18fe1b7c3578069029629cc28389a511e21b0c12585bd10be201c72180da80d30e4c016835518f100b61ce8ff7073a0d0c36f86af027a00441cb82ab1c4a2a5c01687a70f7a20c489983731bfe0f044a387d10f9a05ec17087b50eb20d5c97882f3045e0a5c31e87210a3a01a413d92ee80d301a40d18afa80d30e5c517402d873a39ba008c397071e0e4c15585a7005a00440e08d4703860a841a1839d059a04f471281dd0d5e01a473787a70f7a4bbc8998373045604847d08205035a40c44108a9501b2148428e85230692021431e8830835b0e7473787bd06e61e9c977913304561abc1a18bb920d61f5c2b285690dd218f4357839d068237fc83584d30bde25a2034c6f3027a38940ee839d076606b45558aa113721484283820724d211c41da8069207106b609e8e25073a0d0c0d6814b0f661f3c42f936716050b463dd8372840b0d0c3578fa1034608141a0906b0f3e251a0eec13d1c4a351c0ee8d2502962b020eec39d06861acc5dc89d3068241ac3e787d703ba2aa42b285690dd218d455c42cd838600443b582a085930e746ff42a183860e3c008826f0542389428893a30b160b32150c01103860e3c1cb81c1072609bc16b86f505920a84168858b253d0b4600881c304de0b4216bd2c918c10b461c782cd98be3ef46f342c98d5e30e46a383a1258e312c19d85070e3a43a43d287ad0c3a1c8440585bd224214a2150c1c1071e09bc1c983b306c63f42137c38f072e04f4712876e838700441cb81c3071e2e6a0e1c1c30ff204f47128a5902962f4c0d189d283830e5c1c781c105422e7c0e1cbeb14ba15f40d181c3027a389413742a1838200441cb82a106860b2451c8b0d0346418c3df91d9069a3d9c09e8e2516050b2655f839d068647940d687b3201e34fc0d190630f7e47641a68f67027a38943158d18835b0d0c3d387bd069a0dcc09e81a31c4a06b2150c1c1071e317a0e0ceb7072e0e4c37981c100d3162c03441c187263adc0e08c5b1c490706008906b00220e3c5b6838f00220e5c15082cd067a0b245288bd30382068c68187c10f86207c443928f0ae10b260a58a5885430e3c008839705422e4c5c88c390a0e1f848fd913f23c61c142b7863717310a863fc80108533130443d42099d4205f47d541dd8346052c68341ad829634220cfc9b9141a050c550406980d2150a0c1cc590ca630d20a6c01b004e01bc0c1401180220e4c1c783971c4a04f460b91810f5a067c53d4145943243a2034c18f03da0a62008c39318f201a43798397072605140348011035a3ada008c393071e0e5c0168c83055600440a681dd168241b446c877523b23d9a0eec54d181606860d1814b0f1500461c9838f00d23f6c377854302e60d741d981a10d764bdc35086a50021068637985bb09e64c041c7854306ba0a947ed867322861bcc2dd86f50342116406d82d1059236b418941a19b0a0a82034c397071e0e4c2c58069190606846078a7113d6068c0a18326834329ec0ee8c16829b29f42a68a6c80d316d42c58397071e0e4c1048393071e05dc2c583970dea0aac0d083011d6e06540c7819700d2297c6088c39181e0b5c0a585070f4a1eb48f18777101615bc0e5852908d2028c24a84b9181901a61558393072e00b4180838f0b460ecc6a392690b16169c37a837100d229cc4598a4b116229c451583070a0e15e43598141029a0edc8e183cd07b215bc40d91d90f6a4d5c770824b247629da1e6c6b307990f663228a78876f1acc3df87c10f8647643da8719103e221c9ab8ee10ade1c1c12683eb0c8217221dad18906e50dc61b88bd118e2157418381a31026052481f8ebd0e6639ea1b8c371174e07760a581dc86e30e9c0a583079f663f747d58ea105c2114c9d0876086032d0453e8c8518f62ebc0d184791bee215a16bd033171506861c9838f072e162c60b8a7b05ae06845e842db8d7a0d8a16bd20711021ef481581a1034631c2104ca7f1836321c21481dd83460c9a0d0c14b23021eb40cfc77711b2320a093c397071e1dba016c02d0de6049c10b85bb0b42162c1c78397040e49a40bb839305560ecc0ee8eb7032a063c0cb8e25033e06841048fb51d523eb47f882e123623c447f44209841241ac166ca4902962e42104ca6b029630fa0d0c58b04120b34137839d2082440c80c81a11e090b361cf8bb92082440c80c8f050f9e1f3404a81210a4e04143de913f0e0a47bc26386851cce0bdc1b8426f94ba052c5ef42099f6a3f7c034839f073a068c5f5419fa4d2067c104826f14962e9c5d2814b10b109be1d3904122063c141d3834312b2)))) (q (q (ReplayFast.packedGroup 6 0x3b406f8177043601c4037816f039a075c09e8941123a1fe447a848d0d4a3752295c17700e201bc295452d80e2251c80883a112710536106814c8a4f00a447d894100e201bc293889702de04f438e87a70f9e0f041d0894e8a57416c0b74527805223ec038806f033204f4275894d0d5e2504039806f067643a46b28b2f11a113ae0d380ef237618bc4a080ed077201cc488899f130e237c1d08e4889a70a0c76f44cd80e649cc8c3861d0a550d16030834489971a8c34c869f0d4a185c2d588f8898f01bc03881988977092c1914493a5860d34344868f2185121e31884150d9a1bc472044798dc233dc81a4471825a14b42ff445580a6022a227c09d1f1910b694a8cd886e7353c8b28d0e855b0ab47b1423780160b9a03ac055046e0dcc03a434f890e052c1a74429812602647ad440389b6335a200cb87063632621c1c38f070502b6260849109ce37e405643eb8a2a14ca1ecc3a7182d0f361f183d886e736b41e6837287b301b426892d8879b18b46d643c78a46013420143b79ed20b8a1dac54916010dce1b982370b9649221d1c65d02e10e2655b865315210dce22e856d1b5a176433a4371898e13b20fbcd9b01ee07da1aec1f10b750d264c88ee30bd10d0e2c08a3285e730942ac89e6852f08bc179829686831bf44d0433f8b0e052c88643298c6246ea193c8e91a910c6641b8a910b0633a2183d19b0c250c0604f8e8085af025460a41f583ea0dfc76942d1871a0e0a03ac07501150b362c4858515050a86111814b136909be2638d4284cb4df4001421fa3660b820fbc11b0a0107162248d6283431be49e490be81a707dc26d928d2421021605c865d13e5013e9bb86a11c4500b60cd80848023455423686688017002c1cb802d157a0044005802d060e0e3c0278c4f01a60c0409e82cc81a734ac0d1814b05a1013e005802d1a7a013c0d1800b005a4682027c0d3029600440058397005a2ac41c784790eea1dc43bc91d91012478c986871d03421b743748b9d0802013c6f741a19ece31220c5c0ff1ccd034e069818b1c4a04f41c7802d00160b5c183418b805a002c69e83070346002c016838f072609bc132808481a7002c690802d860e00441cb838f07261bcc155818b152e0c9c0e2802d01a6068461e41ad878e0f020d0c6f307260e3c1cb8011060e062c19381c5005a0aac54b80d303460a82069c1a10296141c06986dd06321eb43d787a70eee202c37487cf039611e444d8529078603fc2a380490936263405689450e7a4ad4170821f032a06b40cb8e968633052c38e8b9a81a705dc10f402d838a0c1c19383970de60e3c016818b234a187454e8a59146e2ad4534839d0a0e0cec36e86b5201e09843d987b70e521ed43d387bd10aa20e444387d125de0d346ad8e832266170c2e085bf1c560efc0a08e5906321e4c3cc87170f96034c036866f0c0107161cb8aa70de60e5c0c58d05060e0e3c6238f670f4e1f3c0e283c0864f00441cb838f005a0c1c69486f30316313455781a30342342c5ea90630f7e2bf43da900e860f0c1c1c98c82860f002c1838393192d0c1e3798393072e0c1c0c58c78860f0e4c1cb838f182e068453d418b8a22062a0d6c18f043d00b61c9800b005a06b464b42d785ae2e72180cd2b03460b465f9871d23d6418a027c507113621346f085290a8e163431f8493009e3d420d6c2d10022002c01681ad0556468c8c087a50f5a4c343bb8301034634f2180cd6126a2354a168c00b005a06b40a583551a410b367128d1085432f6c137c39d05a107161ce8be6835b0e5c0058abd005b1bcc388400b84de06b4005802d038a154c45d862507262bb2142c6af21d109be0d6800b067a1b7c0168011072e46043d291e3261a09bc14282a1186643a43418a190afa068c8f48def0aea18fc6a642a1872e00b400581ad04de0a14008862516210a168c087af10d21eb43bb832908e24d42137c02d00161dac008839714aa00b400591810f5e21a40d6876b22760e5c51341ad801600b41cb81ad0ed609bc14286d314990a168c087ad0eee23643698bb684df00b40e28011072e2a5c965800b23021eb43bb8a9d11b234120d6c01107260e5c63f81c5001600b40d681dd8da6318a0d6d2cb18e246043d6880b0eee06b446c8a70838b00441c98c8b005a002c8c087a5261a00441cb8aaf038a068c69441c5a0c62fc2005c38f002231341c781c5005a0e5c0088a6703ba002c2a48c3c80170e5c1c7911f0016298a0eec1c5071e0e5c0088a67005a0e4c9658c0e838b0e4c1c78c17071e0e5c01681c503ba154c3698a6083bb09bc42f87a703ba0d32137d1391491077619d8a48838b0e3c1cb801114ce00b40ee800b80160f0c8fe87cf0d0a40b2005c38f04de002c94d86ab18bd002e99b887305de0a1415086c30d0a0d343d68777105e07140e58de5241616c40f084c5093217cc00583a28543217c43387730f4e20bc0e5833f0b6212641d1426f90e60bbc99b838f05561b1430c885f10ce1dcc41781c50396482c2d881e1008e03fc2628499126218e20eec38f0aa600b413783c10f9e1e9c0ee426f871e1b4c102cccd1851077638e86d3171906b62a4889a824f487425d40d982220a52016c13d1c4a0e4c0168c7907260e5c016814b14e6141c0088a7518fe09bc19e86df0dea036412581270c3a1b1442f880706f6) (ReplayFast.packedGroup 6 0x2f12060c5cb01820ad465685cb0182187415a905304960b346318bbd15e60cec97787a50f5e1e9c3d888690f9e4d9c1d08cca859b172c060861d056a172c32d85e307ee414c1258bbd059a2a2440489a4859b161c0a590330f5a202c294850719650ad630e9053049618943d989a515b103060608cad0182189458040f598422e348ae89dc8183030407a8579196503d616680c1083e159430e8bbd18c60cec15a8cca81830b3430e80c10a9a189407a459b8b3627e21a7c24b108103d630e8b13169e03d42bf8585069e2b644d293410496051c9318659041a28021a7cc8b00562fc493f8c4c81eb1b0c42f88070f4e172c6f586510bc6498c1fb824b1b3d03062a685cb069e092c34092630ca2196442b80c101ea0ddc3db459b8496166c420c3f70d011ede5968a5910e62f321a7c9a510b20d3c2c6c6db17fd0dde3578f9926821b6c0a58ab6859b1edc2a6861d059a2ef42c692dd06ed16362a687a5261a084c35e8cab17f62d1401580810b1920261099164883f331432a8b4c86ef153434092630ca219641bb821317b90dde1fb83950a9a159437488330f5e1f0c40492bd027a107c0cd8213168a1af4655802b06ee1632166c7b70c3a1534166824b0aca33145a6884115110b362a685650d02498c1fb86510cb20b34419880911c62a223dbc84d0f6e092c4d28bbc8f6f2c4c426824b10961edc4d2820b13b121661fb83fb267626945e6434f869e26943478bff165a296432a85870ced213630e868124c619643288b4f10b2187493186590ca21a041fb8b4f0426213242cc3f710b10d3e4d2834f14b121ce053814b000521662cd88578b0e1614548484d8946166a425cb130c4a2b6451b814b268121263d287b123a1210632a833e905b0a4c8f048298d5e0cec0a38551119d147e28f88f0856b0e8415a48278dbe1b6c59a482588164cea411cb010c42345a410c81b0c4245aa40dcd550ca633ba40bc41b2675203636d8e650ac91fe638691568fc3196c33147cd943a19544e447cb8a2a1d823e0c58519bd1efe3df8625198a30941498b4c8f7f4afc56747bb882213d423047b7828e154494d47b38a9a2c022f3c5e70d4214ba3ccc799076b0ed4588479f8f0e1de23ccc6211a8a152468b478b8c42351455a86091a2d1de63bc8b008f0f1e1c3108d170afe35123c3cb110afe2c023c1cd550caa2df23bccb11151a28da30fc61f15e6188465f461f8c4a187c58b473f9abe194c67d43738aa60dca34ac01f08421de430e8c0101d2178c350869b0d2a1cfa20ec41d010d1dfe20a935a8ef72c3c2a4890e8ef303a430e85eb0bca1084337419981b206623b7c65308da4baa33bc14b1c2910760dd867688131074298852f08121a4220ec5130a2a1a4420e85348ec31a4429847458d5615dc2c7882c8e7f17fc2994707a6ae394497a45d18db2486228bc5170ba11c16095815e8b571c1c3828a84859b16ac1668c9c8e6b32dc2c08ca28e631904110472b8f4e2dec712450f8a1e32f2391c33b069a162c39587a48a1f155c4fe42798aa209e2183c14b21d10ad635988310a1e1ecc440858b06ae0d64380825f02d2197c1834205840a2e8410282b518150816102839d199a2f02390c245054d15d640b85748e0f15f42c48c9e8e0b15ec54046fb8df616242c18ca08df72a1c2c08a808dc7038c8c146a99936076a34bd2ef0adf092c8ff80ee88e30e5c2b7416d82da0b7a00dc01b08e10fae00d83ea8603006c180444f8036113a23cc01b08f117fe00d85fe8d23006c39f41898036062217cc01b05f1174600d85d08ceb006c8ce4077803601da007c01b001d19be00d8e068cd3006c81a432d80360cb2306c01b0c19192600d8cec8c8b006c6114641803634ea31fc01b22d918f600d8e1e880f006c2034635803639c230bc01b21a917d600d8ece8be7006c6eb45ef803637ea2e4c01b1ae503e600d80f88073006c01c4515803614522d5c5870b0a2a022d0c3bf051e0c54483459b8c9246da2ccc65d2515163660e8c268ae33ad44fd456f8cba02e417245698842259c29945658db2332a2aed2030b6114f636e9152843707ac0e6821a8a5b10242974073822e3de2014c11b28a1006e014894b00e6006c295c70b1c8d149e19d813d21d113ae87390910bf243e213cc147119901c632988b88037006c86c406f828643a2013cfbf1d3a09e47dd401b8036149c1b3401b8a4e228c039801b00e201bc0b7802709d6149e10c807289d7084c0ae44cd91aa3f32263c17f02fa3e9a190ce8d1a2605f419040eda32a1a5c298407381da01cc1b043538986109a19ac65b22b1069e1ce8d4b226501ce03981a6850b1b747ba414d86760a12039c0ed032a3894039895a81df0e5c077407380e6083486c40ef8172197417340df872e196c9044073829a265c039814b118501ce28d801b004e059407780df066a01cc03788df0c623ab216dc0c700fd053616d80ed8a4e03b41a9814d0da622620a6d0d9029a1b4c293435381da0d4c09e84c711450536038814c86a713ac07689971fb6162c0388ef30a3642044be814d00e6009c00d816311523f4c7e084cd114217e42fa8b2a81db13ac4cb852b01de03b403980710a7a0ee41a990a9202d0d4e07780ed0a7a0ee406f8177043601c4037816f039a075c4a08073238e1a64246852d02fa3bdc1a98ed68a7b)) (q (ReplayFast.packedGroup 6 0x10dc78047878ca628023bfc65317991de632a865316491d862c083ba8b3b16fc97f42638b7e199413142498a2a0a7c124437181fa167217cc10706e100be01782f88e6b136c90a463d8d8618f21e5c62d079503d631680f48e3f046438f46c38b9a2092214c095085119a633492e4824b1bbc37682e7024a0b92334c01f03721bbc370805100a61aa22bfc57f1c05110e17684428b3f1b8433440e78b12039a120c57f048109be178826e8b3b01246c843158c56167a188c31506210a8e0bf82a28b37133c2ce451f873a2cd21b9c6bd06e512ee5f8857f17b5127e686858315350bce17985870af2294a179cbd30afa2942122d37b05e61624673401b89762ffc36d851f17e2127c00d861d0d863aac5e685810ca609143bf8bdb06ee166a310c5490afe3e6225dc4bb169e188225dc01b09763aac24f82450efe147c30e865108c2498c12589a48c43147c00d849f048a1dfc25d8eab09461ba441887af10be44e428f801b093e09143bf84bb1d56128c2e5861d076a432c1fc87350a922dda25dc01b093e09143bf851f0c421b6c357801b0c3a1e643b089a5097620823b0c7870f3237aa39fc6f10de60b7a38dc5790f81147e24f820d0489127e00d86d30036147c30e83cb093e397c58a433785a60cda28fc8230d8620a428f4621963218846aa449d97b615444ec434f96ca446c61e4245893a0d3c12288230b0e1e2a28fca1b0c4226f2122c34f048a006c30e88230f161b0c81987af0a3e1eec410451f969e1ba21a7c01b1d56179c00d85cb1d5618741a7833b169e1cd438d851f146e0fe43748a470f5e432a39acb0103821ba43d792ef2196092c8298b648e374cb428fceab07f227da1a7c01b1d5618745ed8a5917fe2f3436d86531c6a0d3a122c245093b1b4c00d424580361cfc122873488c307042a48d490ca633a21bbcbf10a922f6a122c49d06ee006c30e846107ee1de41fc89f7169e21c4122880b04a21e7a24ec01b152e1ee418c434f867e0d3c471437780361274208861d2676173c19186590ec2147c00d849d09ea1cfa122c2451a3635245468ab6848b09145238a9d155e296432a854906ed091638d86e90f5e4bbc5f88bdb0a92091238dc6871bfa19540a585491f862cb224ec2930939185630a8a9b0b0a2a3a30ac5870b12334a2f3c8570c29127624e876113ee2d3c00d84150c3a38c42f3813d2709127e1e580f5061e4d1224ec01b0ec21edc5a789f709c621c43df89f7169e1ba43d788710ff621bc3d885a7162610c47cc833b07fa4bbc8ee8223093e2a745488ab70a4612742368aa6893f40cc09f8b6512ba33542ad824f123e029c409871b093d1efe3fd89f709c62cb452c8bcd17fe029c24f846d17cd1ede3db8b4f13ee3e648558b4f13ee3e6437487af20662d9486583b48f6f2fc45ed8a8d14b11e7e52388e316c91d8600d87610c3a196c8ea84f5169e0fe441086c30676208c996878b946e188455a46c38d862b623b0c01b0c3a0fe436987348e7f3aac39ac78b0f3d1cc63048a588d8718845fc43f99b0a172c1fc80f48d2b0e3c246467786762e6a30fd01102fa3bda30accd50b122a72309d03317e116ae36c85aa8ba7103c25e4417882e017c29a45ab8db6163450a9033157514a64ed8b968a3f1a5412e450f97da15245eb441f949e194c52b43b7876e2f1c2c28bd4876f16042bf8bc286cb0d942c18589178d0d0e1a18af50b0628b21b2ca4f0b022952179d37b155909160a588330cee476498140f58d7623aa00dc01b0c3d03a62b28f98818305cc77940818a3e3f0a00dc081018203a430e801b0cb6361434a8c010c89006e04086bd01ea0d8c30e85cb20a603046c280e91f4a145432d85e318021d84046848f0d76006c71240f5818218740408d8501d2172c7d285150cb6300482986c3048a0bcc37d80e90182020432d861d1b0a172c8298c011f4a145417980f50dc21cc2179c6bd0ec2198c166c367011a123a07ac081072603d2102c0f7253103d6040861d0b96414c12580c10d8609142b2820525de1ebc374873f0c3a02042e5905304964bbc3d788690f4a44fc12286af01823e946c280e90cb6300428a86c30d7a0b3407a8367011a0e9c24787010cbe0eda166c0e9059908162b28bbb17662e3432988ae8103020412286bd0b56030407486bb0a2211e48f883b3040a0d9472287210f7e42ba040c5ab0426091430e80c1083e16ac29486c306761cd401591f10f66143c712813d069a1e943d7930d10d203d404082f28b57091430e80c10d8616ac20fc529018209142b2841f0ba514a61228bbc8897112c5a186531695112e32a865719450bce5a1857b168d091606080e90c3a189412287b70ab2196c6c28c01059a26f2122c245018203a423c429385264acc54842938b1215f466f42458c26030435e80e90a52156422591f105e627bc4e48a1d13b20a4c35d85111c4a18546d2839d06ca0ecc0aa840d215e391412280388a5314a4309c0c101d211e430982130897351c3db845108961894060861d0d862bdc567891f146d1ede31287b715b111e62e586bb0a2218546d2840d08f11ede06087b386aa3f0a361c5cb102d184e31280c10c3a172c40b8ad9163220345778af70d5e45442a993548a53189456c87bf15da478457243b78d76184c9128ad1076e038c97042cd8d22389215ac5890afa) (q (ReplayFast.packedGroup 6 0xb641c1844b0aa61f0228ec6af04ae006c360885f0f4e0d3c1dd881d21961b7458444a3967a322453c860918ee0b646368d33050a320224ece2516c5102604f809b11690d3e24e834f04ae1abc037801b0676102483890e8893b1abc00d86c110be1e9c1a782570e56185424e903303821abc00d86c110be1e9c2d583ba893b095c1a78ab6870710547d7434f80de083432d8257069e1abc00d86c110be21a43eb87bd072e1af49b5824b259a209462c434f9926095e1c1825726c60d3c00d849c869f0d6412b936309460e0c1a7802b0a3a19546fe8b370a9249fa1a7c02b0d5e006c360885f0f7a0d3a28ec6af00361b0442f87bd0db60d3c1208c4d22362dda251c01b0706095c9b184a3093b127435786c110be1e9c8199331157d12769988d228707095c00d851d0a3e4d8c3db86db0d5e1b0442f87a70706127463c451f8a3a01bc8f8801b18f21abc3db86db121615e4641451d84ae006c9b184a30d5e1b0442f87a70a3d128e12b801b0d5e1b0442f87a725de092c03944618b7e198437f42578d5e006c360885f0f4e1b6c12b872b0bce0eec329857e860f0cec183425784ae0d66106806e84af1b6c00d825708c20d64395877b15160eea1acc46104ae1abc037801b005647c41ac86c110be1ef428e85510c76128c5a9455196be446c34b451d8d5e1b0442f87bd0a9215445a884a3a2361e8a230c4a304ae1b6c00d872b151611841dd44a380de47c412b86db0d5e006c360885f10ba1e9c25187250a9a18ec65083f90e3a339428e859c8e4b1abc00d86c110c23344329828519fd128e00d806f04ae47c435786c110be1b6c2a484a3038220c22a8c6db0ca61d821acc25700de47c4357801b0db61b043c3885f0a9232bc3cf425786b2095c36d86af00361ecc54587251be6479c31d86551479095e03791f106b200ac0de87650db605dc00d82570f32195493f8b3084af1b6c329863b0776160412b8c3a86b30d6435787b3151615421acc01b00de47c4416863b26d6092c32d86db0d5e1af42518ceb1be60d6448b8cde905b006c36d81c10f33128c1dd463b8db618ea3b2c79914de1b6c357801b0ec91e6603791f10db61abc00d86bf10be1e1c3cc879f906209042c28c688f0f1b6c6398c670ca6160448547658f3237ca3aec9f712151c9600d890f121518ee3298585077515fe3ae81c08ab31af431945518db637ac32981c123ce2a42237c9731b720b9a1b1c6331b090d6631d836321d9095e9b586af0d82217c3d3871d00960cec42e87b10f7a20b41ce906323c21c941ac81230456095c237814e8a3f29ec8198c78881339f49538408893b4bec8658a2a870728ec8198b3a859319649308c9083bb02e42bf406f8a3e01bc0ee89d70ab215445dd86d317b107760378a1d0a3e1544037872b1a3501be28f806f093a01bc0ee86db00364d8c4e8865326c62744712813d1fd615ec4ea41dd8a3e01bc24e801b0a3e01bc2ac86d326c62ecc5e08653221615ec5db41718d5e1b6c485406f82e21cac03786af0db6147c00d81dd0d82217c42e87a7227e282416486550776148438e42c99382272c8eb865f0cc20f2c4e341dd82e21cac03789bf0caa27ac35786db003627b42bc890a82e3006c28f872b02e20e0c0ee41718a3e15442ac872b195a006c0ee851f00de1cac2a886af0d82217489f855705921a5c3b286550db6242c357801b0d8221743d8885f0f4e147c3c38659082213d40b88a0708c51e1e4e1871d02f630623b2c9c116ce475c330865f07962d8234bc02b1875077628f85510e5601bc357801b16761b0442f87a7108101be0ee851f003601bc39586af0d82217c3d3833b26d61c74125865b10961af44ba89ad0386147487f89b080df077428f801b0e5601bc1c1c5510d5e1b0442e87b110be1e9c19d90e9111a05ec60c8aa080df15443578a71067601ba0eec01b0a3e07743b283830d5e1b0442f87a70e3a21a43eb869710c21b6c3cf85210f0e0eea3cfc9ff03820a1450143838d5e006c36088690fae21743d8885f0f7a1e9c430839706764bbc38e8697049604f458385310a6a196c21092cd0492277c4f1829f8ca60a12124c5150d4a092414f825f24ca0e0a3b2c51f03ba1cac36d85510d5e006c36088690fae21743d8885f0f4e1c7434b817b038230644e183ba8e57006c393c6af0e561b020eec9ef0a3e154463c851f0ab2077228fc7270f3e2ffa0d3d2ef0036069c39290cb0a3d069e56681a715c51c9e3cf89d90e4e1e7c00d8bad15b22cb436292f910d11c9e00d884d0e4e1e7c36288690fae219c3b28a5915b20f0c0a1861905060612393c79f0e4e1e7c439865310b121ce3cf885900361b14430879f050a2f9a42cc971179921363cf8bac909740cc50442218b9608823ddc5df24811e7e3cf801b13de26f435786bf10ba1ec442f87a7144a0e84392c6af25de1c9413b91ac8f3f1e7c3d9801b0d5e1afc42f87a711ae1eea3cfc7b30d5e1e7c63c4841a1962ba2039c0ef00e611c21fcc62d07f1209632d870f0ecd1cae395885e90470b9493882e69043056c0aa866e902f0b64711815b02aa39f4337480da482192400b480997362fe4603839f25751c9e4ec8b1317b61c9c5f347c196ea32d45aa47bf8afa15ec54942a18542088c50447bba4fa348a3dbc655167d1e7e4f7872719051e663298c6e8f17) (ReplayFast.packedGroup 6 0x281c7b483428ac7194c6af434387ba0f6c5f2424180360c1c12090cb068615a2120c3070ac627dc357801b104e2d941208b768ac703a40b8802a86871ebc434936f0ac50c1e0748171842600420a4c14b12363c6c35f40e981d2006c2f3817102922ffa0b8c0e90bce006c1838d1b038205c2183c6af00360c1c360885f0f4e40cc1c4430781d2179c1a1801b060d0d0e1a18ab6860f1abc1834343803605c2122c14b11da40ca110cb652066291a074c6d301d10436316868081d30914074870101d2091434a801b01d2091438d8837021a154c2b283ba821b006c35787250d8103a60748bcd01d20d0c00882450b12043418c8f990db633ca086c01b0d8a217c43288390f7a196c1c986bd24ea1084086809f051e10346798cfb08c2470c40d8c350dc2190411040e98b1209140748bf101ce2ef2074c5890e361cc42c080e701d11cc6122801b0d8a1c9642f8aaf1882352238dc2450b12194c6a480e7198916262c48af30aa62b6400d86af0d82162457b8867105e32d45794589848a2c422b4c6af240a432a1a1c343048a006c4fb85690b121a5c38046fba60a432a2c4c5890aa6159437d83bb164516265218b2916a616241dd86dd16d115a627c86c510be1e9c2b4831916ee2d345ab890909ca39fa2b4c25121960d944fc4343848a0d0c00d84f90c422c445798ad90aa6134c73f83ba848b006c12284150a5e2c4c14986a1169e036c3ae424580221c3412283930cb622fc34e869b19d615a406d85e5010e0434237922b0612374c0dd81aa848b006c58989f71c4a04f45a786c110be1e9c122890a8e032fc42a98bbc8d5b25cc6dc82dc85f70bec496459f8d76167a34bc25126d51a56652855319d1091638e82448d0b2ddc2a98b4c8d070834387467ba5d22ffa302c1e70c0918ee14090828c732dac233401987ce006437c433780b60cda287c9090a1e242a310cacf0cae2bda30fc2731d89095e12b857d0b0e2bea067c37b19a9010602080ce8c3309947dc461588ba14ba2f8c5f10b0e15f45ae450f8d5a1abc28745f1947e15e452045d7905634a42bc8d0e8b571d3c2d54385910e45120fcc1f3091a07e41c245b19a46416468d45ab98a220ec646459d81c6039433d45918d661c042eb88828aff1b642c8410d821a0b7a2bbd2c717a20e7c1d08b908adf187c86b45639a4615246a843eb8dda021c98f83ea89fb135c27e4551963600d48d445179a4e145c01c45259fc23f8c21b8fe68a3f3a8c753451d9d3209dc74d4503921a150a269cb1109ca2bda251c4a31dad13362978e7d0a290dce1b98cc4897742440be90028947422c21e908e893f127c8ef8ed104fa419224fd08309a641420bcc17904fa13320bccfc502f2401a24ed04d1ed60acc83d444b88963b7421c8eda88971104229909a883f3b7c84e843d21410fae25e8e6a82bf00d4011815e876f00fc01e8002875f1e743ca84330f2d0d3e2f8834f24b23bf21c1c41b09f10dce8378cca86b3139467c434fa43610cc77c431f81ee4c2a17fd16506e632b215ac71b1305043e16c8e7d0836196469c89f300b60fac95380bb01ca043ca2791d284af28c42bc8a2e838f03bc23882ff1451069e07789072482005c11c809f00c60fb433a860d24d9039e2a98cb50a0644ea008c1a700222ffa037c66117f1004600881a7038e0ad41794011834e071c36d801b00224ba415a80e68023069c0e3801100de006c15a831f14b22f6c12b8bbc863f0524755841124420e8c10386c10146217c42e8a5917b62eb43b9913f02960724874880903360ce434a41498db61dfc0a442b586b2004212bc54d23cd071e03781a723e21b6c00d93631c4a04f40e38245856a293c2bd8a5283bb2f7c2c38a5c81cf442c485868501cd0526589890a81cf29749968bde802300440d3806f097647c40738a550afa2f82073c5770b0647c45294011834e2fc40738011034e1b6c00d86bd02920774484890b176a1524755852483bb069c974414981ce069c1bb801b034e00440738bad02921cc45ed41498d8a21a43eb885f0f4e19645ed81dd0d1e15bc1a540e7a6c600460d3806f048a004407381a706ed039e00d81a70db61dfc4844011803601bc0d391f10db605243bc890b12121a0c7f5813d1c6214d41fb80111766154c5e340118db6004452a8b2917c211b40734149803601bc0d391f10292095c18f8bc70aa638c45d9431f8db6194c438890b1fd61fec3418e310a6a0fdc0088a5517c211b4988856280231b6c32988710ff6154c0088bb684af1b6c09e81c78efe3faa0a4c2ab003601bc0d391f10db624243628653083e217c433886917462f1c47f88fd0ee620bc3eb920b07820f0c2d884c515aa07a4177831f0fc6004c3e3873904ae052431c81c7178a068c2d683ae84af1b1442f87730c323b9c0e54245876e47c41b241a784ae006c9b5824504a21abc19d90e9034e1cac51a814b15fd091612b833b00361abc1a790e9027a069c522814b0939069e037820d048a095c1a786af00361b0442f87a710d21f5c42e87b10f7a069c59e90cb15d5091612b834f0d5e006c360885f0f4e4bbc125833b21d204f401583830dce1b9412282d9093e40cc3108aac8707095c1a786af00361b04430833b21d204f442f87a725de092c01584a310ce20bc28e83830572006c51043838ca22dd4522860916c6))))) (q (q (q (ReplayFast.packedGroup 6 0x2e4361821304b6361432d82c50a2e03dca278501802e2a8c20885008a2f06ac12383c50c1900b6016813d23021e943d3930d0f9e16846b8402d81720e5c01681da8747160c0a183a31119132e32b883288e317a437686a688b314ec2a185190e810dae1b58fd684cb099430c444b80424ada20fc0971b010fae225841e84f3006c0e24255804606842478023034202c437082552486021a12ac023006a00dc32487970f2a10d43e441a18dc225cc04580e5022a48a41f540318062132c28b40b18162332400d8ccb016233249b7885f0f4e068412592ef1779068622c8c6304aa2a240588cc90d56033c0d08c25186604f416c8cad04f215920d0c0b11992033c32c82551512122422c8c6326de217489f88651072217c92688070d560bac65c85710b7a172c65f8373198a00ac2fe924b08e20684147864e8ae3095454480b11992033c32c82eb1972388c2f48cad07ee40940a38565841627ea22cc0b119924dbc42f88690fae21743d887a715e638cc5de42c98dd24c9448542558162332412a80cf04960b249b58bbc84ab02c46649363195a161c0a582c919964dbc42f87a7100e4af41a883f704a90b26058801b1991095612582c881632ef4058825506af18ac8cc425584aa318c65f835708b2332c384878719711166058898c86af332c1d0833b06ad095612a857086af1e7c1aa42558162332c5de835708b20e8412a445986761b442888c630a6204f440c4357977a332c0588cad028e4b2412a43558d660d5c5d5885084ab1b4463140b18f3232fc5de8af304c202c41258255177a332c35c8799197e159422c8cc484ab1ca44fd8bbd24ae051c3d18cac81631ca41b08799197e2ef4579826113f60d545a6865b0d72332c2b28cc50ce60dcc2df8459111a2a243d180b1195a32cc04785070fda4bfc06f880504aa32e222cc5bf0d660cec3d2913f0f624bfc98e835b0a0a1162394c799197e2ef419d8ccb06be2bcc6318b730e52221c1b991d686ab2ef4665835513f60d7c5798c63063609449954355977a0cec0bb87b3195a0d543db8cb904260d823dbc1d919650d565de83550f5620e435c879919962a249a68c630e1632fc5de8af319961b3430e846119891ece0bb87a38a221ae4212853086ab235c38e835519591e7e1308af28f331adc3158bbd0d9a332c378870b0e1248ec6318cb90496227c3c3c58f19651dfe130828ba1960c6c14543998f4e201c1cc477b8c5647922d2c3a70b490e661a6868f264d0b0672982c083af075c1cc4779822236da33ac25b04b200e21dbc3b700fd0a06353823d026e19d213fccc104fe0a24140907e84ff3bac13f8ed8879b025c17b83cc8edf01b404c84c925bd1d9637884bc888708a4221827726911d868de85428ebb1174713474f8de61bc4198939f0c6a0b923a2c62b20a5026e04d80a109711cc600d8f888aaf15ec2ab47258cb2401238dc3b3010d1c36386866a8ba713d42e9412d825a3a22219c4c1091621fa1d2c43307491c06950927b099e329c11246fb81ee501a104cbef041205fc0bd8eb28def09fc77842dda466370416e469596ae13945bb469188363242342d08b099e424a322c6450a2a14ba340c52f081a1a4233bcd2d0c8918f66c2803904b618f2322c65b0b9e09642f445158d423e9428a45d58b5a47d444d42b588360ad2299c7cb0a2a1496206852e8a3f106c16443898baa0e22209c7b719250e8e8ed81ca84cb000c13282b71f950d16292851e82b7056c1a2853286b3353c1ac8cc8816f02dc20983a28c0f4a349074589a75a01dc9f78016868f07cc0ba834720c115d619d83a1199d0a5e9cb82968ad30e4c386914b0a5d14b636c8e368a270cf433b44cd88361332131c6b504c5121e289852c81a3034424345578db61dba2a2c57d0ae9149e244908485771b9c15d44af86760cf456944598b161512056c10101590eee30389ae87131a84410853281e31b049b780f08687052c1c44307825a0d2217fc5e50d361bda067c01b019e0a7c1838bcd17e2301c2c0910a853f1dfc5ff42498e1e0cd2067c0cf060e1abc00d8b4f048245ac48542419622160457b40e988b216ea067c6af01d2006c0678011060e0904124865b016233ac360885d0f621a0400d8249066a4e0c15a84150d5e1b04430829f0aae154c8f889fa84931abc12485271c61092635786fb0d09090618380e90022033c19d86af00361af435f885d0f62090432d80b119d61a0419a9383056a09241a142b581b620847fa4249866a4e0c20a840d0842190412482b50baa3db215ad3831b0a191214fcd491a520a7c67442418d5e1afc43085690056209c4fb8b77127a2d5a067cb4f056a033c120865b01d2004419d801b04260bfc0e184af03820eea257c5491a9234a49578d44819f03a400882410cb633ac058801b0d5e1afc42e87b10d021fe45a7801b0d5e1afc42f865b0676033c1fb80db0b7a172c2578854819f006c35786bf10be201c2c480ce895f006c35786bf10ca20e434a85071a4612bc66a46959a7e34dc2308d30819f033c66f458980361abc35f885f100e16244328839095e0dec6948d3708c234c40e180e7196512be00d86af0d7e219441c8d1b1a1e341423087451a2e070c25746818d36021c06d9053073636dc8d6848f26364a4c3c845899a7e0dec6914343872e0f7410582e705be) (ReplayFast.packedGroup 6 0x7cc817409b81363daa01ec177007901ae03587da8137036c84840858ec6061203cc497071500f60478013807a004a033c17f212100f601e90890232423c84580e501c2038c2f98f6b092e026a01ec119211e00f4261908a807b42440888ed7007a010625d817f0e763f0201ec03d1dae021403c80e501c2038c2f98f6b0cda1cb4950804120060b8481781f506fe083c9354041810a04cc0fd82151cd900f604286a30d321a9403c8119211e039407180dd1c1a421c0858f6b0222185c76b907d05de00f40f081e5205e400c84580670cda1cb493d8353217e0f84846844705021224020403d9dae00f483e809300f203ec89b809f0e05021604290910232423c0599089015a036e36b908a815b02b406e80e50026038c30b907d02223b5c03c80da816702b406e80e50026038c30b907d02223b5c03c80b301b7251415582b7055e41346f6907a816b130484640b3815a0374072801301c6185c0888ed7212204648478e0d097605fc7e081290a7214dc1f785ff0082422a056c489002604648478491211a125c8f69088813f177c5f2409b8232423c07d83a510024b5c33c4041a0fa413402093791dcd01ae93d8678802704648479093002616a484840138232423c84984c500f2422c0858f6b0222045c76b907d007a01ac8468491002602b418b8c5280d7044476b803d022e41f404d8119211e131403c80fb013e139c62987ff17ca4bf442d82ab055e01aa04fc119211e039424484971b86422204dd0970136024c0368119211e131403c80fb01c20bc417c88010ffa4c5c3ec82d70222079c8178ed7200619b4098829a80833b5c5f280412099026e08b907c810b042c7b5406782ee07ca009ced7007a019c83e80930232423c262807901f6038c24880ad09ce314c15582af0ffa2f9483d82d70026404c8178381210d01e608c908f2122114c0888ed680e7251477382ab055e4134035c30b20f501961c0907a808f082c0444025873a00b200cc06d01320062007c69b1f46196c00786c30bc6104401284b112e600a63ce8747016211443e440258dde009404592a901c606ac17140258d361a4c3a3841d094a513c3cb879d09ba10ec30883730fd9003e37080170912196c155800f1ed2009412c82c50bbe0b2c670930f097a4eec27187ef0f2e4b4c3ca874b0f221d5c3f684d100920fa43d040258dc2003c7b4801703722384377869f0d361a4c34e84890cb60aac2388411081611bc3a587690eda01ac01282e70eae06ec02384a527d601e43ce87ed03c60bea012c6e11ed21db4035809f09120aac00680b309620b1c043879b0f3a1e44260810704ee0bb401287ed0b921e5c3f383e7050e078c2704025804a2c2c0d28ae4801f1a6c7d186ef002e196c00782e51cba11f40068db90375003e377869b0d26005c32d85df1c1e4edc00782e31b7612f427784d502361fbc3f6879701f200a43a5878906061db430d87490bf20dbc62a400f8bbe005c24482ab001e494c3f79163010e1e543a587890f361f9c9a3929507ca0a1c923876d0fe6190c14b400f8166005c64a865b0bbe383c34d8fa30dde0aac25b80730136003c4b991911d5624d41ef80b4801f4b4c3a587890f221e743cb92a50eda1fb4261822f09ba003c3a4836f03c20192039c5df002e32549db8073252a01d43ca874b0f121e443a483af0f2e4a941b781e1010901ce32f85df0166005c64a869b1f461a4c370869d0912186c0ce80db00e626544b992870c2a18c42d883b3038a086447485491c9901ce32f86930d36186c96981b911c21b843a587910f2e1db40398c310bf24bb206dc65b096e4b4c32f80b3002e3254707869b1f4606e4470869f0d3a122418980f9031211ec33a80db0e961e441d7879d280209ba06dd2870e86064c09d40b58dc225cc7558631002219cc5df8e6081371e0403a87ec810b39a41e64073875e09bc3ce401781d602e41cb865b002e07fc04292410972026c20580b503b601cc33a81b10c0e49b407b9173120d02d600b865b010a4904205809b02a203ba042c0eb016a036c05a8017041a3a3c6c2863d002e02d405c83970cb605440ed81310362208c04284110332005c1068e8f01d602e41cb865b032a076c039867505fe06c40428411222e07dc07b8247120d036e17f8072816b005c10680eb01720e5c01a86c30816173455180db09aa1fbc05a866b04f21a0a05ac6e10d520654247401781720e5c32d8017016a00dc01a802308162034551917107e61b8419540b5802e02e41cb865b016a13c48b8928519b102d605c865b0972005c05a80f7040603ac37d83b9034d02d632d8dd0802f03ac5c0801701720e5c14e870f0b72412c8ad8ca9289e02d498f803506573d94354429d81d62e0400b82790d860a7200bc0170232140214ec0eb1702513a13cc0eb0c62445c3dd807281df03ac33a807281d702e41cb80eb04f203bc12d85df1546490426a820b041e080419680f9120e0a7430381db065600d41f98f64865703bc13c82ff8bbe021215ac6e122ee4842077c0eb017203bc15a83970cb6082c1ea869d0d261a6c34f812519b611c40198be303b509e607580b9072e196c6c286c30c7a09e400f860b05fe0f3c30640eb8142037407582130a0109e6105865b1886145c483832b07aa0f741eb85890d261a6c3a387ed0d9e184413c4517841e)) (q (ReplayFast.packedGroup 6 0x6cc1b684831dae11041db872d0f1e49ec6ba9372814b4244052873c80ef424404984d5014202b407f907d00ee17d484b90870dfa166c03040ad899e01b496f80a5a5ae43ec030c47f211101660028fc1037e4244024c0051f82048401e847f2112010e87d80a51a5d001e7c3823508650016845800500923692002c04300c23dac0028059200500160b480ad0026010c0308f6b26c219740249089000e00f470685430b46002c002916f205e06948474061800e0184847873b047d02b6009804304ce3dac030908f000e1cec80180ad0b6a1a12056c043212201248448435000e169c01e8d7b0fd246c440982e10ac240bc067812b132101868488049211210d402180070b4e130c0ce81010b66139a024c049211e422c848921d1dae1104024908f243a3b5c021860f1ed6018401e866d0e5a1ccc9508813015a146c0b281290256046c80140ada122001c2d3803d0ab501268459091008600f400984390092200498b80cb211a02d47b5866d015902d625682668093422c05a80d5212210e426184e3000e169c01e80fb1dae041402484e71ed612243368f210e66119c40985df019e158207dc0131665035684884390986010c1f6815f211a032c40080d503263b5a06ac0070b4e041402481bb09cd032e84884391d2102d684590910872130c02180070b4e004c05a83ed090e42346e98f6b020203ea05ac51b2116424421c84c3000e169c01e855b101e204493d8801217e423494f84db088e3aec2448f6b0202139a024c0430c1e423c00982672122001c2d3810508a60122021c043034d014e22090908093122425680b509cd010e5b58043211206f400381cd205e012401e81df00a616d484982e10eb24a0c958856b08fe4232029c12303be00f45c7908f1dae00f4396866d08a64242021d0910086012639d90028087001c02487e90086422a024c03d02b9010e86690fb211e16d48494007807a004c003843102f60614844804300a606f4097848909523dac02481511dae03548459003019602ac39e8739256a1c0417090930efa40ba065c00702f600f42188053037a04bc244804309523dac0c290890092054476b908b2122004c06a900301963dcc3f4815d839a46c408d41518cda03f46c7412f82f604bc0214053808605ec00980530952099a029c01300a602b65998ed680a73dac029812b205e001c218803d0cda1cb4950812902b9014e0bd804309aa001c056899108623dac01e866d0e5e4bf4009904d09fe12244a28ee70556127483e93d10c69010e02180531ed501660948fc68087004c02180d5030a001c76b9089211a0f94218803d01fa1254916405383aa0164056918b008742340bd8007086200f4801804308be422c76b8041217e3dac3f491b105c240bc0f58004808742340c29089000e10c4848804300b2014c02f8f6b1dae2de49114043a00642340038431007a010c84590bf0fd246c4170902f039a00f40038431211642fc3f491b105c240bc05681930e09010e801908d030a42240038431015a00f476b80430356074c39692a105c205420e9ced7007a020c33689cf16f232547b541ab830a422401e81bd06e2069e0ea8f6a830b05ec0038431007a116c76b908b030a400c0d3908d008242fc7b587e90c1e46c40e9811a834f3b5c8459091035604ba0c2c0ad03b505ee056817b211201840d39003211e05ec84480072116078422e81851dad078631c800683b701840d3c129034d06ee2488f6a836349ec9508427002a4c520d3c18702c505ee5b58013000e0fdc0d39003211e00f40bd8ed6834f035423141a5843e19e20cec0130912125c1338f6a83330cec424871c800f001c0cc908921223b5c0c4c44d016105467a6902e800f062484580ad007a42440d38ed7088205440d291b10356423c2618105000e4e4c39b866d1f9e3daa003c4890312422c03080ad007a42fc213908d000e38e4255864900fe3dac2e7872f033a4bf481780ab05c206f48c59002835700f425884a51ed6019c8464151a11602b401e8f2107da054484641a780c2004c0454189a11602b401e81290256473c801902f05c246c48488189034b1ccc01e84411e2219b484784b11ed5067609581cd069105ee7c3872d254205ea0ccc01308a902b6845873b015a423c3699003030a06268da8ed6830b00f478891b102f70b84136902e82bb0b8480140ad815a3692097c01302b902b60568013025e057626a84fe825f04bc22d8ed7015a422c848908d007a054603382691ed504ee9b4855e825f13e4056c0ad2115046e170902e815b424401e8da50962103c2528f6b211a46d476b8067888201061f384c9242e19b201ec04100ce423c05685b5212642440bb83a9211200f422f9095211643ec3f287dd16d6310c7e08f8b209902b60568b6b1f8103ae0b0815d025e14ba056c177027a42440bd90032326004c0f69057015a07cc0ed40ad875602b204dc1090cce4cd2033c09b02ee281c03340ad9dae03ac7e084bb00b24712033c09b01d63f0491a805903aa09a476b806702ee004c08d81ed10da462c2b4821c80cf026c0098e0d015a019c7e040ad82ee09a40ea9235096a02b427d411b89763b5a07dc49122f103be18284dd054903ae0338ed68137026c8448177002609ac020ced70082424206dc07b016102ce0808ecb015502b60f684ba813f) (q (ReplayFast.packedGroup 6 0x8ac6ef907a80a3004c04e85c9001a014202cc0051f82047c006908d07ce132401e80130fca1fa49d991b108ea08941709333212640bc843809d0b9201466ef88f6809b400c845800d211a00147e0803d1dae00fc0268059217d013676b8053211500060028fc120060034846908b099200f42448001211212547b580511dae24040268d7b00b31fa49c991b10e6e0b6c1e84051800a3f0408f800d211a132401e805102120df40de902f2122077c21a8d2f03621d32000d0030002423c244908b002601647b5805d1dae116c27e854280bb0034846803d00ce424202cd0030002423c006908d211613240028fc1007a383430781cf205e077c02c907d243a3b5c01f81032122110403f81b10e590166307805d0966369a000c489000a3f0408f800d211a422c1f3806d013200f4009849109163dac844805d0c0646341be81bd205e077c02c810720fa0b1c169909120f64134000822b1ad501660ef80051f82047c845800d211a01643ac92b525061dbc0d482e90ad6424c0f885f309be425c17882f720fa0b1c83d405983be00147e0803d07a1012621c90908087027400982e901f2136484b82fd05ee0194843400d80c23dac0248051212200147e080132116003405e8489095212b4847806b2111003603b90932122422c0028fc100e640bc09080611ed600f40de8043001a4222024c077212601cc81780611ed642442348ed700b201e4081908f20fa12a419b908b088201f40de804880fb00147e0803d0c1e033c8448523027643ea03bc4db00c23dac84880051f823aec84492531cd6422c847848900d701ac3c6407380ee424c03981bd00f901ce039908f212201847b580772126136c75d9089000a3f0401e80892006047c697874d24f64334845408980ee424c0308f6b039e42c203bc0611ed6073c03b80611ed611a4039908f00f242440028fc1021212b484485350a462a7203bc0611ed611a4039908f00f242442d484c5000a3f040de8109091212b4844804d0a46111403b84e710021f7c202407780e6423c84880611ed606f42348079021212b48448445000a3f040268489266a16a4262819b007a0314061810720fa01dc1638c95200641ec826822b0c0a14342a240799dae041402c407380c23dac0e7848080c342440028fc100f23b5c07e8073205e06fc1518061001101ce03c8ed7007a424484584410cda1cbc3ee80051f8201cc23f908907c60f1a039c46900f201cc8498ed72122422c22084db01fa423c00481bd216246bc050900280f342448458089211211fc847843900f102268459091013e015c80180051f8210d40528079121a424a02bd091000a3f0401e8013031a022402b90890a6a27d204fd08b212200147e0803d086201e4271847f08be422484a85230152400c0c680ad212643ec3f292551dda027a056c18d0e3e1b5429a801b141502a684583e3000a3f0401e8e0b014a02a47b980d707a21d643ee83c68153148c02287e50fd21f7440983ff0ab6160424d91f2814b189c8d990fa80f3422c84880051f8200f48478009020206f40df902f00ee400c050877d212616a403c40a1807a169c03c909300fb37c401a91a680f3130c380846a80ef42c48cf8e2d232501ce76b80fd00b3424484680051f823b5c01f803d00b23b548474059a1223b5c00984d500b213fc26a80051f8200fc01e80131c1a122425484a5094e3dac844844d00fe0544396872f037a06fc3e292a125fa40bc313844f1e46400c17483bd07aa0f146de907d210e0db403981e9075a1bf484b4059a1223b5c02c84f5094a062484440598b4e42440028fc11dae00fc01e805900fa1ccc409847f1cf2422202cced7002601e406689cf16f20cdc8458f6b00ee016481740798b4e42440028fc1007e00f4844844d0a46497a00ad35900fd002601e8015014a018c0548ed7001241f403c89cf11160aac0564079802a177c05240098152128c05480a105563b5c00a80a500c600147e08079024240bc04e811f2006002408e908f0202011401e801302a219b42448491262e42341f68649088e08e4849907b098a03bc6d19097210e07a420f40a9802a02940318079000a02a47e040a5800a3f0400a80a500ae01e4054c11f133a400a052c0a501433b5c01e84a310e901e600a80051f82011401e807907da02840548ed702a219b443a84890e5e49540a7851b014a018c21185df08cd02b6157938920f5029615580a300260294199849c8153423c00a909100f202840028fc1008a00f40548489015a053c3aa881523da424c2d4855a815b423c03c801507da02a424480570a36108c22e80ad212a423c84584c3002a424403c80a1020200f427688011022006c2b040ad891242442d48447212502a6847908b0986005403c80a1000a3f0402280b280f3424400a908f000a3f04022803d0026423424880791dae02a4218898a815300147e08045211e42346e7908a80f3114c0a84015a11e422400a8445212100568479089007a00147e090910a161cf43a881010a4634bc00a8078814b3b5c826803d20fa2f9458240a188620fb400980a1014a17ec84740a589c610c40028ecd094502862188013094a262c2514077899e13542d380a1000a3f0401e8013014601140f5844f21220ba403b80c703d2079c8439003061217d4098907b20fa0abc05280a9037a) (ReplayFast.packedGroup 6 0x5841d180a726c62bda039cb1d15b200ee054813d00e50096054813d015a005400680a9027a01c45888025160200ec0b04025801a28dc054813d00e22c442c187ad0eee072c051801500fa02ac012802102b204944de859900ed02ae3d680cf163a01c4588882f01a202c458584d31d7e2c7a03ec0a9027a003451b80711622160c3d68777039620bc02f802515ee01f424c85af1616163c58f407d95ee47641428b0a804b4a9c266401581562c7a006cb1f0db201c40128241015204f4006862100f90036012800d15ca2c648a8865b163e1b640388391048202a409e91e90e62214c437883306722c7441f913f23b24e041a88015162d00360068ad88077420475a8b1c801b030c1b680a9027a00343d2913f00e22c440598b1e804b02a409e8071162200ec5728ad9004a26f400687a50f5e4c34434915d163a1dac5768395016a2c0405780c3874e2c7a057c0a9027a26f43b58aed16321c2c057833d1a022b3c6d291a522921d743e440b5804a26f40388b1100762b9419e81d9161500960388b11015204f401d81571602420458e85d715b22b9436f800d0f4a1e9c98687cf1d6a2bb41ce802522660ff41df82b1159d02be0388b110a9615540578b00807702a409e8071162200ec5768b1f15b21c741d087a5227e02ce7158b0a815f1ee4058403b80e200ec1c886e102ce2c7458f80b3076a02bc70940b380e200ec370839102ce2c740548b1102ae26f41bc80af90be1e9c054813d015902a671280a9163a004456c80a9163a01c45888b010c1228dc1058829137902a600280a8815b1c7456c40a9963e02a475a80ab95da01c45888b0b0b1e41ac56c40a9816226f4580814700e22c442a38b1f0baa2c2a038cb1f00e22bb456c86b30742019c51b84731602389425f813d0e45014e3848052814b36b416e40a1882a1912047c57b011d027e2e58744813b1174356409b8b0e0912047c6530d8d022609e92c880cf2c7c0388aed15b2019c10689bc80e3084c0388219137901c603b807102ee058435c80838a22109203fc3fb016101f61fe8ad880f3160c15b82b91c7d01de51b8b1d02862b64039c01b029901c656c8e251602088c38e87ad10162c2c44d854f00db0014058406780da019c588406d874201b45808e25027a4452036cb0b02ee15e403584a1163901ae1de8f8280cf41ac2c78b0a80631b842e5865b1b0a011c018859e80cb083c047406184aa365a007c6eb001d016e2df807080b3100458f40578d8618f2029c70b0b5501466b1839f192d013671180ce800b18c4002404980be4b02023ccfd0bc901162f882570d2e0bca021c6b11c3101062c38148807f0864008403d84c2000200ac24b2475004e6fe8d48801b12bc1a640098f4e1f3c4824005a34a46ec35c870b001200148e44009a37646943788009001a3bcc3a985e4801b46ec8d286f1001206440068055250e03840ba400d8bd6179420c826b01ba19ba004d1a50dd61bc435c870b237647942328467082200242a1818f036d002623284190822119c26b84ff01ba1d84203866f0a6e08f42f240079dbe1bdc792400582e60d82000c00d211a00147e0803d211613240008007037a0024009818d075242248488f730fca4954697811d0905004e8458ed700a600147e0803f0012001c006908d21160f9c0368099007a383402090bf05aa3dac9c981cf0e6e40bc0418cc70242040c38a907d049a369c826805b096500260048001211610c402b84a28013001c0de80091ed6423c0008015020a004a00ac00d211a422c85f93930e6e001c0de80091ed600040028fc1007a331c009c7431dad001e000908b001a42340028fc1007a010c847800723263b5c251803f020a0052003c043211e00040f6908b001a42340098e0d0b4e001c0c6809b1ed6040424893430862015a003c043211e0034846908b09923b5c251800680870004845800d211a00147e0803d0086169c2da9091212601140c68ed700ce11047b590bf0c1e1fa484488131ced0116006908d000a3f0401e81f31c4a40bc2b583ba80870004006908d21160f9c0028fc1007a004c8c98ed7007e424403384411ed642fc16a860f0fd21f7484488130f1a148c244855f25c2033a003c00d211a00147e0803d007e0414003807f21121cdc40184e7091212443018f6a8003013400080051f82400c08f800d211a422c1f384c900da026402c90bf00a21d649d992fd0df211d402390930ad640bc02181bd039e3dac02280ab01fe02bc38a907d0556089c148894920f5010e0f581e7000a3f0408f800d211a132404c803d24d242440528439087e422484790951b72183c021907d03163daa023d08b001a42341f384c92006000402c842f008e17b43394047a116003484683e70992400c0008059085e01443ac93b308ea16fc37c875f046642fc218804d000a3f0408f806d0132004c705909711ee19942fb86370cc20a54826804b0e2a08b40238325205d011e036800d211a02640028fc1023e0f9c0258715044e07c4218801300ba421c0f2804700c235fc024908e80c300147e0804b25fa06f40e78f6b049e02ba023c3bd075a0db464d9269003e011a02ec38119c10146006908d2116400c0008059217e10c41f384c9009a00147e0811f00da026401e8013044a0b849999093205e421c14a904d0096014423a87f10e2e)))) (q (q (ReplayFast.packedGroup 6 0x196c3318895014214cc16640eb9c62105403e8417043203aa05cc01f1a7a2f9c553801b06761c9c05c8d0481f3111405840a78dc2029c01540f7865e0e1206ac54d01a903860708b3681eb4d5c0c1409791a6025c1568f768027004c2a4868681d303bc12880e881e71b748df40ef8caa088497440ed934a19ea04ad1e90d1e3852003c095000d03a6522804116c5038632a8c5881bb003c3f040d7859219fc344930681ab154c6874003800635aa069c0031ad103460018716819b43742ef9068819743843c590ea804336b401040c78a2a1a0429840bf87b2326205ec0c50f4902e60a58144808b011448540a78722482204cc1470731025e46983110566417a04ac09504fa0a2485240958c76434a049c3f50c35024621c80b0810f10d4058405d8e4a033a00ac54f0161000e00180151626029a01dc3cb0ada03d200ac85f0f4e1dcc0018913002a23bc865803a802b000c04a809325de1c74125813d019e005c16c88c503922572001c0c71286005400188ee802b0174063801480bb094418d8093012e0afc38987d326bd000e4cc808700ba26143848003019a02f202ec08712fe196c4cc87090122211c3e180c71c020172048c98f1332026404b900d0ef62622043c0870b06266404a8099012602444bb8de50ee215148f185070ae6258c2c5936c8123025404c8de50ee2478c70e896a810f000c462405d812a025c49983751285000e4cc80c700060172033c1472591017604a809912fe250c4d0896b1c3a163c40f88851bce244a001c003072e017438480bf01ad017604c8093012e1b84470805d1b2a03746ce405d91c2336c37080b900ce0174154808701ee39aa033c8e1247e026404b8dc51c523b040698e2e8007024c04b800311c24d4c9a78d948007031c38480670196024416180e9041a16ec1ae82110006086c1678429080647b4223852f24cd000e10887090b76000c29a80d480070264049918d23da000c7c9852101a20382074c0910196019c38484f709e6080c10685b501e603bc29a80e901d903be04882c30196254c2c286f501dd03ce10d82cf1cd610a2048c06712de03cc279809124121c2404a8093012e16d433e81d10bde3d7c7aa8429061218a47ab83411ec103ce904839113121c2404a8093012e16ec1ae82110cfa07447aa830111b63d847a985f91eb1032e32c870900ce083404992090ece19f40eb88a50ba6000c0a3895c80cf1c2403392090586479433585db1b4a0352033c20d072222940338147019624942a78ddb1255019e1c88095012e03cc4738067124d03ce1c881d71c49019e80d825100cd03be90482c30e1219ac070c9510af6255206ed26d0569035e904904b058603564ae858512a503360dc88e08197388474140c7803e2662044c0891c49030e2fc8442815b389494f800b26c636949ba80ad0b6e22fa056c6e10e3502962888531015a1b4c8f891b5017e02941b4801114460ecc5df873b0add0296288852f081a02b40c08d470a22030c0aa813d017e031c2ff81c70fc2033c01380a4818f1aec288800b15f2056c0aa80ad030200e436980bf06c502b6288815500162be40ad91f1018e18fc056932f1baa347a063c5110a49030e8f885110d261b842a88087265e0ecc18f853f042626aa05fd1f10f4502f600588be817735141308bf0816b0d9c87840a58a260292056c0390c82419a052d34b23d1019634384a10f99009e72a8017267100869198dc105bd007e01280650a56007c01380208147269c0a1814714a1009e368835f027a38941504021803e1b441af802704ea386c138830d1b5a09cc6e08021006600dc22582d101c603cc07b8175085a150c7128d470146029413285f1015a19448e583fd1641028e05d80bd001611f2013c01f0da20f5c01340778a322d62013c6d106be1ae403b85c70eb61c2c36680270146177435c86d106be1164056c3d322d1028e03b80270bbe02c408c83448107114c058407b888202c203bc08302c1007e00f80658e161c4200fc01f0da20d7c032852b0f4602c45fc8a1b1a2e33bc2a783fb0676051c2c2930880cb1c2c1ca80650d3a19aa00fc52b0da20d7c35c80cd014601dc0328425003d01961ca870b016a19aa00fc2130da217b435c80cb04860d7c1e483d70402083c03280c700f605d41a3801f19e202fc013849f0e4205fc746407b8d72150203bc52b019a028c2f686d106be1c2c35c87a3072a1a7435085190cd6030c06a83c907ae084c4c085031936019406b8077222609c203bc0c7041202b418e80b100f601dc7618edf1e3e3c7414c8eb881af17b435c812d02c617140108271054e0c8406340d58a321b441af820102e90336385833501971a7405a40c789f2031c13089d8818f0fac05840a38da20d7c4e480b101461b441af87a316c9028e03d86d106be1c2c1ca854f028e02cc335821309f21a5405140c586761ad43d892ff06b614140b48540818707f42a840b58da21a4c1af85510792021a059c5c70f9102be3b68669034102b60568eaf1de102b62638178804f009c28e828304fa3eda055c31b16ed02a619d889f0742412413b835481473c7c49f8ff080bf051c249404f8836043c027805f0145029e00d86c0814703ac29a407d809e033a03bc5550a9e343a038cbe5004b01cc00a8eb515b20094567800d146e02a40388b11137a) (q (ReplayFast.packedGroup 6 0x413c02541079d0a012a016c02d011104168bf8066819f033c070910c820702341fe4101882a0e0a07fcbf901f703ac01240f381e603d62da84be81e743c47138f01010643da058c437016103c621e80b081df114405840ed887e02c2075c623016103a622b80b081cb151c058405b8b7e1ac436c805b08da141c42186cb213e493a070c0030afa01e202ec33d0676017206ec4e5016100260048a2280a3002402840d780124d2a06ac0091aad034e0048f9081a300241ac40cf80124c62065c0091089031e00481c48173002422440a380122efa050c009143d02360049338811700244cd40898012325a040c009179d01f60048cf880f3002455e406d8012353a034c0091ac5019e0048c5c80bb00245ce404b80123482022c0091ca901068f1913f1232214201dc14722fd009e0048026806300246ae401b8012301200cc0091709004e1308c068023163c687400d96fa0c6c647400980fa002400680110cb6004c12585d70036035c9b5829f17b60ddc00b80448027070c0184011801a002400880310496175c00d806d01ad00462e5803b00b9003600485d70036004c6a38019001a1e0c287400d80221224004801b0019006600884890026002400d80250082003600b800d01e2217c3d380188083006c078886510ba20e43d8804b16fe010459685a5170d012e6a392210bae006c0258c5912162e248138bfe8097175c025401180260024008404b8caa143a020cb3908c22c82008c01b01e2217c6a385d70f4e0042009c0090bae006c0098041002e033c125804b26d60a7a020c01b001203c442f87a70082175c03380cf04960204025406780360024078885f0f4e01042448019803600642a480668027002400d802501e2217c3d3802b0bae006c0348831002603a403640698f4e1b64044404b8036035a020c01b01e2219441c80250b622f6c0258d1a801b2f6c00d80f110ca20e433985b1008205dc42e87b110be1e9c91080250096003454d8d150d1a17042e192ef04a604fc13080d2809701a468b40418036009435e816106ce3f6417a89b3033e11840514011819e092c07a8830801305c40259363001200445c4804b004a01e4020885f0f4e20c4044c6890db63ffc5c14041803603c43628eab008101e600d807910be1b0435781dc80f31b945c48abf25f6348a008c04b01ba0042025c0cf049600240018b4f0022084c3df8cfb0012158c00d82c880130044045817100364dbc42f87a70db2009400480892216038466180791866012c0a58a46811305c400186e700364dbc42f87a70af203cc0444009811605c435586d900361b841c6870d13ee242c2f380eb0011022e32d801105d6004406e80cf049605c400d936f10be1e9c36c80f5019e092c14982c8811329a403c8a9c81030d0c1a8407d8da6002203cd357049601f2036c01301d901ae68c82611605019e3098aae80cb1b6429e94210afd013e02782bd1c7d013e37382bb03961dd43bb91d90faa0d4403c83c2809b052c62b403f82d6118c0584037819602c2004c031009e02340048031009e1fd402a801104ba0e4c45680c6801300fc018804f00aa013412580b1006e0964004808b01ca0454a2791d3063227dc06b403f807e00c4046804f80ca0134018804f19e236942108890809f1af403283670022013c02680310162028427c80670bbe0d3a033c4f9003602c478090f108a6019a027c065009a013a032d363248a0192033c0310496006c362885f0f4e269489a858d06ca0a7c4854065806236942ef803f003613e40588f0121e2114c87b404d814a4d8c4fb801b16261b04430872b179a0a140014031819e00c4032804d0d2239f41c44065819e00c400b801b016205c42eb802b01aa351c008890904160192025c68710610106058854d1a4500c6067803109d215643484019a4421afc432883910be49345a78041156e296455a8abf11820cec9b5814d0b7e098c330842b21fe012c0a080810bfa159c11485090a0e034448480190f2619549b9864e808b479c52c4031819e02c4018854d0d7a196493a83f700361b1442f880706f6000a018c02517b602c400d80cf00621b6c00886af0d82217c3d3806701aa0374077804480cf006c06786af0d82219c417885f0f4e004469190cb16ca037468785ad000500c668d801b0a9a010455b400d97b22bfc68a85b10dfd002631280248007000c00f80308007320c05c800323e200c40368be71a7e00241d0833b017210c46828547001a2ff45b7801701fe337a004cd290006083405c400397ce000c0448d3e80073414001800904a22b5c50980671a7d002650981471a7e0d440048be68007000c0358030800734fc0018b27011203ea001cd3f01722f9c052800281ff4e6c2c0855c81fb2ff401240038bae0e8407e80ff140639bc36c87a710621c740a092ef0096092c328889d07421acc19d803120d606b41e0859304621f443da8c190006142438c85c12476284207fd2c9028e341207ec3a11a1e283c3d488d681f72c9c5ae80671389039e128831b0582457a018cd3d002234f469f801b26de217c3d381af1a7a34fc05c800d003634dc00b8cdf019e092c4558c4726de219441c80fb1a62196c37087f91a5225b40738031016103ee2308be6806318b401840b99a7e2f9c55380b919064b2409e814b1c4a3412050c25b04b2) (ReplayFast.packedGroup 6 0xb404840d7804a033e0098000816b33cc67d866119dd01f603e80b4814f044c3fa897301e902466a880e51a45021e03283a117e1020e87c80f921c501fe03f80dd1a1d01ee616804880ef01dc77d818921b501de043807b1df1018e01f8eff01e2439a029c139026e1a9a01fc08301223bea019c27f000e014c07280ce805f2f246a8402980660464088810b00a20074378803f005e34b401484b88067018c0408119022200fc2ef87610066044408b80e304e61d0403840638102038c08c8111007e177c08b821704e601b40384029807e018c2ef85d90052028402580770c9208f439a8458803f007c06b400d803e0032004c0a7001103f63bd8008817f007c05f4059803e0162029c0530011027e04f800881eb007c3a740f3803e1bea077c01f273d03b600f81f681d7007c20940e9803e1022070c01f0dc5037e06f800881ab0ca400440d3862a0022068c01f0a51033e00f8576819b007c7b840cb803e45d2063d1950011030e86480088173482400440b7931a002205ad199001102b600f8862814b1b3400440a38d920022050c6b90011027635b80088133007c63c4095803e31ba049c01f14f5023e00f83b2811b007c1dc4089803e324a042c01f191d0206315800880fb18bc0044079803e2eb2039c01f066101b600f836080d318c40044067803e2cfa032c01f1915017e00f8bb080bb007c64c405b803e305a028d1a5001100160028008809b4794004404980120ca4024404ba3760022024c00906ae43bc872807b1dfa25cc87780ed00f63bf404390dd1efe262c00f90f121ba36e485d859d21e603342ef82b70186000413a809d00b221ac5bf404586ae0022020c0eb1ab100ee0128d23003e2f6c63c83a1015200ec68b8261006d00ee004877b004e343a018c251165900b675b8008804f163c001401f803e0022011c0dd16ed006e0a3809901090066359833b074215d413d81ac80233bfc86f80b121cd002600e80690db2012c00485d7004601b4437801100320e3400d86b30006163c283804106720194018401980ce012c00c80790dbe008c3f540198046006403380090bae005c36f808e8013004410980e10022012c03980670046086401d80088033006400882ab009601f42c2802300d21b64016809300ce00ec013402d8046016a00cc04b00fa161401180690db202b400c4011805a0044070802301a645fc040402d8022034c070802322fe017a008c02d00220122016c04b01460174016808901fa0062016c0890146019c011802d00fa161436f83f0807b09842c8402784160022011c045007a009c03c804b0006008c03381a300a20132011c08d007a008a040c02300cd00f6046800f08ee002c01380d30ca200f42e58eab0d76020418388bf07b63f5a01ec0690016009c06986510ce602e406a801b004a0084130803d1f9206541b34081810201b2047c83323b200646618024811700742eb405f8092019a02dc0e10036034c1fe402380be1b841c788bf0e1e012400580230b6e1b8445f4023800601240088023040e01cc005850700b605cc0da848d0d4a1a6429d405b8dba0124008800b0dc200748cd91cd091a06d469380d5006216fc0698c450035008e0248011003a01cc06581610012008c00a836a80470124008801d00e6032c0b083690012002c011816f03f204cc6d7402386d236c40048049002203840889287004602dc0018045090a00c4326805b1fa901ce37087e10091017e00e804a80930074025804900d200ac001857900be0834004405f828e00c436d8391004e21bc8f4805f221a025489f883d06720fdc12580152702043406a40498036007406980e10142040a01bc33b0d6606b200ece2526c6369401b81050116007436985df0bc201cc024808f01ea0402047c0b5127e0d9c77e80e921dd012608286d301a2084c1b483b3014603cc07790d6806f007401b808b009100de082808b001200743698511014a24a439d893f06ce123c95580d50c6603ec01b80f3018d022e00e810502a63694206808f011619d2047c105003a47c49b1824b027a0284067401d8da6041428f8105003a038409e80450142023a063c4f901a2042200ec105004e00740838817027a031a084d01521de05f48da8efc820f084c08286d30e7647c400e800907660da4051893f0add0076052802b020e084c00e4107820a01cc6d285db0da647c423c80d506ce03ec07941058f46144471286b9030e150206bcc6f0ca6324a063c0d70209023e1fe801a80e71b8403987f9011d02b600d80c9004901ce044809300d2006c1d0833b17fa01ca049c0110031023e008802a81030394025405b88da0202008c6e100220924001801100621b6c00b80270722016c03e857b0dd21f5c0348089015a041c37e83c080b7196c03e857b08da1b6c142887110de476440f883d0c8e192c345868d051e451c1a5819b04960e1c9b8816c8023000c0528213002e009c02d808f07f200c406a80c70021023e35d80d5018e19cc084405b802e043c33b80170426043c068805b01aa00c404983f7011d024e06884f9006201f4025846d00fe443c04982051cd5043e02d83f901a9042627c80d10bda18cc07d913080b717b406382130062005c013801180fa01a4236805b00224ca2049c46d0a4e443c73584dd0125023e03e846d011e1fdc8f1806900da))) (q (ReplayFast.packedGroup 6 0x1b640458001010200245fc801b0022206c967808480370024000808117f2004c000808100120214003c007002f11cc55a4013800202040048d588017002c19a401180163822007c01d1a2d002600e800f00260e5c0048099004a17b4002865b002e008403c8261015e037c00884f9003e0192009c0250026002400d86d9000200fc130801d0132024c04490330b7e02f200dc00900b9004e03c8009801e00940098009157e002c0078397004a001432d85ed0042006c13080af117d007e07290a08037003c0128013180e0026005800500120e5c00b801b011e018445f401b8016196c7004009800218740048a588033005400c4013804a003c32d80130036301c01b806901ee2e6a00dc00b1c01004e00e8001007e00ec0a58261206606643d28d5f169e16fc062400f804a003c00980930036000430e877f0026003c52c4013803a006c128803b02960d443d387cf000a4d7c00e801b0076007c009805e803f09440a583510f5620e4000861d0d6200dc03c833b04c220d414686010d1602c404d401b80ce2cb4000861d0bda0024038401981b6006a007c00f004a301c009c0010c3a17b4038400f804a00640098059002600c401b80190086004c0078023003e2cb2011c00b0b0a2f347048784803f002c36c87851c120e445e6892f0996039c8ec9122803301e4009c0370676098480e80010c3a004c41a85bf0111004e01b833b04c24074033400f803a00dc04c802500c60cec1d0803c801701140004009806e09841d091d70b22220c34683b0800f007401d400180020074012801300e6002c026800f00121944003890e8013007402685d70012004c125852d005d002e00e80130cb201cc012803b009a003c003c23b0b2e33c40508051000a1bac00580e5000e04d40618dac801f00240128013049600bc0438065015635b2004c01d005e1b6403c8bdb165a002452c814b0b0e013c03640098026003c32c824b00f200bc59680290e0e00245cd400f803a004c1258079005e2cb4014870717362f6c01286d9125e2f3419f8d790b0a29643d7839106960ce40734001805e000400c8bcd001e2fe45ff85570005006600080230032031c34980de803300742eb8013049600bc36c92ef0f5e1ba400c801e80470074000803b10ae0064049814b0026092c00c802f0db2007c88640198026092c2ba802e801f196c0694001803a005c01d865d00261b0c125800100f2024c19d92ef0296161c3d2913f0f62003c06180fd1d560fdc03280e52611003e00e80790026096c6c28025005e0214138803704c216948a2805b07360e3c31f86731e9a3f22000c01d002e003c6c2803b0cba0094009824b005e00b402a80010aea37d41388a591736052c1c78ead017202b2009c0230026006401580848033006400e8027002600bc5ff80ff17f201bc5ed83230d620a7c5e685850ba1006601780250032004a013c013004e007401786d9004a01e4015808501fa027c2eb80348057001407d4027805e0e840098023000a03fa011d2630de20142009c04d003a004c2eb80250066008c03c802700562cb4289806917f9009e5ff802f013e005c5fc806f053e1ac4013857e8047007401285d7005e1b640118035013e3614042867304e2098401b90a6806b03ac0648066804700cc0128023005d00ce012802f010e2fc4032833b17fa2ddc04f832701761642009c025002600b405680e10092187a017cb4f009a00940168041000a01d46c2802d04e2301c017800f014201d4603802d1b0a004c138802f002e196c05286f301d2015c0608032805f00746a8802f09f244b485180e500d500ce00e807520a6092c32d8047180e02943798d85002600b413885d7004a4bbc3d786e900ee00d4029804b015a038401c863f006501de00e865b014a1bcc0748d5100ae00bc27c912d01ca0702025c29500961d8203ac01d180e009402685d7170e2e240644041800a0102038c05d1ab21dfc5c3406980d21e145ad401b8b0e006a036c04d17e10046008806480d302fc03c4063803a2f6a02cc31b165900de01b866117fd00de330802504c202241d0803680031d4c0004055909e0002025c191000101260cb8000808b1654000403f81460002016c081005900e60f7808c805b027405286f101a500a618d8024802701b4000401181ba0252006c00d0049002e14a8597243e33c402a80290071000605b86f10de6002c0008045004100060059233009600b403980d50026000407280490022025c5bb401192e6004401f807a809301d42ef80768003002c0399233000234749518b488003019c0168b77000200945968023804e02a2009c01d16ca007404c800b04be012c30e802505162f6a005c0d50026002c008c0770021002e009800b016e1bc44b9802301b208da011c01d005a02dc378804b024e012402c80dd004601fc0328025063642e202cc045005a02dc378804b024e01244b987650ce602d4041401380961de4025800b0bbe01c2005c0b7005a0354076804900c603cc0534001804a0164034807d01de03cc03980b700161bc4048800100263562048c6711d9101a6022802d00b203b402480910196018c6ac80cd09d501660228d590096009406780d7061e0164034802d01c501666d6827500b21cfc05b40e3a18242f40718d5081af09cc06b40e3803a03942d84091803a) (q (ReplayFast.packedGroup 2 0x1e00080810012286c00180010102009400480db001e005400c8ab50166171c06f800d00e63bc2001c001010200245fc801b0022023c00080810012034400980011cb602040048085000202040048003001a002c003401b80020204004800f01ca3512001c0010102009455280a90006163c19340118026) (ReplayFast.packedGroup 0 0x1400480010102000c0038085001e35645fc820d002d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37286 : (runProg 6 (evenMask 217) (s37286,get4 s37286 0) p37286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h80 h84 h90 h91 h99 h107 h108 h109 h110 h114 h117 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s37286 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,(R Z7211 u108 108),(R u1 Z3 1)⟩,⟨(R u80 Z787 80),(R (R Z4856 u56 56) u120 120),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1735 u50 50),(R (R Z5504 u91 91) u117 117),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2638,Z6384,Z2638,Z2638⟩⟩,⟨⟨Z164,Z3882,(R Z7581 u99 99),Z164⟩,⟨Z980,Z4991,Z980,Z980⟩,⟨(R Z1920 u117 117),(R (R Z5628 u109 109) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2939 57),Z6680,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4332 u91 91),(R Z7783 u108 108),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2081 u120 120),(R Z5763 u109 109),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3233 u64 64),(R Z6846 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),Z4665,(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨Z1487,(R Z5308 u117 117),Z1487,Z1487⟩,⟨(R u62 Z2362 62),(R Z6016 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3498,(R (R Z6997 u28 28) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3752,(R Z7279 u108 108),(R u65 Z22 65)⟩,⟨(R u80 Z808 80),(R (R Z4900 u117 117) u127 127),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u114 Z1758 114),Z5525,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2675,(R Z6456 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4030,(R Z7623 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,(R Z5020 u127 127),Z1070,Z1070⟩,⟨Z1949,Z5656,Z1949,Z1949⟩,⟨(R u121 Z2961 121),Z6739,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4370,(R (R Z7828 u99 99) u108 108),(R u1 Z392 1)⟩,⟨Z1203,(R Z5208 u91 91),Z1203,Z1203⟩,⟨Z2149,(R (R Z5786 u56 56) u120 120),Z2149,Z2149⟩,⟨Z3327,Z6876,Z3327,Z3327⟩⟩,⟨⟨Z606,(R (R (R Z4727 u56 56) u120 120) u127 127),Z606,Z606⟩,⟨Z1560,(R Z5431 u91 91),Z1560,Z1560⟩,⟨(R u107 Z2432 107),(R Z6088 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3547,Z7037,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3803,(R Z7366 u108 108),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),(R Z4929 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,(R Z5559 u109 109),Z1827,Z1827⟩,⟨Z2731,Z6524,Z2731,Z2731⟩⟩,⟨⟨Z298,(R (R Z4109 u56 56) u120 120),(R Z7696 u28 28),Z298⟩,⟨(R Z1098 u30 30),(R Z5056 u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1981 7),Z5700,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6774,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4458 u56 56) u120 120),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5245,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R Z5837 u109 109) u127 127),(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨Z3382,Z6898,Z3382,Z3382⟩⟩,⟨⟨Z659,Z4772,Z659,Z659⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5453 u91 91) u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),Z6172,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3595,(R Z7097 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,Z7513,(R u65 Z70 65)⟩,⟨Z926,Z4967,Z926,Z926⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5586 u127 127),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2836,Z6600,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7746 u28 28),(R u71 Z320 71)⟩,⟨Z1125,(R Z5110 u84 84),Z1125,Z1125⟩,⟨(R Z2024 u99 99),(R Z5730 u109 109),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6816,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z489 u90 90),(R Z4586 u127 127),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5272,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R Z2267 u43 43),(R (R Z5871 u117 117) u127 127),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3430,Z6931,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),Z4816,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,(R (R Z5481 u91 91) u109 109),Z1659,Z1659⟩,⟨(R u114 Z2605 114),(R Z6256 u28 28),(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3641,(R Z7145 u99 99),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3710,Z7227,(R u1 Z9 1)⟩,⟨(R u80 Z795 80),(R (R Z4865 u56 56) u120 120),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1743,(R (R Z5508 u91 91) u127 127),Z1743,Z1743⟩,⟨Z2646,Z6408,Z2646,Z2646⟩⟩,⟨⟨Z189,(R Z3903 u84 84),(R Z7589 u28 28),Z189⟩,⟨Z989,(R (R Z4999 u56 56) u120 120),Z989,Z989⟩,⟨Z1924,(R Z5634 u117 117),Z1924,Z1924⟩,⟨(R u57 Z2944 57),Z6708,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4353 u91 91) u117 117),(R (R Z7799 u99 99) u108 108),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2091 57),(R (R Z5767 u109 109) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3302 126),Z6855,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z574,(R (R Z4699 u56 56) u120 120),Z574,Z574⟩,⟨Z1498,(R Z5312 u127 127),Z1498,Z1498⟩,⟨(R u62 Z2368 62),Z6031,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3505,(R Z7017 u99 99),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3757,Z7309,(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R Z4907 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R Z5531 u127 127),Z1788,Z1788⟩,⟨(R Z2691 u56 56),Z6472,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z268,(R Z4046 u127 127),(R Z7633 u28 28),Z268⟩,⟨(R Z1075 u117 117),(R Z5034 u109 109),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1954,Z5665,Z1954,Z1954⟩,⟨Z3018,(R Z6744 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),(R Z4390 u109 109),(R Z7839 u108 108),(R u65 Z415 65)⟩,⟨(R Z1208 u56 56),(R Z5215 u91 91),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R Z2161 u58 58),(R (R (R Z5820 u56 56) u109 109) u120 120),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3339,Z6885,Z3339,Z3339⟩⟩,⟨⟨Z621,Z4737,Z621,Z621⟩,⟨Z1568,(R Z5438 u91 91),Z1568,Z1568⟩,⟨Z2459,Z6108,Z2459,Z2459⟩,⟨Z3566,(R Z7043 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,Z7489,(R u1 Z42 1)⟩,⟨Z859,(R Z4952 u91 91),Z859,Z859⟩,⟨Z1831,(R Z5564 u109 109),Z1831,Z1831⟩,⟨Z2741,(R Z6548 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z305 7),Z4116,(R Z7713 u99 99),(R u7 Z305 7)⟩,⟨Z1107,(R (R Z5065 u84 84) u109 109),Z1107,Z1107⟩,⟨(R u7 Z1990 7),(R (R Z5705 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3106,Z6795,Z3106,Z3106⟩⟩,⟨⟨(R u26 Z457 26),(R Z4468 u127 127),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R u26 Z1296 26),Z5251,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2254,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2254,Z2254⟩,⟨Z3388,Z6905,Z3388,Z3388⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4781 u56 56) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u80 Z1638 80),(R Z5459 u91 91),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2530 u50 50),(R Z6196 u28 28),(R Z2530 u50 50),(R Z2530 u50 50)⟩,⟨Z3611,Z7106,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,(R Z7526 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,(R (R Z4976 u56 56) u120 120),Z942,Z942⟩,⟨Z1871,Z5601,Z1871,Z1871⟩,⟨Z2840,Z6620,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z325 71),(R Z4224 u109 109),(R (R Z7751 u28 28) u99 99),(R u71 Z325 71)⟩,⟨Z1129,(R Z5117 u84 84),Z1129,Z1129⟩,⟨(R Z2053 u56 56),(R (R Z5735 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6829 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4636 u109 109) u117 117),Z493,Z493⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5285 u109 109),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2308,Z5964,Z2308,Z2308⟩,⟨Z3443,Z6959,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),(R Z4825 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1674 1),(R (R Z5486 u91 91) u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6272,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3647,(R (R Z7154 u99 99) u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3727,(R Z7248 u28 28),(R u1 Z14 1)⟩,⟨(R u80 Z799 80),(R Z4878 u109 109),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u114 Z1750 114),(R Z5513 u109 109),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R Z2660 u99 99),Z6420,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨Z194,Z3976,(R (R Z7593 u28 28) u108 108),Z194⟩,⟨Z1030,(R (R Z5009 u56 56) u120 120),Z1030,Z1030⟩,⟨Z1928,(R Z5646 u127 127),Z1928,Z1928⟩,⟨(R (R u57 Z2948 57) u58 58),Z6720,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z4358 u56 56) u91 91) u120 120),(R Z7808 u108 108),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1175 71),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5772,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3317,(R Z6863 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z580,(R (R (R Z4712 u56 56) u117 117) u120 120),Z580,Z580⟩,⟨(R u126 Z1536 126),(R Z5421 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2405,Z6048,Z2405,Z2405⟩,⟨Z3519,Z7022,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,Z7332,(R u65 Z30 65)⟩,⟨(R u1 Z825 1),(R (R Z4913 u84 84) u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1818,Z5537,Z1818,Z1818⟩,⟨(R u114 Z2706 114),Z6488,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z287,Z4069,(R (R Z7648 u28 28) u108 108),Z287⟩,⟨Z1080,Z5040,Z1080,Z1080⟩,⟨Z1963,(R Z5682 u109 109),Z1963,Z1963⟩,⟨(R u57 Z3029 57),(R Z6754 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4409 u56 56) u120 120),Z7848,(R u65 Z424 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5224,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z5829 u56 56) u109 109) u120 120),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3353,Z6890,Z3353,Z3353⟩⟩,⟨⟨Z631,Z4746,Z631,Z631⟩,⟨(R Z1600 u91 91),(R (R Z5442 u91 91) u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6131 u28 28),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3572,(R Z7058 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R Z7497 u108 108),(R u65 Z62 65)⟩,⟨(R u26 Z875 26),(R Z4956 u91 91),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1835,(R Z5571 u127 127),Z1835,Z1835⟩,⟨Z2772,(R Z6568 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z312 7),(R Z4142 u84 84),(R Z7723 u108 108),(R u7 Z312 7)⟩,⟨Z1113,(R (R Z5072 u84 84) u127 127),Z1113,Z1113⟩,⟨(R u7 Z1996 7),Z5710,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6802 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z467,Z4515,Z467,Z467⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5258,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2258,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2258,Z2258⟩,⟨Z3415,Z6918,Z3415,Z3415⟩⟩,⟨⟨(R u80 Z681 80),(R Z4802 u91 91),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1643,(R (R Z5463 u91 91) u127 127),Z1643,Z1643⟩,⟨(R u121 Z2547 121),Z6216,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3616,(R Z7128 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3874,(R Z7547 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z967 u84 84) u91 91),Z4981,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1888,(R Z5609 u109 109),Z1888,Z1888⟩,⟨(R Z2850 u56 56),(R (R Z6640 u99 99) u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4244 u56 56) u120 120),(R Z7761 u28 28),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R (R Z5134 u84 84) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2058,(R Z5746 u127 127),Z2058,Z2058⟩,⟨(R u126 Z3201 126),(R Z6835 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4643 u109 109),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1469 u30 30),(R Z5290 u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2318,Z5984,Z2318,Z2318⟩,⟨Z3451,(R Z6972 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4837 u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1695 65),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2619,Z6292,Z2619,Z2619⟩,⟨Z3665,(R Z7163 u108 108),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R Z7261 u108 108),(R u1 Z18 1)⟩,⟨(R u80 Z803 80),(R Z4885 u117 117),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u114 Z1754 114),Z5519,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R Z2664 u99 99),(R Z6436 u108 108),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4010,Z7603,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1047,Z5016,Z1047,Z1047⟩,⟨Z1940,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1940,Z1940⟩,⟨(R u121 Z2957 121),Z6734,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4363 u91 91),(R (R Z7823 u99 99) u108 108),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1187,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1187,Z1187⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5782 u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3322,(R Z6867 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4723 u56 56) u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1547 u90 90),(R (R Z5427 u91 91) u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2423 u43 43),Z6068,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3525,Z7030,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,(R Z7353 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R (R Z4920 u84 84) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1823,(R Z5543 u109 109),Z1823,Z1823⟩,⟨Z2723,(R Z6508 u99 99),Z2723,Z2723⟩⟩,⟨⟨Z293,Z4084,(R Z7689 u28 28),Z293⟩,⟨Z1089,(R Z5052 u117 117),Z1089,Z1089⟩,⟨(R Z1974 u110 110),(R (R Z5690 u56 56) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6760 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4418 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R Z5234 u127 127),Z1235,Z1235⟩,⟨(R u107 Z2234 107),(R (R Z5833 u109 109) u117 117),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3372,(R Z6894 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R Z650 u109 109),(R Z4750 u127 127),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5447 u91 91),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u80 Z2500 80),Z6148,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3579,Z7083,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3840,(R Z7505 u99 99),(R u65 Z66 65)⟩,⟨(R u114 Z897 114),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1856,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1856,Z1856⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6584,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4170 u84 84),(R Z7740 u28 28),(R u7 Z316 7)⟩,⟨Z1118,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z1118,Z1118⟩,⟨(R u71 Z2013 71),(R Z5716 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6809,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z481,Z4564,Z481,Z481⟩,⟨(R Z1364 u28 28),Z5266,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2262,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2262,Z2262⟩,⟨Z3424,(R Z6925 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u80 Z692 80),(R (R (R Z4810 u56 56) u91 91) u120 120),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1650,(R (R Z5469 u91 91) u117 117),Z1650,Z1650⟩,⟨(R u114 Z2596 114),Z6240,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3620,(R Z7136 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z160,Z3878,(R Z7561 u108 108),Z160⟩,⟨Z973,(R Z4987 u117 117),Z973,Z973⟩,⟨Z1897,(R (R Z5614 u56 56) u120 120),Z1897,Z1897⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6660 u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4320 u91 91),(R (R Z7765 u28 28) u108 108),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),(R Z5146 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u120 120),(R (R Z5750 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3229,(R Z6840 u28 28),Z3229,Z3229⟩⟩,⟨⟨Z548,(R (R Z4648 u109 109) u127 127),Z548,Z548⟩,⟨Z1475,Z5296,Z1475,Z1475⟩,⟨(R u62 Z2354 62),Z6000,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3458,(R Z6985 u99 99),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z748 71),(R Z4845 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1717,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1717,Z1717⟩,⟨Z2632,(R Z6364 u28 28),Z2632,Z2632⟩,⟨Z3675,(R Z7184 u108 108),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R Z7217 u28 28),(R u1 Z5 1)⟩,⟨(R u80 Z788 80),(R Z4860 u109 109),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R Z1736 u50 50),(R (R (R Z5505 u91 91) u117 117) u127 127),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2640,Z6392,Z2640,Z2640⟩⟩,⟨⟨Z165,Z3883,(R Z7584 u108 108),Z165⟩,⟨Z982,Z4992,Z982,Z982⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R (R Z5629 u56 56) u109 109) u120 120),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2940 57),Z6688,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4338 u91 91) u109 109),(R Z7787 u108 108),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R (R Z5156 u84 84) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2082 u120 120),(R (R Z5764 u109 109) u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3234 u64 64),(R Z6849 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4667,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1495,(R (R Z5309 u117 117) u127 127),Z1495,Z1495⟩,⟨(R u62 Z2364 62),Z6020,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3500,Z7003,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3753,(R Z7283 u108 108),(R u65 Z23 65)⟩,⟨(R u80 Z809 80),(R (R Z4901 u56 56) u120 120),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1760,Z5527,Z1760,Z1760⟩,⟨Z2676,Z6460,Z2676,Z2676⟩⟩,⟨⟨Z247,(R (R Z4038 u56 56) u120 120),Z7625,Z247⟩,⟨(R Z1072 u117 117),(R Z5029 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1950,(R Z5659 u117 117),Z1950,Z1950⟩,⟨(R u121 Z2962 121),Z6740,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4372,(R Z7830 u99 99),(R u1 Z398 1)⟩,⟨(R Z1205 u56 56),(R Z5210 u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2151,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2151,Z2151⟩,⟨Z3328,Z6877,Z3328,Z3328⟩⟩,⟨⟨Z609,(R (R (R Z4728 u56 56) u120 120) u127 127),Z609,Z609⟩,⟨Z1562,(R Z5432 u91 91),Z1562,Z1562⟩,⟨(R u107 Z2434 107),Z6092,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3550,Z7040,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3805,(R (R Z7379 u99 99) u108 108),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),Z4930,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1828,(R Z5561 u109 109),Z1828,Z1828⟩,⟨Z2735,Z6532,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4110 u56 56) u120 120),(R Z7698 u99 99),(R u7 Z302 7)⟩,⟨(R Z1101 u30 30),(R Z5059 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1984 7),(R Z5701 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6775 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4459 u56 56) u120 120),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u57 Z1248 57),Z5247,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),(R Z5843 u117 117),(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨Z3384,Z6899,Z3384,Z3384⟩⟩,⟨⟨Z661,Z4774,Z661,Z661⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5454 u91 91),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),Z6184,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3596,Z7102,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R Z7515 u99 99),(R u65 Z71 65)⟩,⟨Z935,Z4969,Z935,Z935⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5595 u56 56) u120 120),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2837,(R Z6604 u99 99),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7747 u28 28),(R u71 Z321 71)⟩,⟨Z1126,(R (R Z5111 u84 84) u117 117),Z1126,Z1126⟩,⟨Z2030,(R (R Z5731 u109 109) u127 127),Z2030,Z2030⟩,⟨(R u62 Z3181 62),Z6818,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4587 u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5273 u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2297,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2297,Z2297⟩,⟨Z3433,(R Z6949 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z720 7),(R Z4818 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R (R Z5483 u91 91) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6260,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3642,Z7147,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3713,(R Z7234 u108 108),(R u1 Z10 1)⟩,⟨(R u80 Z796 80),Z4866,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u114 Z1744 114),Z5509,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2648,(R Z6411 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R Z190 u84 84),(R Z3915 u91 91),(R (R Z7590 u28 28) u99 99),(R Z190 u84 84)⟩,⟨(R Z992 u28 28),Z5002,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1925,(R (R Z5635 u56 56) u120 120),Z1925,Z1925⟩,⟨(R u57 Z2945 57),Z6713,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4354 u91 91) u117 117),(R Z7800 u99 99),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2093 57),Z5769,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3303 126),(R Z6856 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z575,(R (R Z4700 u56 56) u120 120),Z575,Z575⟩,⟨Z1499,(R Z5418 u91 91),Z1499,Z1499⟩,⟨Z2401,Z6032,Z2401,Z2401⟩,⟨Z3506,(R (R Z7018 u99 99) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3759,(R Z7313 u99 99),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R Z4908 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1789 u43 43),Z5532,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u114 Z2694 114),Z6476,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z269,(R Z4052 u84 84),(R Z7636 u99 99),Z269⟩,⟨Z1076,(R (R Z5035 u109 109) u127 127),Z1076,Z1076⟩,⟨Z1956,(R Z5668 u117 117),Z1956,Z1956⟩,⟨(R u57 Z3019 57),Z6745,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4391 u109 109),(R Z7843 u108 108),(R u65 Z418 65)⟩,⟨Z1210,(R (R Z5218 u91 91) u117 117),Z1210,Z1210⟩,⟨(R Z2162 u58 58),(R Z5821 u109 109),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3341,Z6887,Z3341,Z3341⟩⟩,⟨⟨Z623,Z4739,Z623,Z623⟩,⟨Z1569,(R (R Z5439 u91 91) u117 117),Z1569,Z1569⟩,⟨(R Z2475 u64 64),Z6120,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3568,Z7044,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,Z7490,(R u1 Z43 1)⟩,⟨Z864,(R Z4953 u91 91),Z864,Z864⟩,⟨Z1832,(R (R Z5565 u109 109) u127 127),Z1832,Z1832⟩,⟨Z2743,(R Z6552 u28 28),Z2743,Z2743⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4131 u84 84) u91 91),(R (R Z7714 u99 99) u108 108),(R u7 Z306 7)⟩,⟨Z1108,(R Z5068 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1992 7),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3115,(R Z6796 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4502 u56 56) u120 120),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5254 u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2255,(R Z5848 u117 117),Z2255,Z2255⟩,⟨Z3390,Z6906,Z3390,Z3390⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4783 u127 127),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1639,(R (R Z5460 u91 91) u117 117),Z1639,Z1639⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6200,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3613,Z7107,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R (R Z7527 u28 28) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,(R Z4978 u127 127),Z943,Z943⟩,⟨Z1876,Z5603,Z1876,Z1876⟩,⟨Z2842,Z6628,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z326 71),Z4228,(R (R Z7752 u28 28) u99 99),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R (R Z5123 u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2054 u56 56),Z5736,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3195 126),Z6830,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z514,(R (R (R Z4639 u56 56) u109 109) u120 120),Z514,Z514⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5287 u109 109),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2310,Z5968,Z2310,Z2310⟩,⟨Z3445,(R Z6961 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4828,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u1 Z1678 1),(R (R (R Z5487 u91 91) u109 109) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R u114 Z2612 114) u122 122),Z6276,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3649,(R Z7155 u99 99),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3729,(R Z7251 u28 28),(R u1 Z15 1)⟩,⟨(R u80 Z800 80),(R (R (R Z4880 u56 56) u109 109) u120 120),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1751,Z5516,Z1751,Z1751⟩,⟨Z2661,(R Z6424 u99 99),Z2661,Z2661⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3978 u84 84),(R Z7594 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,(R Z5011 u127 127),Z1032,Z1032⟩,⟨Z1930,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1930,Z1930⟩,⟨(R u121 Z2954 121),(R Z6724 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4359 u56 56) u91 91) u120 120),(R Z7812 u108 108),(R u71 Z366 71)⟩,⟨Z1177,(R Z5176 u84 84),Z1177,Z1177⟩,⟨(R u121 Z2117 121),(R Z5773 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,(R Z6864 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z583 80),(R Z4716 u117 117),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u126 Z1541 126),(R (R Z5423 u91 91) u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2411,Z6052,Z2411,Z2411⟩,⟨Z3521,(R Z7023 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3773,Z7334,(R u65 Z31 65)⟩,⟨(R u1 Z828 1),(R Z4914 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1819,(R Z5538 u117 117),Z1819,Z1819⟩,⟨(R (R Z2717 u84 84) u120 120),Z6492,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z289,Z4071,(R Z7656 u108 108),Z289⟩,⟨Z1082,(R Z5041 u127 127),Z1082,Z1082⟩,⟨Z1966,(R (R (R Z5684 u56 56) u109 109) u120 120),Z1966,Z1966⟩,⟨(R u57 Z3031 57),Z6755,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4411 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5227 u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5830 u109 109),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3355,(R Z6891 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z646,(R Z4747 u117 117),Z646,Z646⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5443 u91 91),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2488,(R Z6132 u28 28),Z2488,Z2488⟩,⟨Z3574,Z7059,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,Z7499,(R u65 Z63 65)⟩,⟨(R u26 Z878 26),(R (R Z4958 u91 91) u109 109),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1836,(R Z5577 u117 117),Z1836,Z1836⟩,⟨(R u62 Z2780 62),Z6572,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4148 u84 84),(R Z7728 u108 108),(R u7 Z313 7)⟩,⟨Z1114,(R (R Z5088 u84 84) u91 91),Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R Z5713 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3121 u108 108) u122 122),Z6804,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z470,(R (R Z4543 u56 56) u120 120),Z470,Z470⟩,⟨Z1358,Z5261,Z1358,Z1358⟩,⟨Z2259,(R Z5852 u127 127),Z2259,Z2259⟩,⟨Z3417,Z6919,Z3417,Z3417⟩⟩,⟨⟨Z683,(R Z4803 u91 91),Z683,Z683⟩,⟨(R u80 Z1644 80),(R (R Z5465 u91 91) u109 109),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2548 121),(R Z6220 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3617,(R (R Z7130 u28 28) u99 99),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R (R Z7548 u99 99) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4983 u109 109),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1893,Z5610,Z1893,Z1893⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6644 u99 99),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4248,(R Z7762 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2061,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2061,Z2061⟩,⟨(R u126 Z3203 126),Z6837,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4644 u109 109),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1470 u30 30),Z5293,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2319,Z5988,Z2319,Z2319⟩,⟨Z3452,Z6973,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z742 71),Z4838,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R Z5492 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,Z6352,Z2620,Z2620⟩,⟨Z3668,(R Z7167 u108 108),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R Z7273 u99 99),(R u65 Z19 65)⟩,⟨(R u80 Z805 80),(R (R Z4895 u56 56) u120 120),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u114 Z1755 114),(R Z5520 u127 127),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2665 u99 99),Z6440,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4012,(R Z7613 u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,(R Z5017 u117 117),Z1049,Z1049⟩,⟨Z1943,(R Z5652 u127 127),Z1943,Z1943⟩,⟨(R u121 Z2958 121),Z6735,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4364 u91 91),(R Z7824 u99 99),(R u71 Z370 71)⟩,⟨Z1193,(R (R Z5188 u84 84) u117 117),Z1193,Z1193⟩,⟨Z2136,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2136,Z2136⟩,⟨Z3323,(R Z6868 u99 99),Z3323,Z3323⟩⟩,⟨⟨Z599,(R (R Z4724 u56 56) u120 120),Z599,Z599⟩,⟨Z1553,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1553,Z1553⟩,⟨(R Z2424 u43 43),(R Z6076 u99 99),(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3531,(R Z7031 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3799,(R (R Z7358 u28 28) u108 108),Z35⟩,⟨(R u65 Z845 65),Z4924,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1824,Z5544,Z1824,Z1824⟩,⟨Z2725,Z6512,Z2725,Z2725⟩⟩,⟨⟨Z294,(R Z4092 u109 109),(R Z7692 u28 28),Z294⟩,⟨Z1092,(R (R Z5053 u117 117) u127 127),Z1092,Z1092⟩,⟨(R Z1975 u110 110),Z5691,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6767,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z436,Z4430,Z436,Z436⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5237,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R (R Z5834 u109 109) u117 117) u127 127),(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨Z3373,Z6895,Z3373,Z3373⟩⟩,⟨⟨(R Z651 u109 109),(R Z4754 u84 84),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5450 u91 91) u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6152,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3589,Z7084,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,Z7506,(R u65 Z67 65)⟩,⟨(R u114 Z909 114),(R Z4964 u91 91),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1857,(R (R Z5583 u117 117) u127 127),Z1857,Z1857⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z6588 u108 108),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4171 u84 84),(R (R Z7741 u28 28) u99 99),(R u7 Z317 7)⟩,⟨Z1119,(R Z5102 u84 84),Z1119,Z1119⟩,⟨(R u71 Z2018 71),(R Z5725 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6811 u99 99),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z484,(R (R Z4578 u56 56) u120 120),Z484,Z484⟩,⟨(R Z1365 u28 28),(R Z5267 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2264 u43 43),(R Z5868 u127 127),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3425,Z6926,Z3425,Z3425⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4812 u91 91) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u80 Z1651 80),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u114 Z2598 114),Z6244,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3632,Z7139,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z161,Z3879,(R Z7568 u28 28),Z161⟩,⟨Z974,(R (R Z4988 u56 56) u120 120),Z974,Z974⟩,⟨Z1898,Z5615,Z1898,Z1898⟩,⟨(R (R Z2876 u120 120) u127 127),Z6664,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z334,(R Z4322 u91 91),(R Z7768 u28 28),Z334⟩,⟨(R u7 Z1148 7),(R (R Z5149 u84 84) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2078,(R (R (R Z5751 u56 56) u120 120) u127 127),Z2078,Z2078⟩,⟨Z3230,(R (R Z6841 u28 28) u99 99),Z3230,Z3230⟩⟩,⟨⟨Z550,(R Z4660 u117 117),Z550,Z550⟩,⟨Z1476,(R Z5297 u127 127),Z1476,Z1476⟩,⟨(R u62 Z2356 62),(R Z6004 u99 99),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3489,(R Z6988 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4846 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,(R Z5501 u91 91),Z1723,Z1723⟩,⟨Z2633,Z6368,Z2633,Z2633⟩,⟨Z3677,Z7203,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3707,(R Z7220 u99 99),(R u1 Z6 1)⟩,⟨(R u80 Z790 80),Z4863,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R Z1738 u50 50),(R (R (R Z5506 u56 56) u91 91) u120 120),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2643,Z6400,Z2643,Z2643⟩⟩,⟨⟨Z166,Z3885,Z7586,Z166⟩,⟨Z983,(R Z4994 u109 109),Z983,Z983⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5630 u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2941 57),(R Z6700 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4340 u91 91) u109 109),(R Z7791 u108 108),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),(R (R Z5165 u84 84) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,(R (R (R Z5765 u56 56) u109 109) u120 120),Z2083,Z2083⟩,⟨(R Z3235 u64 64),(R Z6852 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4671 u127 127),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1496,(R (R Z5310 u56 56) u120 120),Z1496,Z1496⟩,⟨(R u62 Z2365 62),Z6024,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3501,(R Z7005 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3754,(R Z7287 u108 108),(R u65 Z24 65)⟩,⟨(R u80 Z810 80),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1771,(R (R Z5529 u56 56) u120 120),Z1771,Z1771⟩,⟨Z2686,Z6464,Z2686,Z2686⟩⟩,⟨⟨Z263,(R (R Z4039 u56 56) u120 120),(R Z7628 u108 108),Z263⟩,⟨(R Z1073 u117 117),(R (R Z5032 u109 109) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1951,(R (R Z5660 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u121 Z2963 121),(R Z6741 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4375,(R Z7833 u108 108),(R u1 Z404 1)⟩,⟨(R Z1206 u56 56),(R Z5211 u91 91),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2157 u58 58),(R Z5788 u127 127),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3333,(R Z6879 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z615,(R Z4732 u127 127),Z615,Z615⟩,⟨Z1563,(R Z5433 u91 91),Z1563,Z1563⟩,⟨(R (R Z2451 u109 109) u127 127),Z6100,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3563,Z7041,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3806,(R Z7384 u108 108),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R Z4933 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1829,(R (R Z5562 u109 109) u117 117),Z1829,Z1829⟩,⟨Z2738,(R Z6536 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4111 u56 56) u120 120),(R Z7701 u108 108),(R u7 Z303 7)⟩,⟨Z1103,(R Z5060 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1986 7),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6793,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z453,(R (R Z4460 u56 56) u120 120),Z453,Z453⟩,⟨(R u121 Z1279 121),Z5248,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R (R Z5844 u56 56) u120 120),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3385,Z6900,Z3385,Z3385⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4776 u109 109),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u80 Z1635 80),(R (R Z5456 u91 91) u109 109),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u57 Z2524 57),Z6188,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3606,(R Z7103 u108 108),Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z88,Z3862,(R Z7518 u108 108),Z88⟩,⟨Z938,(R Z4971 u109 109),Z938,Z938⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5597 u127 127),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2838,Z6612,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z322 71),Z4200,(R (R Z7749 u28 28) u99 99),(R u71 Z322 71)⟩,⟨Z1127,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1127,Z1127⟩,⟨Z2041,Z5733,Z2041,Z2041⟩,⟨(R u62 Z3182 62),(R Z6822 u99 99),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4588 u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z5274 u56 56) u120 120),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2299,Z5956,Z2299,Z2299⟩,⟨Z3437,Z6950,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z722 7),Z4821,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R (R (R Z5484 u91 91) u109 109) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6264,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3644,(R Z7148 u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3715,(R Z7241 u99 99),(R u1 Z12 1)⟩,⟨(R u80 Z797 80),(R Z4867 u127 127),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u114 Z1746 114),Z5510,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2652,(R Z6412 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R Z191 u84 84),Z3922,(R Z7591 u28 28),(R Z191 u84 84)⟩,⟨(R Z994 u28 28),Z5005,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1926,(R Z5637 u127 127),Z1926,Z1926⟩,⟨(R u57 Z2946 57),Z6717,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4355 u91 91) u117 117),(R Z7801 u99 99),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2100 57),(R Z5770 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3306 126),Z6858,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 Z577 80),(R Z4707 u127 127),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u126 Z1530 126),(R Z5419 u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2403,Z6036,Z2403,Z2403⟩,⟨Z3512,(R Z7019 u99 99),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,Z7320,(R u65 Z28 65)⟩,⟨(R u1 Z819 1),(R Z4910 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1790 u43 43),(R Z5534 u109 109),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u114 Z2695 114),(R Z6480 u108 108),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z270,(R Z4064 u91 91),(R Z7639 u108 108),Z270⟩,⟨Z1077,(R Z5038 u117 117),Z1077,Z1077⟩,⟨Z1957,(R (R Z5669 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u57 Z3020 57),Z6746,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4392 u109 109),(R Z7844 u108 108),(R u65 Z421 65)⟩,⟨Z1222,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1222,Z1222⟩,⟨Z2171,(R (R Z5822 u109 109) u127 127),Z2171,Z2171⟩,⟨Z3351,Z6888,Z3351,Z3351⟩⟩,⟨⟨Z625,Z4741,Z625,Z625⟩,⟨Z1577,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1577,Z1577⟩,⟨(R (R Z2477 u16 16) u64 64),Z6124,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3569,(R Z7049 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R Z7491 u28 28),(R u1 Z44 1)⟩,⟨(R u26 Z866 26),(R Z4954 u91 91),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1833,(R (R Z5569 u56 56) u120 120),Z1833,Z1833⟩,⟨Z2744,(R (R Z6556 u28 28) u108 108),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4132 u84 84) u91 91),(R Z7716 u99 99),(R u7 Z308 7)⟩,⟨Z1110,(R (R Z5069 u84 84) u117 117),Z1110,Z1110⟩,⟨(R u7 Z1993 7),(R Z5707 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6799 u99 99),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u26 Z460 26),Z4506,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5255 u56 56) u120 120),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2256,(R (R Z5849 u117 117) u127 127),Z2256,Z2256⟩,⟨Z3412,(R Z6910 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R u80 Z679 80),(R Z4799 u91 91),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1640 80),(R (R (R Z5461 u56 56) u91 91) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z6208 u99 99),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3614,(R Z7124 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R Z7529 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z964 u84 84) u91 91),Z4979,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1879,(R Z5604 u117 117),Z1879,Z1879⟩,⟨(R Z2848 u56 56),(R Z6632 u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4241 u56 56) u120 120),(R (R Z7755 u28 28) u108 108),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2055 u56 56),(R Z5737 u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3197 126),(R Z6832 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z4640 u56 56) u109 109) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1447,(R (R Z5288 u109 109) u117 117),Z1447,Z1447⟩,⟨Z2313,Z5976,Z2313,Z2313⟩,⟨Z3446,(R Z6964 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4830 u109 109),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1692 65),(R Z5489 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R Z6280 u108 108),Z2613,Z2613⟩,⟨Z3651,Z7158,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3732,(R Z7252 u28 28),(R u1 Z16 1)⟩,⟨(R u80 Z801 80),(R Z4881 u109 109),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u114 Z1752 114),(R Z5517 u117 117),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R Z2662 u99 99),Z6428,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3996,(R Z7595 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R Z5013 u109 109),Z1044,Z1044⟩,⟨Z1931,(R (R Z5649 u117 117) u127 127),Z1931,Z1931⟩,⟨(R u121 Z2955 121),(R Z6727 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4360 u56 56) u91 91) u120 120),(R (R Z7819 u99 99) u108 108),(R u71 Z367 71)⟩,⟨Z1182,(R (R Z5177 u84 84) u127 127),Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R Z5779 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,(R (R Z6865 u99 99) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z584 80),(R (R Z4718 u117 117) u127 127),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u126 Z1542 126),(R Z5424 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2415,Z6056,Z2415,Z2415⟩,⟨Z3522,Z7026,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,(R Z7346 u99 99),(R u65 Z32 65)⟩,⟨(R u1 Z830 1),(R (R Z4917 u84 84) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1820,(R (R Z5539 u56 56) u120 120),Z1820,Z1820⟩,⟨Z2720,(R Z6496 u28 28),Z2720,Z2720⟩⟩,⟨⟨Z291,Z4072,(R Z7674 u108 108),Z291⟩,⟨Z1083,(R (R Z5048 u56 56) u120 120),Z1083,Z1083⟩,⟨Z1969,(R Z5685 u109 109),Z1969,Z1969⟩,⟨(R u57 Z3033 57),(R Z6757 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4412 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5231 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z5831 u109 109) u127 127),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3357,Z6892,Z3357,Z3357⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4748 u56 56) u120 120),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5444 u91 91),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u80 Z2489 80),Z6136,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3575,(R Z7064 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R Z7502 u28 28),(R u65 Z64 65)⟩,⟨(R u26 Z881 26),(R Z4959 u91 91),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1837,(R (R Z5578 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u62 Z2781 62),(R Z6576 u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4162 u84 84),(R Z7735 u28 28),(R u7 Z314 7)⟩,⟨Z1115,(R (R Z5091 u84 84) u91 91),Z1115,Z1115⟩,⟨(R u71 Z2007 71),(R (R Z5714 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3123 u108 108) u122 122),Z6807,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z473,(R Z4559 u109 109),Z473,Z473⟩,⟨Z1360,(R Z5264 u117 117),Z1360,Z1360⟩,⟨Z2260,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2260,Z2260⟩,⟨Z3420,Z6920,Z3420,Z3420⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4805 u91 91) u109 109),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u80 Z1646 80),(R Z5466 u91 91),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u114 Z2589 114),Z6224,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3618,(R Z7131 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3876,(R Z7553 u108 108),Z141⟩,⟨(R Z969 u91 91),Z4984,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1894,Z5612,Z1894,Z1894⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6652 u99 99),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4314 u91 91),(R (R Z7763 u28 28) u108 108),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R Z5141 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2067,(R Z5748 u117 117),Z2067,Z2067⟩,⟨(R u126 Z3208 126),Z6838,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4645 u109 109) u127 127),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1471 u30 30),(R Z5294 u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2320,(R Z5992 u28 28),Z2320,Z2320⟩,⟨Z3454,(R Z6978 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z745 71),Z4839,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R (R Z5493 u91 91) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,Z6356,Z2623,Z2623⟩,⟨Z3670,(R Z7168 u108 108),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R (R Z7274 u99 99) u108 108),(R u65 Z20 65)⟩,⟨(R u80 Z806 80),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1756,Z5522,Z1756,Z1756⟩,⟨Z2666,Z6448,Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4017 u109 109),(R (R Z7614 u99 99) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,(R (R Z5018 u56 56) u120 120),Z1051,Z1051⟩,⟨Z1945,Z5653,Z1945,Z1945⟩,⟨(R u121 Z2959 121),Z6737,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z387,(R (R Z4366 u91 91) u127 127),(R Z7825 u99 99),Z387⟩,⟨Z1194,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1194,Z1194⟩,⟨Z2140,(R Z5784 u117 117),Z2140,Z2140⟩,⟨Z3325,(R Z6870 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z602,(R (R (R Z4725 u56 56) u120 120) u127 127),Z602,Z602⟩,⟨Z1554,(R Z5429 u91 91),Z1554,Z1554⟩,⟨(R Z2426 u43 43),Z6080,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3545,(R Z7032 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,Z7364,(R u1 Z36 1)⟩,⟨(R u65 Z847 65),Z4926,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,(R (R Z5548 u56 56) u120 120),Z1825,Z1825⟩,⟨Z2726,Z6516,Z2726,Z2726⟩⟩,⟨⟨Z295,Z4096,(R (R Z7693 u28 28) u108 108),Z295⟩,⟨Z1095,(R (R Z5054 u56 56) u120 120),Z1095,Z1095⟩,⟨(R Z1976 u110 110),(R Z5692 u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3071,Z6770,Z3071,Z3071⟩⟩,⟨⟨Z440,Z4432,Z440,Z440⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5243 u117 117),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R (R Z5835 u56 56) u109 109) u120 120),(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨Z3375,Z6896,Z3375,Z3375⟩⟩,⟨⟨Z652,(R (R (R Z4765 u56 56) u84 84) u120 120),Z652,Z652⟩,⟨Z1606,(R (R (R Z5451 u56 56) u91 91) u120 120),Z1606,Z1606⟩,⟨Z2507,Z6160,Z2507,Z2507⟩,⟨Z3591,Z7090,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R Z7508 u108 108),(R u65 Z68 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4965 u91 91) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1860,(R (R Z5584 u56 56) u120 120),Z1860,Z1860⟩,⟨(R u126 Z2818 126),Z6592,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4176 u84 84) u117 117),(R Z7743 u28 28),(R u71 Z318 71)⟩,⟨Z1123,(R (R Z5107 u84 84) u109 109),Z1123,Z1123⟩,⟨(R u71 Z2019 71),(R (R Z5728 u109 109) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6813,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4579 u56 56) u120 120),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1367,(R Z5269 u109 109),Z1367,Z1367⟩,⟨(R Z2265 u43 43),(R (R (R Z5869 u56 56) u117 117) u120 120),(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3427,(R Z6928 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z705,Z4814,Z705,Z705⟩,⟨(R u80 Z1652 80),(R Z5471 u91 91),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u114 Z2599 114),Z6248,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3633,Z7140,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z162,Z3880,(R Z7578 u28 28),Z162⟩,⟨Z976,Z4989,Z976,Z976⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5616 u127 127),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6672,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4325 u91 91),(R (R Z7778 u99 99) u108 108),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R Z5150 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u120 120),(R Z5752 u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3231,(R Z6843 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z555,(R (R Z4662 u56 56) u120 120),Z555,Z555⟩,⟨Z1481,(R (R Z5304 u56 56) u120 120),Z1481,Z1481⟩,⟨(R u62 Z2358 62),Z6008,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3491,(R Z6992 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z751 71),(R Z4848 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1730,(R (R Z5502 u91 91) u127 127),Z1730,Z1730⟩,⟨Z2634,(R Z6376 u99 99),Z2634,Z2634⟩,⟨Z3689,Z7204,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3708,(R Z7223 u108 108),(R u1 Z7 1)⟩,⟨(R u80 Z791 80),(R Z4864 u117 117),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u114 Z1741 114),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2644,Z6404,Z2644,Z2644⟩⟩,⟨⟨(R Z188 u84 84),Z3886,(R Z7588 u28 28),(R Z188 u84 84)⟩,⟨Z986,Z4995,Z986,Z986⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5631 u109 109) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2943 57),Z6704,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4344 u91 91),(R Z7798 u99 99),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R (R Z5167 u84 84) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R Z5766 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3237,Z6854,Z3237,Z3237⟩⟩,⟨⟨(R u80 Z573 80),(R (R Z4698 u56 56) u120 120),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1497,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1497,Z1497⟩,⟨(R u62 Z2367 62),Z6028,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3503,(R Z7016 u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3756,Z7308,(R u65 Z25 65)⟩,⟨Z811,(R (R Z4906 u84 84) u91 91),Z811,Z811⟩,⟨(R Z1787 u43 43),Z5530,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2689 u50 50) u56 56),(R Z6468 u99 99),(R (R Z2689 u50 50) u56 56),(R (R Z2689 u50 50) u56 56)⟩⟩,⟨⟨Z267,Z4042,Z7632,Z267⟩,⟨(R Z1074 u117 117),(R (R (R Z5033 u56 56) u109 109) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1953,(R Z5664 u109 109),Z1953,Z1953⟩,⟨(R (R u121 Z2964 121) u122 122),Z6743,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u1 Z405 1),Z4383,(R Z7838 u108 108),(R u1 Z405 1)⟩,⟨(R Z1207 u56 56),(R (R Z5214 u91 91) u109 109),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2159 u58 58),(R (R Z5819 u109 109) u117 117),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3337,Z6884,Z3337,Z3337⟩⟩,⟨⟨Z620,(R Z4736 u91 91),Z620,Z620⟩,⟨Z1566,(R (R Z5435 u91 91) u109 109),Z1566,Z1566⟩,⟨Z2454,Z6104,Z2454,Z2454⟩,⟨Z3564,Z7042,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3809,(R Z7388 u108 108),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),(R (R Z4934 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1830,(R (R (R Z5563 u56 56) u109 109) u120 120),Z1830,Z1830⟩,⟨Z2740,(R (R Z6544 u28 28) u99 99),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z304 7),Z4114,Z7703,(R u7 Z304 7)⟩,⟨Z1105,(R Z5061 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1987 7),(R Z5703 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3102,Z6794,Z3102,Z3102⟩⟩,⟨⟨(R u26 Z456 26),Z4464,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u121 Z1280 121),(R Z5250 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2253,Z5845,Z2253,Z2253⟩,⟨Z3386,Z6903,Z3386,Z3386⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z4779,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1637,(R Z5457 u91 91),Z1637,Z1637⟩,⟨(R u57 Z2525 57),Z6192,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3610,Z7105,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,Z7520,(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,Z4972,Z940,Z940⟩,⟨(R (R Z1869 u99 99) u108 108),Z5598,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2839,(R Z6616 u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z324 71),Z4215,(R (R (R Z7750 u28 28) u99 99) u108 108),(R u71 Z324 71)⟩,⟨Z1128,(R (R Z5114 u84 84) u127 127),Z1128,Z1128⟩,⟨Z2052,(R Z5734 u117 117),Z2052,Z2052⟩,⟨(R u62 Z3191 62),(R Z6825 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z492 u90 90),(R Z4624 u109 109),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5276 u127 127),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2304,Z5960,Z2304,Z2304⟩,⟨Z3439,(R Z6955 u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4823 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5485 u56 56) u91 91) u109 109) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z6268 u99 99),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3645,(R Z7153 u99 99),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,(R Z7244 u108 108),(R u1 Z13 1)⟩,⟨(R u80 Z798 80),(R Z4876 u109 109),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1749,Z5511,Z1749,Z1749⟩,⟨Z2657,Z6416,Z2657,Z2657⟩⟩,⟨⟨(R Z192 u84 84),Z3974,(R Z7592 u28 28),(R Z192 u84 84)⟩,⟨Z1023,(R Z5008 u117 117),Z1023,Z1023⟩,⟨Z1927,(R (R Z5644 u56 56) u120 120),Z1927,Z1927⟩,⟨(R u57 Z2947 57),Z6719,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4356 u91 91) u117 117),Z7803,(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),(R (R Z5174 u84 84) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2102 57),(R (R Z5771 u56 56) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6859 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u80 Z578 80),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u126 Z1535 126),(R Z5420 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2404,Z6040,Z2404,Z2404⟩,⟨Z3517,(R Z7020 u99 99),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,(R Z7322 u28 28),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R Z4911 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1791 u43 43),Z5535,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2700,Z6484,Z2700,Z2700⟩⟩,⟨⟨Z272,Z4068,(R Z7643 u28 28),Z272⟩,⟨Z1079,(R (R Z5039 u56 56) u120 120),Z1079,Z1079⟩,⟨Z1962,(R Z5671 u127 127),Z1962,Z1962⟩,⟨(R u57 Z3022 57),Z6753,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4396,(R Z7845 u108 108),(R u65 Z422 65)⟩,⟨(R Z1229 u84 84),(R Z5220 u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R Z5828 u109 109) u117 117),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3352,Z6889,Z3352,Z3352⟩⟩,⟨⟨Z628,(R Z4743 u109 109),Z628,Z628⟩,⟨Z1579,(R Z5441 u91 91),Z1579,Z1579⟩,⟨(R (R Z2478 u16 16) u64 64),Z6128,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3570,Z7055,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R Z7494 u99 99),(R u1 Z45 1)⟩,⟨(R u26 Z869 26),(R Z4955 u91 91),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1834,Z5570,Z1834,Z1834⟩,⟨Z2745,(R Z6560 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R u7 Z309 7),(R Z4136 u84 84),(R Z7719 u108 108),(R u7 Z309 7)⟩,⟨Z1112,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1112,Z1112⟩,⟨(R u7 Z1995 7),(R Z5709 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3119 u122 122),Z6801,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z462,(R Z4510 u127 127),Z462,Z462⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5256,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2257,(R (R Z5850 u56 56) u120 120),Z2257,Z2257⟩,⟨Z3413,(R Z6913 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u80 Z680 80),(R Z4800 u91 91),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1642 80),(R Z5462 u91 91),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6212,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3615,Z7126,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3873,(R Z7532 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z966 u84 84),Z4980,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1885,(R (R Z5605 u56 56) u120 120),Z1885,Z1885⟩,⟨(R Z2849 u56 56),(R Z6636 u99 99),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4243 u56 56) u120 120),(R (R Z7759 u28 28) u108 108),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R Z5128 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2056 u56 56),(R (R Z5744 u56 56) u120 120),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 Z3199 126),Z6834,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4641 u109 109),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1461,(R (R (R Z5289 u56 56) u109 109) u120 120),Z1461,Z1461⟩,⟨Z2316,Z5980,Z2316,Z2316⟩,⟨Z3449,(R Z6967 u108 108),Z3449,Z3449⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4835 u56 56) u120 120),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1694 65),(R (R Z5490 u91 91) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2614,Z6284,Z2614,Z2614⟩,⟨Z3663,(R Z7159 u108 108),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3733,(R (R Z7253 u28 28) u108 108),(R u1 Z17 1)⟩,⟨(R u80 Z802 80),(R (R Z4882 u109 109) u127 127),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1753,(R (R Z5518 u56 56) u120 120),Z1753,Z1753⟩,⟨(R Z2663 u99 99),Z6432,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4002,(R Z7596 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,Z5014,Z1046,Z1046⟩,⟨Z1937,(R (R Z5650 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u121 Z2956 121),Z6731,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4361 u91 91),(R Z7821 u99 99),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1183,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1183,Z1183⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5780 u56 56) u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3321,(R Z6866 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u80 Z589 80),(R (R Z4722 u56 56) u120 120),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u126 Z1546 126),(R Z5426 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2417,Z6060,Z2417,Z2417⟩,⟨Z3524,(R Z7027 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,(R Z7349 u108 108),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,(R Z5541 u127 127),Z1822,Z1822⟩,⟨Z2722,Z6500,Z2722,Z2722⟩⟩,⟨⟨Z292,Z4082,(R Z7682 u108 108),Z292⟩,⟨Z1088,(R (R (R Z5051 u56 56) u117 117) u120 120),Z1088,Z1088⟩,⟨(R Z1971 u110 110),(R Z5689 u117 117),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z3046 121),Z6759,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4417 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5232 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2228 107),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3359,Z6893,Z3359,Z3359⟩⟩,⟨⟨(R Z649 u109 109),Z4749,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1603 u127 127),(R (R Z5446 u91 91) u109 109),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u80 Z2490 80),(R Z6144 u99 99),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3577,Z7082,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3837,Z7503,(R u65 Z65 65)⟩,⟨(R Z887 u50 50),(R (R Z4962 u91 91) u117 117),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1838,(R Z5580 u127 127),Z1838,Z1838⟩,⟨(R u62 Z2792 62),Z6580,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4164 u84 84),(R (R Z7737 u28 28) u108 108),(R u7 Z315 7)⟩,⟨Z1116,(R (R (R Z5094 u84 84) u91 91) u109 109),Z1116,Z1116⟩,⟨(R u71 Z2012 71),Z5715,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3124,(R Z6808 u28 28),Z3124,Z3124⟩⟩,⟨⟨Z479,(R Z4560 u109 109),Z479,Z479⟩,⟨(R Z1363 u28 28),(R (R Z5265 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2261,(R (R Z5866 u56 56) u120 120),Z2261,Z2261⟩,⟨Z3422,Z6923,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z690 80),(R (R Z4809 u91 91) u117 117),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u80 Z1649 80),(R Z5468 u91 91),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u114 Z2590 114),Z6232,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3619,(R (R Z7133 u28 28) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z158,Z3877,(R Z7557 u108 108),Z158⟩,⟨Z971,Z4986,Z971,Z971⟩,⟨Z1895,(R Z5613 u117 117),Z1895,Z1895⟩,⟨(R (R Z2874 u117 117) u120 120),Z6656,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4316 u91 91),(R (R Z7764 u28 28) u108 108),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2074,(R (R Z5749 u117 117) u127 127),Z2074,Z2074⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z6839 u28 28),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z546,(R (R Z4647 u109 109) u127 127),Z546,Z546⟩,⟨(R Z1472 u30 30),(R (R Z5295 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2351 62),Z5996,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3456,(R Z6982 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z746 71),(R Z4841 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,(R (R Z5499 u91 91) u117 117),Z1712,Z1712⟩,⟨Z2630,Z6360,Z2630,Z2630⟩,⟨Z3671,Z7176,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R Z7276 u99 99),(R u65 Z21 65)⟩,⟨(R u80 Z807 80),(R Z4899 u117 117),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u114 Z1757 114),(R Z5524 u109 109),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2674,Z6452,Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4020 u109 109),(R Z7616 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,Z5019,Z1054,Z1054⟩,⟨Z1948,(R Z5655 u109 109),Z1948,Z1948⟩,⟨(R u121 Z2960 121),(R Z6738 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4368 u91 91) u127 127),(R (R Z7827 u99 99) u108 108),(R u1 Z389 1)⟩,⟨Z1199,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z1199,Z1199⟩,⟨Z2143,(R (R Z5785 u117 117) u127 127),Z2143,Z2143⟩,⟨Z3326,(R Z6874 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z603,(R (R (R Z4726 u56 56) u120 120) u127 127),Z603,Z603⟩,⟨Z1557,(R (R Z5430 u91 91) u127 127),Z1557,Z1557⟩,⟨(R Z2427 u43 43),Z6084,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3546,(R Z7033 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3801,Z7365,(R u1 Z37 1)⟩,⟨(R u65 Z849 65),Z4927,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1826,(R Z5550 u127 127),Z1826,Z1826⟩,⟨Z2729,(R Z6520 u108 108),Z2729,Z2729⟩⟩,⟨⟨Z296,(R Z4108 u117 117),(R Z7695 u28 28),Z296⟩,⟨(R Z1097 u30 30),(R (R (R Z5055 u56 56) u120 120) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1977,(R (R Z5699 u56 56) u120 120),Z1977,Z1977⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6772 u99 99),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4440 u109 109),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5244 u56 56) u120 120),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3380,(R Z6897 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z657,Z4771,Z657,Z657⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5452 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6168,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,Z7096,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R Z7512 u28 28),(R u65 Z69 65)⟩,⟨Z917,Z4966,Z917,Z917⟩,⟨Z1863,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1863,Z1863⟩,⟨Z2825,Z6596,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R Z7744 u28 28) u108 108),(R u71 Z319 71)⟩,⟨Z1124,(R Z5108 u84 84),Z1124,Z1124⟩,⟨(R u71 Z2023 71),(R (R (R Z5729 u56 56) u109 109) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6814 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z488,Z4582,Z488,Z488⟩,⟨Z1439,Z5270,Z1439,Z1439⟩,⟨(R Z2266 u43 43),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3428,Z6929,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),Z4815,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1654,(R (R Z5472 u91 91) u127 127),Z1654,Z1654⟩,⟨(R u114 Z2602 114),Z6252,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3635,(R Z7141 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z163,Z3881,Z7579,Z163⟩,⟨Z977,(R Z4990 u127 127),Z977,Z977⟩,⟨(R Z1919 u109 109),(R Z5625 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2938 57),(R Z6675 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4327 u91 91),(R Z7780 u99 99),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R (R Z5153 u84 84) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2080 u120 120),(R Z5761 u109 109),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3232 u64 64),(R (R Z6844 u28 28) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z561,(R (R Z4663 u56 56) u120 120),Z561,Z561⟩,⟨Z1485,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1485,Z1485⟩,⟨(R u62 Z2360 62),Z6012,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3493,(R Z6996 u28 28),Z3493,Z3493⟩⟩,⟨⟨(R u80 Z785 80),Z4849,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1734,(R (R (R (R Z5503 u56 56) u91 91) u117 117) u120 120),Z1734,Z1734⟩,⟨Z2635,Z6380,Z2635,Z2635⟩,⟨Z3690,(R Z7208 u99 99),Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37286 ok37286)
