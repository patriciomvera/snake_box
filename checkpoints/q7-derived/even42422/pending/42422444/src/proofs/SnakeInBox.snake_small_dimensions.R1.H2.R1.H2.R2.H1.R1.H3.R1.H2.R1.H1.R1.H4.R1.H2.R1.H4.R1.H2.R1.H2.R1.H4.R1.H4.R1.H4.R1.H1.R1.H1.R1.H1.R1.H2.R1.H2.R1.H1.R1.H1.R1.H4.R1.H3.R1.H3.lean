import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s38704 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3391789) (lf 5534689831825006821388) (lf 548869)) (node (lf 11476967587) (lf 1116992772475125814) (lf 11476967587) (lf 11476967587)) (node (lf 13893181639) (lf 1008906378532012084) (lf 13893181639) (lf 13893181639)) (node (lf 107598678076773038304034852) (lf 1130507969470382092) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 109960357789828) (lf 3539285) (lf 8560226080294565445652) (lf 109960357789828)) (node (lf 97318390292645) (lf 1117009263874179083) (lf 97318390292645) (lf 97318390292645)) (node (lf 12248998395249496195084) (lf 900819988146356278) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13355938164705535279146) (lf 1103473179177041956) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1187977) (lf 3408255) (lf 936849888703545382) (lf 1187977)) (node (lf 11437512784544503578646) (lf 864793387331960856) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 941365585509941392) (lf 9150539929242110165056) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056371) (lf 1103509463866605616) (lf 2056371) (lf 2056371))) (node (node (lf 120407194837147) (lf 837764098019508268) (lf 120407194837147) (lf 120407194837147)) (node (lf 1581121) (lf 9150503880653881835548) (lf 1581121) (lf 1581121)) (node (lf 12765570287405265141786) (lf 123152416669792) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 141303889002688) (lf 7231790284410349322248) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 1335431) (lf 3440955) (lf 7453160222693544607756) (lf 1335431)) (node (lf 94569074278532) (lf 1035930175722176523) (lf 94569074278532) (lf 94569074278532)) (node (lf 12101532530700077023300) (lf 105559827677236) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 128108608413863) (lf 134702523645972) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 42334217805837) (lf 3514795) (lf 6493992588950267789338) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 123152416636939) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 9150566945342316298294) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960551) (lf 1130534359360454692) (lf 7449960551) (lf 7449960551))) (node (node (lf 10403111059) (lf 100064618266648) (lf 7674728336952530599984) (lf 10403111059)) (node (lf 12886417590) (lf 1117002666804314136) (lf 12886417590) (lf 12886417590)) (node (lf 14698569875) (lf 8043735289215570313288) (lf 14698569875) (lf 14698569875)) (node (lf 974903) (lf 134706147819630) (lf 974903) (lf 974903))) (node (node (lf 1279038238836817932) (lf 102263909990452) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559217) (lf 954857684640104492) (lf 12953559217) (lf 12953559217)) (node (lf 15101305037) (lf 138002266234954) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 6125057697579801018376) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 6051207677487115059220) (lf 4630618117)) (node (lf 3288653833) (lf 954873081225707592) (lf 3288653833) (lf 3288653833)) (node (lf 15638077641) (lf 1117004865827602484) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755045) (lf 1103473178237517846) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 139275) (lf 3506539) (lf 6272640672762163413028) (lf 139275)) (node (lf 401453) (lf 136347495776267) (lf 401453) (lf 401453)) (node (lf 7449731147) (lf 900822187169611834) (lf 7449731147) (lf 7449731147)) (node (lf 7449976937) (lf 1103503965637296166) (lf 7449976937) (lf 7449976937))) (node (node (lf 117108525670533) (lf 119856096296984) (lf 999907981276201030) (lf 117108525670533)) (node (lf 105015911211163) (lf 136347495727128) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728663) (lf 8043735291414593568844) (lf 1728663) (lf 1728663)) (node (lf 17249018041) (lf 1103509465208782916) (lf 17249018041) (lf 17249018041))) (node (node (lf 6375596059) (lf 126450682724363) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 9150422824656682041388) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708908190) (lf 1130496974085505032) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195157) (lf 828759097586614280) (lf 3195157) (lf 3195157)))) (node (node (node (lf 319495) (lf 3293515) (lf 7231916391796985692180) (lf 319495)) (node (lf 837764100167843978) (lf 981896878281670732) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 120410282221763) (lf 136347495776308) (lf 120410282221763) (lf 120410282221763)) (node (lf 136904835915977) (lf 1130494776270176282) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1302663) (lf 3424633) (lf 891813892295540772) (lf 1302663)) (node (lf 3959840787) (lf 94564711235608) (lf 3959840787) (lf 3959840787)) (node (lf 44535523156041) (lf 1008908578226700346) (lf 44535523156041) (lf 44535523156041)) (node (lf 974899) (lf 1130525563669954602) (lf 974899) (lf 974899))) (node (node (lf 12282224791) (lf 900805692213133323) (lf 8560226107782356140102) (lf 12282224791)) (node (lf 4362592311) (lf 819740900799725596) (lf 4362592311) (lf 4362592311)) (node (lf 2040033) (lf 981901273710936148) (lf 2040033) (lf 2040033)) (node (lf 2007229) (lf 1103512764549021776) (lf 2007229) (lf 2007229))) (node (node (lf 15101075615) (lf 954863185621057590) (lf 15101075615) (lf 15101075615)) (node (lf 97926681079912863791333380) (lf 954857685714108460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17248821457) (lf 1130531058946473992) (lf 17248821457) (lf 17248821457)) (node (lf 3326235) (lf 7305793433487435923464) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548875) (lf 3375413) (lf 6272559594774731063308) (lf 548875)) (node (lf 12013854883) (lf 918836583665713163) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 1116992771199516724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 1130525561656688652) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 106507) (lf 3473755) (lf 828753600967917590) (lf 106507)) (node (lf 130303739125901) (lf 119853479051275) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124497688531337228) (lf 918834386253217846) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315742821) (lf 1130500274499485732) (lf 7315742821) (lf 7315742821))) (node (node (lf 1712273) (lf 3539327) (lf 7674728331454972461094) (lf 1712273)) (node (lf 101717107859607) (lf 102261292744728) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 9150566950839874437184) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 134702926594110) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120409073868947) (lf 94564711235595) (lf 120409073868947) (lf 120409073868947)) (node (lf 21475369008) (lf 9150539909450900865052) (lf 21475369008) (lf 21475369008)) (node (lf 122610245001371) (lf 126450951569508) (lf 122610245001371) (lf 122610245001371)) (node (lf 3252619) (lf 8559955857719852957704) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3211583) (lf 7453178237092054122508) (lf 1597579)) (node (lf 3691307043) (lf 102263910383674) (lf 3691307043) (lf 3691307043)) (node (lf 110514274869385) (lf 954873077803057204) (lf 110514274869385) (lf 110514274869385)) (node (lf 135805726941383) (lf 1130512368053829652) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293082253) (lf 3424613) (lf 7674638252865355120666) (lf 95118293082253)) (node (lf 4228259887) (lf 1117015862219309152) (lf 4228259887) (lf 4228259887)) (node (lf 8117504253868195217548) (lf 100062672486454) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909415) (lf 1130500274633703462) (lf 909415) (lf 909415))) (node (node (lf 14161240211) (lf 102263909990424) (lf 8781695110963702595632) (lf 14161240211)) (node (lf 16644571321) (lf 112156897542168) (lf 16644571321) (lf 16644571321)) (node (lf 1531287650685304852) (lf 8265123239698251857992) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16712130743) (lf 1130514569895690302) (lf 16712130743) (lf 16712130743))) (node (node (lf 12684861595) (lf 112159246352436) (lf 12684861595) (lf 12684861595)) (node (lf 17248559281) (lf 94565113954348) (lf 17248559281) (lf 17248559281)) (node (lf 14832738461) (lf 1103458883646619656) (lf 14832738461) (lf 14832738461)) (node (lf 3178765) (lf 7674584199774221926408) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 6493992585651732906004) (lf 10000343173)) (node (lf 7046832165) (lf 1008916276754251848) (lf 7046832165) (lf 7046832165)) (node (lf 8560226109437932765320) (lf 116555346772020) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 860263) (lf 1130500273559961622) (lf 860263) (lf 860263))) (node (node (lf 647179) (lf 3408241) (lf 7305658340891777351716) (lf 647179)) (node (lf 106114751766673) (lf 864776894657298456) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448523) (lf 8486421110491804434490) (lf 14027448523) (lf 14027448523)) (node (lf 7449944113) (lf 1071947978631921702) (lf 7449944113) (lf 7449944113))) (node (node (lf 116558232961156) (lf 6711083019) (lf 999913478834339920) (lf 116558232961156)) (node (lf 9224227824150619963546) (lf 7527046286976412385308) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2023623) (lf 8265123241897275113548) (lf 2023623) (lf 2023623)) (node (lf 2056379) (lf 1103496271203270726) (lf 2056379) (lf 2056379))) (node (node (lf 1302683) (lf 9329000500) (lf 1302683) (lf 1302683)) (node (lf 15235342531) (lf 864785693569187884) (lf 15235342531) (lf 15235342531)) (node (lf 193520556818512) (lf 138001058430984) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227927) (lf 8781442887394336833544) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1368199) (lf 3440973) (lf 909828289731313684) (lf 1368199)) (node (lf 102266058326154) (lf 1035940071326973963) (lf 102266058326154) (lf 102266058326154)) (node (lf 927853687049044106) (lf 8264979114614571089974) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136355080093896) (lf 134702523695130) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187857) (lf 3539321) (lf 7674737337554715590692) (lf 1187857)) (node (lf 12550824099) (lf 105557411659800) (lf 12550824099) (lf 12550824099)) (node (lf 5436448841) (lf 8043681241621995257920) (lf 5436448841) (lf 5436448841)) (node (lf 13651122103079349665842) (lf 138001058758704) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 153933305790484) (lf 981870486713761803) (lf 8781695128555888640080) (lf 153933305790484)) (node (lf 4228341807) (lf 837755299309240348) (lf 4228341807) (lf 4228341807)) (node (lf 16711852233) (lf 9150593983432754987092) (lf 16711852233) (lf 16711852233)) (node (lf 9445858999802391134396) (lf 1103512766159634536) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 105563720745104) (lf 981884780365135883) (lf 105563720745104) (lf 105563720745104)) (node (lf 117111747289221) (lf 981879283478380588) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778806339) (lf 1130484879725854732) (lf 6778806339) (lf 6778806339)) (node (lf 3473693) (lf 8560172030501967134728) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 7231790286609372577804) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 954865384912748602) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 1008908577555300404) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214782563847118798886) (lf 1130485979774369812) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155211) (lf 3277151) (lf 882806692101259286) (lf 1155211)) (node (lf 103915728511117) (lf 119856096428122) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 8043735279319965663286) (lf 114912724082829) (lf 114912724082829)) (node (lf 893005) (lf 1103489671851704356) (lf 893005) (lf 893005))) (node (node (lf 1812111379) (lf 109960223064075) (lf 1044936280029069354) (lf 1812111379)) (node (lf 135801968320663) (lf 981890277923356696) (lf 135801968320663) (lf 135801968320663)) (node (lf 1745107) (lf 105560230625344) (lf 1745107) (lf 1745107)) (node (lf 958517) (lf 138001998348358) (lf 958517) (lf 958517))) (node (node (lf 8043618171440365453450) (lf 94567328989228) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691389105) (lf 1008892085149630492) (lf 106115691389105) (lf 106115691389105)) (node (lf 9224371956933029609626) (lf 137997837049864) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3350935) (lf 7305586267904576503816) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7453232280287582666764) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 900825487650652224) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012103) (lf 1035937872303685684) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394310) (lf 1103503964429336596) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112710479093893) (lf 3359079) (lf 1044936278955327514) (lf 112710479093893)) (node (lf 7449468971) (lf 136348502524004) (lf 7449468971) (lf 7449468971)) (node (lf 8707854109071898083468) (lf 7379562422871689527354) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960527) (lf 1130507971215212582) (lf 7449960527) (lf 7449960527))) (node (node (lf 46732801122323) (lf 112159246352408) (lf 1044939579503476798) (lf 46732801122323)) (node (lf 32439015923739) (lf 1117009263874179096) (lf 32439015923739) (lf 32439015923739)) (node (lf 14295916693) (lf 1008916274405441608) (lf 14295916693) (lf 14295916693)) (node (lf 2039929) (lf 1130531062570352702) (lf 2039929) (lf 2039929))) (node (node (lf 12684861589) (lf 119855827861556) (lf 12684861589) (lf 12684861589)) (node (lf 5033730115) (lf 8264961094718503436332) (lf 5033730115) (lf 5033730115)) (node (lf 6510338079) (lf 1130484879457419272) (lf 6510338079) (lf 6510338079)) (node (lf 3326221) (lf 828753600028393480) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 7674584206371291693076) (lf 11074117765)) (node (lf 1400875) (lf 1035937874786959432) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 119853881704500) (lf 58829979623499) (lf 58829979623499)) (node (lf 860261) (lf 1130512368188047382) (lf 860261) (lf 860261))) (node (node (lf 647215) (lf 3506545) (lf 828759099465662500) (lf 647215)) (node (lf 12886352016) (lf 1008892084880637976) (lf 12886352016) (lf 12886352016)) (node (lf 13893198023) (lf 954865382295502906) (lf 13893198023) (lf 13893198023)) (node (lf 1657385143260479536) (lf 1130500274902138922) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 30238247673875) (lf 136348502523928) (lf 7674737355146901635140) (lf 30238247673875)) (node (lf 12685107373) (lf 864776894657495068) (lf 12685107373) (lf 12685107373)) (node (lf 14161600663) (lf 1008918473428697164) (lf 14161600663) (lf 14161600663)) (node (lf 2056413) (lf 1103512763877933126) (lf 2056413) (lf 2056413))) (node (node (lf 10671579287) (lf 837769590141796359) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 9150485875051465343020) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 1103490769484300296) (lf 1843423) (lf 1843423)) (node (lf 3408153) (lf 909828288926007304) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1677860873) (lf 3211601) (lf 7305766418486741418004) (lf 1677860873)) (node (lf 24741897609229) (lf 981901273039798283) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 9150422830154240180278) (lf 1679437) (lf 1679437)) (node (lf 61030211084331) (lf 1130512368456482842) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 3288473609) (lf 3391869) (lf 828759099599880230) (lf 3288473609)) (node (lf 1387172460461703188) (lf 119852807651352) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 101553310987325458780586000) (lf 8043699256020504772672) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007251) (lf 1130511270421233712) (lf 2007251) (lf 2007251))) (node (node (lf 50029725442067) (lf 85769020735499) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691405471) (lf 8043645193033766928412) (lf 106115691405471) (lf 106115691405471)) (node (lf 52232909905995) (lf 1117009263874359380) (lf 52232909905995) (lf 52232909905995)) (node (lf 7449862207) (lf 7305541231908302716936) (lf 7449862207) (lf 7449862207))) (node (node (lf 123158188490896) (lf 1008906381418037302) (lf 123158188490896) (lf 123158188490896)) (node (lf 954873085387358340) (lf 1008900881242652716) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15504007331) (lf 1103472078054785036) (lf 15504007331) (lf 15504007331)) (node (lf 3260711) (lf 8781541966586139164680) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 8191020978444014092300) (lf 1335429)) (node (lf 6778429477) (lf 1008908580441292858) (lf 6778429477) (lf 6778429477)) (node (lf 57729796874309) (lf 900825483422728244) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805726957799) (lf 1130494775867523092) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1155085) (lf 3408225) (lf 7305766419586253045782) (lf 1155085)) (node (lf 6936768500368374268044) (lf 123154362826848) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871693) (lf 8265123229802647207990) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315497005) (lf 1130517866685792292) (lf 7315497005) (lf 7315497005))) (node (node (lf 10134659219) (lf 85763786211339) (lf 882806693846089776) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 918844280247222296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794259) (lf 8043699260418551283784) (lf 1794259) (lf 1794259)) (node (lf 991351) (lf 134705074077790) (lf 991351) (lf 991351))) (node (node (lf 1279038238836817932) (lf 100064618266676) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 141300197744817) (lf 1035913683316555804) (lf 141300197744817) (lf 141300197744817)) (node (lf 14832853205) (lf 137999850315814) (lf 14832853205) (lf 14832853205)) (node (lf 3514795) (lf 7231817306008113594376) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 7453340366678639755276) (lf 2483101701)) (node (lf 126456052375686) (lf 1035933474257109003) (lf 126456052375686) (lf 126456052375686)) (node (lf 114912455598217) (lf 981896874993221684) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 1103512760522489876) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7526974222789667537028) (lf 3359083) (lf 7674755346455666966554) (lf 7526974222789667537028)) (node (lf 1450033) (lf 126453166194790) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 9150449853951027707962) (lf 6376005711) (lf 6376005711)) (node (lf 16040902862) (lf 1103492970520854566) (lf 16040902862) (lf 16040902862))) (node (node (lf 46732801187861) (lf 116553869885451) (lf 999906881764573252) (lf 46732801187861)) (node (lf 1414162721943142426) (lf 1117012562409111576) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14295802005) (lf 1117002666804543560) (lf 14295802005) (lf 14295802005)) (node (lf 16712130793) (lf 1130514570298343492) (lf 16712130793) (lf 16712130793))) (node (node (lf 8117414155484147122316) (lf 123154631229492) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5570650179) (lf 7379535393577343860780) (lf 5570650179) (lf 5570650179)) (node (lf 123710025195727) (lf 1130493675550572552) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260687) (lf 8560036922513145774088) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221798021) (lf 3162443) (lf 7010510426915794632724) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 954875280248963148) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 1117015860944044084) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032777) (lf 1130525562327777302) (lf 8121032777) (lf 8121032777))) (node (node (lf 1302673) (lf 3424627) (lf 8560081973902582349860) (lf 1302673)) (node (lf 3959857203) (lf 94561490010136) (lf 3959857203) (lf 3959857203)) (node (lf 16040714439) (lf 8486484160886587736122) (lf 16040714439) (lf 16040714439)) (node (lf 958563) (lf 1130511270018580522) (lf 958563) (lf 958563))) (node (node (lf 10256632912558071889926) (lf 85771235524636) (lf 8191291225207982391364) (lf 10256632912558071889926)) (node (lf 12684992669) (lf 85769020932124) (lf 12684992669) (lf 12684992669)) (node (lf 1843413) (lf 1117004865827799116) (lf 1843413) (lf 1843413)) (node (lf 2105565) (lf 1130531063375659082) (lf 2105565) (lf 2105565))) (node (node (lf 14966579351) (lf 900819990092513334) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 918828889097732140) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843421) (lf 1103496267042521096) (lf 1843421) (lf 1843421)) (node (lf 3195163) (lf 1071957875511640072) (lf 3195163) (lf 3195163)))) (node (node (node (lf 79791760533807327459983364) (lf 3391829) (lf 8560172037099036901396) (lf 79791760533807327459983364)) (node (lf 11068532859376786292772) (lf 1035944471588290644) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 42336231399437) (lf 864791191127326774) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076604459) (lf 1130525562596212762) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9731940489) (lf 3506557) (lf 855785095410728998) (lf 9731940489)) (node (lf 30239992635415) (lf 837769590141796376) (lf 30239992635415) (lf 30239992635415)) (node (lf 114912724066449) (lf 9150503900445091135552) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023635) (lf 1130514568956166192) (lf 2023635) (lf 2023635))) (node (node (lf 85232590831888008332066826) (lf 94567328546860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935583414) (lf 900805694092541980) (lf 105565935583414) (lf 105565935583414)) (node (lf 1558297154224275530) (lf 1117012562409193562) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 210014103650366) (lf 6124985639985762959368) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 2886000675) (lf 100064618692662) (lf 2886000675) (lf 2886000675)) (node (lf 12027628456416746422278) (lf 1116987273641754668) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 107598678076773038304280644) (lf 1130496974353940492) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195179) (lf 8560226073697495678984) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 548871) (lf 3440941) (lf 5682263784414951669772) (lf 548871)) (node (lf 12013838499) (lf 864793387331960843) (lf 12013838499) (lf 12013838499)) (node (lf 15503794375) (lf 100062269456436) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 1130512367516958732) (lf 1892455) (lf 1892455))) (node (node (lf 109960827576454) (lf 3359067) (lf 6272586621870053474326) (lf 109960827576454)) (node (lf 97318390292621) (lf 1117009265149542484) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827885064449117683724) (lf 9150485880549023481910) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13355929156955920744490) (lf 1130494776941264932) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 11879456905) (lf 3441023) (lf 999900283486847014) (lf 11879456905)) (node (lf 101717107957927) (lf 900822184887795736) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008921229322190992) (lf 8265123235300205346880) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1859795) (lf 1130531061630828592) (lf 1859795) (lf 1859795))) (node (node (lf 102814874558611) (lf 864785690750451723) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028272) (lf 8043735265026314502172) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610379350171) (lf 1117015860944076896) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195139) (lf 7305577260705321746440) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3473723) (lf 6051225687487578062860) (lf 1597575)) (node (lf 11074289796) (lf 1035930178205564986) (lf 11074289796) (lf 11074289796)) (node (lf 12101532530700077006856) (lf 105560230330420) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 131407143526599) (lf 138001058529300) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 80999653353768227677749252) (lf 3539297) (lf 828753601236353050) (lf 80999653353768227677749252)) (node (lf 8707709976289488437388) (lf 123154631311456) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793800333) (lf 1008906378800791606) (lf 121509793800333) (lf 121509793800333)) (node (lf 909419) (lf 1103475378334548006) (lf 909419) (lf 909419))) (node (node (lf 12013723795) (lf 100064886702104) (lf 8560181059691454447664) (lf 12013723795)) (node (lf 136352328261814) (lf 954875276826345496) (lf 136352328261814) (lf 136352328261814)) (node (lf 1744981) (lf 954873078876897352) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 138004682702958) (lf 7986798647) (lf 7986798647))) (node (node (lf 156132597465100) (lf 105557411659787) (lf 156132597465100) (lf 156132597465100)) (node (lf 12953526449) (lf 981879282806980652) (lf 12953526449) (lf 12953526449)) (node (lf 15101304989) (lf 138002668888144) (lf 15101304989) (lf 15101304989)) (node (lf 3227913) (lf 6493992579054663139336) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 828744804740546580) (lf 2483200005)) (node (lf 7046832167) (lf 954873077803057163) (lf 7046832167) (lf 7046832167)) (node (lf 14027399305) (lf 981901273039798324) (lf 14027399305) (lf 14027399305)) (node (lf 7047274597) (lf 1130494776001740822) (lf 7047274597) (lf 7047274597))) (node (node (lf 253969) (lf 3539307) (lf 6494001601647080685604) (lf 253969)) (node (lf 4362477613) (lf 136348770959466) (lf 4362477613) (lf 4362477613)) (node (lf 6375989319) (lf 9150485882748046737466) (lf 6375989319) (lf 6375989319)) (node (lf 7449976913) (lf 1130525563401519142) (lf 7449976913) (lf 7449976913))) (node (node (lf 85771907383428) (lf 123154362794008) (lf 1044943977549987910) (lf 85771907383428)) (node (lf 102816351084699) (lf 136347495776280) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827015) (lf 954875277900152908) (lf 1827015) (lf 1827015)) (node (lf 16712016057) (lf 1103512763743715396) (lf 16712016057) (lf 16712016057))) (node (node (lf 4228112407) (lf 7113965575) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 7822284272944942678060) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 1103478674856214536) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 7305703361494888349704) (lf 3277077) (lf 3277077)))) (node (node (node (lf 581639) (lf 3342667) (lf 855785094202769428) (lf 581639)) (node (lf 94569476931722) (lf 1008918473160097803) (lf 94569476931722) (lf 94569476931722)) (node (lf 120410416439491) (lf 7379535399074901999670) (lf 120410416439491) (lf 120410416439491)) (node (lf 136355080093896) (lf 765696606900404250) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695879) (lf 3449251) (lf 936849888569327652) (lf 1695879)) (node (lf 12550856883) (lf 94565113888792) (lf 12550856883) (lf 12550856883)) (node (lf 5436465225) (lf 102261695742010) (lf 5436465225) (lf 5436465225)) (node (lf 811091) (lf 1130531061228175402) (lf 811091) (lf 811091))) (node (node (lf 819742003734659206) (lf 918820090991050763) (lf 8781695123058330501190) (lf 819742003734659206)) (node (lf 4362592303) (lf 7379535384781250838556) (lf 4362592303) (lf 4362592303)) (node (lf 2040009) (lf 981901274113589332) (lf 2040009) (lf 2040009)) (node (lf 1941725) (lf 1130534362313244752) (lf 1941725) (lf 1941725))) (node (node (lf 12953297041) (lf 954863182198259723) (lf 12953297041) (lf 12953297041)) (node (lf 117111747289283) (lf 954857686116761644) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 1103512759717183496) (lf 1859683) (lf 1859683)) (node (lf 3375389) (lf 7453367386077380771848) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 6493920523659648335884) (lf 286739)) (node (lf 15235080355) (lf 918836587893719098) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 900822184887795764) (lf 1646665) (lf 1646665)) (node (lf 56631493189671) (lf 1103512759985618956) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 221195) (lf 3490139) (lf 7010510428015306260502) (lf 221195)) (node (lf 103915728511141) (lf 1035947770123173978) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082885) (lf 8486421108292781178934) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742797) (lf 134702523777060) (lf 7315742797) (lf 7315742797))) (node (node (lf 14027202705) (lf 9059893259) (lf 7674737338654227218470) (lf 14027202705)) (node (lf 135802102669479) (lf 102261695397912) (lf 135802102669479) (lf 135802102669479)) (node (lf 6107603027) (lf 1008911876358930496) (lf 6107603027) (lf 6107603027)) (node (lf 991349) (lf 138001461477438) (lf 991349) (lf 991349))) (node (node (lf 6862900449933387776138) (lf 1035922479140667403) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691421881) (lf 8265123215508996046876) (lf 106115691421881) (lf 106115691421881)) (node (lf 120410684874907) (lf 1117019159478976612) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260675) (lf 8781316786604770230280) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3244351) (lf 8191048000041778364428) (lf 1335443)) (node (lf 3691372583) (lf 1116994971229945914) (lf 3691372583) (lf 3691372583)) (node (lf 14027399367) (lf 981894675969933364) (lf 14027399367) (lf 14027399367)) (node (lf 135805726941351) (lf 1130514567077117972) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112710479126669) (lf 3457381) (lf 882806692369694746) (lf 112710479126669)) (node (lf 7449485359) (lf 126452897726564) (lf 7449485359) (lf 7449485359)) (node (lf 8707800064226900869260) (lf 1116992771199893558) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909359) (lf 134702523793446) (lf 909359) (lf 909359))) (node (node (lf 7748434236364146507923) (lf 105562176487448) (lf 882809992917844030) (lf 7748434236364146507923)) (node (lf 1531963) (lf 981901273039798296) (lf 1531963) (lf 1531963)) (node (lf 12544308434414017740820) (lf 981894676641169480) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023655) (lf 1103496270666399806) (lf 2023655) (lf 2023655))) (node (node (lf 14832345243) (lf 112155286732811) (lf 14832345243) (lf 14832345243)) (node (lf 9445602264933595545776) (lf 1116987273641361452) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1826911) (lf 1130480481410842632) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 8560027915313891016712) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3227975) (lf 828752501322055700) (lf 11074084997)) (node (lf 7046733833) (lf 109960223293512) (lf 7046733833) (lf 7046733833)) (node (lf 1663051) (lf 1117009263874179124) (lf 1663051) (lf 1663051)) (node (lf 8121032807) (lf 134702523662358) (lf 8121032807) (lf 8121032807))) (node (node (lf 385031) (lf 3441009) (lf 7674593222366639472676) (lf 385031)) (node (lf 105564995944592) (lf 900805692213133336) (lf 105564995944592) (lf 105564995944592)) (node (lf 14027448519) (lf 918836585679126586) (lf 14027448519) (lf 14027448519)) (node (lf 7449747505) (lf 1103512761730449446) (lf 7449747505) (lf 7449747505))) (node (node (lf 954848892909928580) (lf 126452897726488) (lf 1044949475108126800) (lf 954848892909928580)) (node (lf 9224218816401005428890) (lf 7822194192156302082076) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1630359) (lf 981896875664425036) (lf 1630359) (lf 1630359)) (node (lf 25502318700) (lf 1130517868967493702) (lf 25502318700) (lf 25502318700))) (node (node (lf 1302679) (lf 136348502523956) (lf 1302679) (lf 1302679)) (node (lf 14161633475) (lf 9150449846254446313516) (lf 14161633475) (lf 14161633475)) (node (lf 193520556818512) (lf 1130507969201946632) (lf 193520556818512) (lf 193520556818512)) (node (lf 3277079) (lf 855785093397463048) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1630343) (lf 3457357) (lf 936849887495585812) (lf 1630343)) (node (lf 1417261) (lf 112157300195339) (lf 1417261) (lf 1417261)) (node (lf 981897982156300426) (lf 837769592960401462) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136355080093896) (lf 138001058578458) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1140957193) (lf 3187075) (lf 8560226089090658467876) (lf 1140957193)) (node (lf 12550824083) (lf 109955995041816) (lf 12550824083) (lf 12550824083)) (node (lf 6510223437) (lf 900825485301841984) (lf 6510223437) (lf 6510223437)) (node (lf 2023669) (lf 1103486374122078256) (lf 2023669) (lf 2023669))) (node (node (lf 153933305774088) (lf 1008892084880637963) (lf 153933305774088) (lf 153933305774088)) (node (lf 4228341791) (lf 837755299711893532) (lf 4228341791) (lf 4228341791)) (node (lf 16711950537) (lf 116555346903124) (lf 16711950537) (lf 16711950537)) (node (lf 7986864223) (lf 1130534363923857512) (lf 7986864223) (lf 7986864223))) (node (node (lf 123155906789520) (lf 981884783653765174) (lf 123155906789520) (lf 123155906789520)) (node (lf 954875284611965122) (lf 8486484153190006341676) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6778806307) (lf 1130485979237498892) (lf 6778806307) (lf 6778806307)) (node (lf 3490077) (lf 7674737322161552801800) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 7305577262904345001996) (lf 1106053)) (node (lf 3557072931) (lf 981886982408585274) (lf 3557072931) (lf 3557072931)) (node (lf 57729796874311) (lf 102261292744756) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407277777123) (lf 1130488178797658132) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1269899) (lf 3318163) (lf 891813891356016662) (lf 1269899)) (node (lf 130304007577741) (lf 1117012563415990362) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 954863183272247350) (lf 130305886871749) (lf 130305886871749)) (node (lf 892973) (lf 1130512369127571492) (lf 892973) (lf 892973))) (node (node (lf 1812127763) (lf 112159246352395) (lf 8781505956480817807402) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 105559827677208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698586323) (lf 1116998268758032448) (lf 14698586323) (lf 14698586323)) (node (lf 2040053) (lf 138002266783818) (lf 2040053) (lf 2040053))) (node (node (lf 8043618172539877081226) (lf 1116987274648551468) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575609) (lf 9150593952646429409308) (lf 12953575609) (lf 12953575609)) (node (lf 9224362949183415074970) (lf 137998105485324) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3416479) (lf 7674521149379438624776) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1089541) (lf 3375425) (lf 828755799320117260) (lf 1089541)) (node (lf 100066766635142) (lf 918839882200645643) (lf 100066766635142) (lf 100066766635142)) (node (lf 13490512009) (lf 109958276907060) (lf 13490512009) (lf 13490512009)) (node (lf 9076870068535266394278) (lf 1130525562193559572) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552835717) (lf 3408231) (lf 7674701303260138422298) (lf 112711552835717)) (node (lf 4228243495) (lf 136347495727115) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 7822284280641524072506) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 1103489671985922086) (lf 7449927759) (lf 7449927759))) (node (node (lf 29139004497941) (lf 112155286503435) (lf 891820490707484740) (lf 29139004497941)) (node (lf 1414164371814629418) (lf 1008926169741606936) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 117112149942421) (lf 1008916274808094792) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693419988264583272) (lf 1130534361105285182) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14832345237) (lf 119852807651339) (lf 14832345237) (lf 14832345237)) (node (lf 5033746499) (lf 819749696892747820) (lf 5033746499) (lf 5033746499)) (node (lf 6376087631) (lf 1130485978969063432) (lf 6376087631) (lf 6376087631)) (node (lf 3162383) (lf 7010510420318724866056) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221601413) (lf 3408201) (lf 8560027921910960783380) (lf 13221601413)) (node (lf 58827026571307) (lf 109960223342664) (lf 58827026571307) (lf 58827026571307)) (node (lf 58829979639883) (lf 1117012562409111604) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500738633) (lf 1130514567211335702) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81605370723245044590002182) (lf 3539313) (lf 7010555471708161441828) (lf 81605370723245044590002182)) (node (lf 105564995944592) (lf 85768618082328) (lf 105564995944592) (lf 105564995944592)) (node (lf 14966972619) (lf 954865382698156090) (lf 14966972619) (lf 14966972619)) (node (lf 1657385143260282928) (lf 134702523826218) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 30238650343447) (lf 774704900767711243) (lf 8560181070686570725444) (lf 30238650343447)) (node (lf 12685107357) (lf 900805692213329948) (lf 12685107357) (lf 12685107357)) (node (lf 16577716423) (lf 1008918473831350348) (lf 16577716423) (lf 16577716423)) (node (lf 2056381) (lf 1130534361642156102) (lf 2056381) (lf 2056381))) (node (node (lf 12819095707) (lf 837769595577647158) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021443) (lf 8043699245025388494892) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321425) (lf 1130512367248523272) (lf 15101321425) (lf 15101321425)) (node (lf 3490073) (lf 936849886690279432) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40133852274697) (lf 3244369) (lf 7305793440084505690132) (lf 40133852274697)) (node (lf 59926403964965) (lf 981901276328181844) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388921925) (lf 7527136373262611120182) (lf 44535388921925) (lf 44535388921925)) (node (lf 59930564976683) (lf 909811794976522266) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 5435957257) (lf 3416479) (lf 7305703377987562766374) (lf 5435957257)) (node (lf 11363716796102272647188) (lf 6711312408) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 114912858317001) (lf 8265060184905422045248) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007219) (lf 1103490772168654896) (lf 2007219) (lf 2007219))) (node (node (lf 50031738724379) (lf 1116978477548142603) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372703) (lf 864776897476165660) (lf 106115691372703) (lf 106115691372703)) (node (lf 52232909905947) (lf 1008926170010091610) (lf 52232909905947) (lf 52232909905947)) (node (lf 210014640652382) (lf 7674476113383164837896) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1335331) (lf 100064618643510) (lf 1335331) (lf 1335331)) (node (lf 954875284410613892) (lf 1008900881645305900) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 126459072495778) (lf 1130493675819008012) (lf 126459072495778) (lf 126459072495778)) (node (lf 3309863) (lf 7674755336560062316552) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 8559955859918876213260) (lf 1597573)) (node (lf 55528894341157) (lf 102261292744711) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 954868679756480564) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407277777095) (lf 1130496974890811412) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 24740152582149) (lf 3440993) (lf 8781505945485701529622) (lf 24740152582149)) (node (lf 8707709976289488486564) (lf 1035951068658057312) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301381) (lf 981884781036519478) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 1130525563267301412) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 94560952975371) (lf 936849889374634032) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 954873077803057176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728707) (lf 918844281857867848) (lf 1728707) (lf 1728707)) (node (lf 8121147495) (lf 138003608961118) (lf 8121147495) (lf 8121147495))) (node (node (lf 1279038238836817932) (lf 100064886702132) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 17248559295) (lf 819749693805723692) (lf 17248559295) (lf 17248559295)) (node (lf 14832853197) (lf 138000118751274) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 7305604282303086018568) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 7453376395475658784780) (lf 4630585349)) (node (lf 3288653861) (lf 105560230330379) (lf 3288653861) (lf 3288653861)) (node (lf 15638012101) (lf 1008918473160097844) (lf 15638012101) (lf 15638012101)) (node (lf 9076870067985174806694) (lf 1130534358286712852) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046280383705464964) (lf 3391851) (lf 8781559990880253329434) (lf 7527046280383705464964)) (node (lf 3288719405) (lf 1117019160485757030) (lf 3288719405) (lf 3288719405)) (node (lf 7449747535) (lf 7527172404258653405242) (lf 7449747535) (lf 7449747535)) (node (lf 1958094) (lf 1130514568285077542) (lf 1958094) (lf 1958094))) (node (node (lf 83417800140907063963435012) (lf 116557561364504) (lf 1044942878038360132) (lf 83417800140907063963435012)) (node (lf 105016045559979) (lf 123152013983768) (lf 105016045559979) (lf 105016045559979)) (node (lf 9003002017000365523092) (lf 1035937872572366920) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130745) (lf 1103496271069052996) (lf 16712130745) (lf 16712130745))) (node (node (lf 1302559) (lf 6711312395) (lf 1302559) (lf 1302559)) (node (lf 6644392003) (lf 7527109346167288709164) (lf 6644392003) (lf 6644392003)) (node (lf 15101321423) (lf 1103473177297993736) (lf 15101321423) (lf 15101321423)) (node (lf 3293455) (lf 8781397851398063046664) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1105927) (lf 3195211) (lf 7674593213570546450452) (lf 1105927)) (node (lf 90068884532267570048622602) (lf 954875276826345483) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385855918090) (lf 7114358836) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 991337) (lf 1103509462121775126) (lf 991337) (lf 991337))) (node (node (lf 1695889) (lf 3252619) (lf 8781442902787499622436) (lf 1695889)) (node (lf 3557187603) (lf 864785690750451736) (lf 3557187603) (lf 3557187603)) (node (lf 16040845519) (lf 981886980462428218) (lf 16040845519) (lf 16040845519)) (node (lf 958547) (lf 1130512369530224682) (lf 958547) (lf 958547))) (node (node (lf 10256632915856673923078) (lf 819740903416971292) (lf 8560226106682844512324) (lf 10256632915856673923078)) (node (lf 1564735) (lf 1116978477548339228) (lf 1564735) (lf 1564735)) (node (lf 1745097) (lf 9150621000632472748108) (lf 1745097) (lf 1745097)) (node (lf 2105533) (lf 1130534361910591562) (lf 2105533) (lf 2105533))) (node (node (lf 14966841503) (lf 900819990360948790) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 9150503889449974857772) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305041) (lf 1130517864806744072) (lf 15101305041) (lf 15101305041)) (node (lf 3244315) (lf 7305766411889671651336) (lf 3244315) (lf 3244315)))) (node (node (node (lf 79174032212100) (lf 3424597) (lf 7674737328758622568468) (lf 79174032212100)) (node (lf 11068532859376786292748) (lf 1035944469373550603) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 59928820162629) (lf 9150449851752004452406) (lf 59928820162629) (lf 59928820162629)) (node (lf 58830516477995) (lf 1130531060154433562) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187981) (lf 3539325) (lf 882806693175001126) (lf 1187981)) (node (lf 34638307581975) (lf 981884780365135896) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085556881) (lf 8043735284817523802176) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023603) (lf 1103496269726875696) (lf 2023603) (lf 2023603))) (node (node (lf 85232590957989897477251082) (lf 819749699509993516) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565935583390) (lf 900805694495195164) (lf 105565935583390) (lf 105565935583390)) (node (lf 1558297154224275482) (lf 1035947768177016922) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 17249018081) (lf 6493920521460625080328) (lf 17249018081) (lf 17249018081))) (node (node (lf 3422904355) (lf 100062672109579) (lf 3422904355) (lf 3422904355)) (node (lf 98531217785703672605851654) (lf 1116987273641803820) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280612) (lf 1103478675124649996) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244331) (lf 8781587002582412951560) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155659) (lf 3457325) (lf 6051198665889813790732) (lf 155659)) (node (lf 15235063971) (lf 900822189115768890) (lf 15235063971) (lf 15235063971)) (node (lf 15503777987) (lf 1035927976698888244) (lf 15503777987) (lf 15503777987)) (node (lf 61029942616135) (lf 1130514566540247052) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 109960827576452) (lf 3391835) (lf 6272631657866327261206) (lf 109960827576452)) (node (lf 130304007577771) (lf 1008926169741606923) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249124497688531386380) (lf 8043699250522946633782) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941613) (lf 1130496975964553252) (lf 1941613) (lf 1941613))) (node (node (lf 14026940553) (lf 3473791) (lf 1044936279760633894) (lf 14026940553)) (node (lf 105015777091751) (lf 954865381221548056) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008921229322158224) (lf 981890278594658368) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1859763) (lf 1103512762401538096) (lf 1859763) (lf 1859763))) (node (node (lf 120407060603027) (lf 954857688331354156) (lf 120407060603027) (lf 120407060603027)) (node (lf 21475369022) (lf 954848889621086236) (lf 21475369022) (lf 21475369022)) (node (lf 122610245066955) (lf 9150621011627589025888) (lf 122610245066955) (lf 122610245066955)) (node (lf 3219847) (lf 7674512142180183867400) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3506491) (lf 6272586616372495335436) (lf 1204363)) (node (lf 94569074278532) (lf 102263641948218) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490512069) (lf 1116998268757737524) (lf 13490512069) (lf 13490512069)) (node (lf 131407143526567) (lf 1103486372243030036) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000833945388945089052676) (lf 3375461) (lf 828755800259641370) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 1117015861950873696) (lf 3288719403) (lf 3288719403)) (node (lf 130305886822541) (lf 1008906379203444790) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960527) (lf 1130496976098770982) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161207443) (lf 102263641554968) (lf 8781541988576371720240) (lf 14161207443)) (node (lf 16644513974) (lf 981896874993221656) (lf 16644513974) (lf 16644513974)) (node (lf 46734814781461) (lf 954873079279550536) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 1130511271360757822) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361557) (lf 109960223064116) (lf 10537361557) (lf 10537361557)) (node (lf 141300197695665) (lf 1008900880973856812) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832804045) (lf 138003608412254) (lf 14832804045) (lf 14832804045)) (node (lf 3260681) (lf 828752500516749320) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 828747003763834900) (lf 4630683653)) (node (lf 7046750217) (lf 954873081494143048) (lf 7046750217) (lf 7046750217)) (node (lf 128107132035209) (lf 1008922871206674484) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121032807) (lf 1130496975025029142) (lf 8121032807) (lf 8121032807))) (node (node (lf 647185) (lf 3285391) (lf 828753601907441700) (lf 647185)) (node (lf 4362477585) (lf 774704900767711256) (lf 4362477585) (lf 4362477585)) (node (lf 7449731143) (lf 7822338323837052616762) (lf 7449731143) (lf 7449731143)) (node (lf 7449976881) (lf 1103509463195516966) (lf 7449976881) (lf 7449976881))) (node (node (lf 954848892909928580) (lf 123151744958475) (lf 1071965575314260038) (lf 954848892909928580)) (node (lf 9224227824150620029098) (lf 774704901304713244) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2023647) (lf 954875278302806092) (lf 2023647) (lf 2023647)) (node (lf 9445854497302812360888) (lf 1130534361507938372) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6375596055) (lf 9060565044) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 8043645201829859950636) (lf 13624729795) (lf 13624729795)) (node (lf 193520556818512) (lf 1130500272620437512) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162391) (lf 7674638242969750470664) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1122439) (lf 3375437) (lf 882806691967041556) (lf 1122439)) (node (lf 102266125508746) (lf 1008918476045942860) (lf 102266125508746) (lf 102266125508746)) (node (lf 981897982156300482) (lf 7527109351664846848054) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16644907238) (lf 1130496975293464602) (lf 16644907238) (lf 16644907238))) (node (node (lf 1695903) (lf 3473785) (lf 1044936279626416164) (lf 1695903)) (node (lf 12282388643) (lf 1116987273641295896) (lf 12282388643) (lf 12282388643)) (node (lf 6510223439) (lf 1116994970223149114) (lf 6510223439) (lf 6510223439)) (node (lf 811059) (lf 1130534359763107882) (lf 811059) (lf 811059))) (node (node (lf 13745439023113) (lf 954848891969896476) (lf 8560226109981379395658) (lf 13745439023113)) (node (lf 4362592287) (lf 7822257242551085383708) (lf 4362592287) (lf 4362592287)) (node (lf 15101239497) (lf 9150566961834990714964) (lf 15101239497) (lf 15101239497)) (node (lf 1941693) (lf 1103509466953613406) (lf 1941693) (lf 1941693))) (node (node (lf 15100780689) (lf 954863185889493046) (lf 15100780689) (lf 15100780689)) (node (lf 117111747322053) (lf 9150539918246993887276) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913040483) (lf 1130534357481406472) (lf 6913040483) (lf 6913040483)) (node (lf 3391773) (lf 7674728314962298044424) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 828743704692031500) (lf 548883)) (node (lf 12013887651) (lf 954865384644313146) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 954865381221548084) (lf 44535120453701) (lf 44535120453701)) (node (lf 65428391780423) (lf 1130534357749841932) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 352267) (lf 3539291) (lf 828759098526138390) (lf 352267)) (node (lf 97318390243469) (lf 1035947767908483083) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301387) (lf 918834386655871030) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315742765) (lf 138001058660388) (lf 7315742765) (lf 7315742765))) (node (node (lf 1204243) (lf 100064886702087) (lf 8560226090190170095654) (lf 1204243)) (node (lf 100617327796375) (lf 1116994970222805016) (lf 100617327796375) (lf 100617327796375)) (node (lf 6107586627) (lf 1008911876761583680) (lf 6107586627) (lf 6107586627)) (node (lf 958565) (lf 134703329247300) (lf 958565) (lf 958565))) (node (node (lf 8043492070650799079562) (lf 94565113888775) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691421873) (lf 981870487385358364) (lf 106115691421873) (lf 106115691421873)) (node (lf 9224371956933029675210) (lf 136347495776356) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3285391) (lf 828744803935240200) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3277119) (lf 8781343810401557757964) (lf 1597587)) (node (lf 6912663591) (lf 1116994970222805003) (lf 6912663591) (lf 6912663591)) (node (lf 128107132035271) (lf 1008916274136809524) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407143297191) (lf 1103496267847827476) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552868493) (lf 3506533) (lf 891813891624452122) (lf 112711552868493)) (node (lf 3154468903) (lf 126450683117579) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898132620) (lf 1035927976967716918) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960551) (lf 138001058676774) (lf 7449960551) (lf 7449960551))) (node (node (lf 1220629) (lf 105557411430411) (lf 891817192172601406) (lf 1220629)) (node (lf 34638576115739) (lf 116554944118808) (lf 34638576115739) (lf 34638576115739)) (node (lf 1531287650685190164) (lf 981894677043822664) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16577781943) (lf 1130517868430622782) (lf 16577781943) (lf 16577781943))) (node (node (lf 86322065875085) (lf 116557292929076) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 7084369473998944649260) (lf 1597507) (lf 1597507)) (node (lf 6510338139) (lf 666607519493423112) (lf 6510338139) (lf 6510338139)) (node (lf 3244301) (lf 8781388844198808289288) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3260743) (lf 7010501419716539875348) (lf 13221568645)) (node (lf 7046832137) (lf 109957874253835) (lf 7046832137) (lf 7046832137)) (node (lf 50033081294923) (lf 1008926169741606964) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121032805) (lf 138001058545686) (lf 8121032805) (lf 8121032805))) (node (node (lf 385055) (lf 3457393) (lf 8560036937906308562980) (lf 385055)) (node (lf 12886352044) (lf 918820090991050776) (lf 12886352044) (lf 12886352044)) (node (lf 14966989007) (lf 9150503897146556252218) (lf 14966989007) (lf 14966989007)) (node (lf 7047094321) (lf 1130534359494672422) (lf 7047094321) (lf 7047094321))) (node (node (lf 116558702747780) (lf 126450682494987) (lf 1071971072872398928) (lf 116558702747780)) (node (lf 9224227823600260169882) (lf 9150359765465805717532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023575) (lf 981896876067078220) (lf 2023575) (lf 2023575)) (node (lf 2105595) (lf 1130525565549002822) (lf 2105595) (lf 2105595))) (node (node (lf 1564831) (lf 136347495333899) (lf 1564831) (lf 1564831)) (node (lf 15235375299) (lf 8265042159511796252716) (lf 15235375299) (lf 15235375299)) (node (lf 23623114832) (lf 1103489669972656136) (lf 23623114832) (lf 23623114832)) (node (lf 3293463) (lf 882806691161735176) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1122313) (lf 3490125) (lf 1044936278552674324) (lf 1122313)) (node (lf 26941055131685) (lf 1117004866834595916) (lf 26941055131685) (lf 26941055131685)) (node (lf 981896882577490058) (lf 8486340043499488362550) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16644907208) (lf 1130507970409906202) (lf 16644907208) (lf 16644907208))) (node (node (lf 3288473613) (lf 3219847) (lf 8781695104366632828964) (lf 3288473613)) (node (lf 837769598262853778) (lf 112155286732824) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510223433) (lf 900825485704495168) (lf 6510223433) (lf 6510223433)) (node (lf 2056437) (lf 1130507971886301232) (lf 2056437) (lf 2056437))) (node (node (lf 1269787) (lf 85768618082315) (lf 1269787) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 9150422815860589019164) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136354475966664) (lf 1117009263874310228) (lf 136354475966664) (lf 136354475966664)) (node (lf 7986864191) (lf 5460866824533992112136) (lf 7986864191) (lf 7986864191))) (node (node (lf 123158188507292) (lf 1008906381149601846) (lf 123158188507292) (lf 123158188507292)) (node (lf 7822338331541218279556) (lf 981879283881033772) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181492323) (lf 693631316280950796) (lf 7181492323) (lf 7181492323)) (node (lf 3522845) (lf 8191246156226359771144) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 7453151215494289850380) (lf 1138821)) (node (lf 3557138469) (lf 981886979388424203) (lf 3557138469) (lf 3557138469)) (node (lf 44535120453641) (lf 102261695397940) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608643271) (lf 1130493676355878932) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1400971) (lf 3342687) (lf 936849887629803542) (lf 1400971)) (node (lf 103915460010125) (lf 1117012562409111563) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 954863183674900534) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 1130514568150859812) (lf 7315693645) (lf 7315693645))) (node (node (lf 3422773267) (lf 123154362793995) (lf 8560172049193664806954) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 105560230330392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916739) (lf 1116998268758081600) (lf 14295916739) (lf 14295916739)) (node (lf 2007253) (lf 134704134553680) (lf 2007253) (lf 2007253))) (node (node (lf 1286173) (lf 1116987273641295883) (lf 1286173) (lf 1286173)) (node (lf 141300197744825) (lf 85769021325340) (lf 141300197744825) (lf 141300197744825)) (node (lf 9224371956382669815962) (lf 137999045009434) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3449251) (lf 8559964864919107715080) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 3408193) (lf 7453250294686092181516) (lf 872488965)) (node (lf 126455045701766) (lf 1008911878707740736) (lf 126455045701766) (lf 126455045701766)) (node (lf 128106595147913) (lf 1117002666804314164) (lf 128106595147913) (lf 128106595147913)) (node (lf 8781695141208057757862) (lf 1103509461987557396) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112711552966797) (lf 3424615) (lf 7674728324857902694426) (lf 112711552966797)) (node (lf 7449468967) (lf 136348770959460) (lf 7449468967) (lf 7449468967)) (node (lf 5436465227) (lf 8043645209526441345082) (lf 5436465227) (lf 5436465227)) (node (lf 16040902862) (lf 1103490771497566246) (lf 16040902862) (lf 16040902862))) (node (node (lf 46731190542357) (lf 112159514787864) (lf 909834889216999492) (lf 46731190542357)) (node (lf 1414164371814629402) (lf 119853479051288) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832804037) (lf 9150593976835685220424) (lf 14832804037) (lf 14832804037)) (node (lf 1693419988264583272) (lf 1103490773510832196) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12684861581) (lf 123154362794036) (lf 12684861581) (lf 12684861581)) (node (lf 5570617411) (lf 819749697295401004) (lf 5570617411) (lf 5570617411)) (node (lf 12913153249393756454942) (lf 1130488177992351752) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211535) (lf 7305658325498614562824) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074183301) (lf 3424585) (lf 6494001592850987663380) (lf 11074183301)) (node (lf 58827831877675) (lf 109958276907019) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979607107) (lf 123152013983796) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121032805) (lf 1103496267982045206) (lf 8121032805) (lf 8121032805))) (node (node (lf 1187979) (lf 3359091) (lf 7305703376888051138596) (lf 1187979)) (node (lf 1466419) (lf 85769020735512) (lf 1466419) (lf 1466419)) (node (lf 16040714443) (lf 9150539925943575281722) (lf 16040714443) (lf 16040714443)) (node (lf 1657384043480219696) (lf 138001058709546) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 84022336846697872777953286) (lf 85770967089180) (lf 7674755369545411149892) (lf 84022336846697872777953286)) (node (lf 12953559213) (lf 981870486713958428) (lf 12953559213) (lf 12953559213)) (node (lf 14966907031) (lf 9150593979034708475980) (lf 14966907031) (lf 14966907031)) (node (lf 2105589) (lf 1130517869235929162) (lf 2105589) (lf 2105589))) (node (node (lf 14966579355) (lf 864791193073483830) (lf 14966579355) (lf 14966579355)) (node (lf 46734412161093) (lf 8265060173910305767468) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821471) (lf 1103492968507588616) (lf 17248821471) (lf 17248821471)) (node (lf 3522841) (lf 999900281473581064) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4899086345) (lf 3342673) (lf 7674728321559367811092) (lf 4899086345)) (node (lf 26941055082509) (lf 1008922873824018516) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162635) (lf 8043645207327418089526) (lf 59928820162635) (lf 59928820162635)) (node (lf 61030076801099) (lf 1130514567479771162) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 5436219409) (lf 3441021) (lf 7674638259462424887334) (lf 5436219409)) (node (lf 1387172460461588500) (lf 7113965592) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123709085573325) (lf 918839883811356736) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056439) (lf 1130512369932877872) (lf 2056439) (lf 2056439))) (node (node (lf 50031738740763) (lf 1116978478823964700) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911309471) (lf 9150449837458353291292) (lf 105015911309471) (lf 105015911309471)) (node (lf 52232909840411) (lf 9150593986731289870426) (lf 52232909840411) (lf 52232909840411)) (node (lf 210014640652350) (lf 5534689829625983565832) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 2617548835) (lf 100064887078966) (lf 2617548835) (lf 2617548835)) (node (lf 954875284611965060) (lf 9150593961442522431532) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 57731139018789) (lf 1103473177566429196) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326247) (lf 8560199052099731406856) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 8781316788803793485836) (lf 1138823)) (node (lf 94569074278532) (lf 102263910334522) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259970569) (lf 981890277923356724) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407277777063) (lf 1103478675661520916) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 24740957921293) (lf 3473761) (lf 8560226081394077073430) (lf 24740957921293)) (node (lf 8707655931444491223180) (lf 1035951066443415563) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 8486484158687564480566) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906472108) (lf 1103509463061299236) (lf 15906472108) (lf 15906472108))) (node (node (lf 12013707411) (lf 94567328481304) (lf 1044936280431722544) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1008916274136809496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728659) (lf 918844282260521032) (lf 1728659) (lf 1728659)) (node (lf 8121147447) (lf 134705745166440) (lf 8121147447) (lf 8121147447))) (node (node (lf 156132597514260) (lf 102263641554996) (lf 156132597514260) (lf 156132597514260)) (node (lf 106115557171377) (lf 864785690750517292) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832853149) (lf 138001460928574) (lf 14832853149) (lf 14832853149)) (node (lf 3383707) (lf 7674539163777948139528) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 8191264172823892541452) (lf 1409392645)) (node (lf 2617548809) (lf 918844284206678088) (lf 2617548809) (lf 2617548809)) (node (lf 13490495625) (lf 112156897542196) (lf 13490495625) (lf 13490495625)) (node (lf 1908841) (lf 1130488178931875862) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980976582794) (lf 3441003) (lf 8560226083593100328986) (lf 7527046286980976582794)) (node (lf 4362477613) (lf 1117019159478976523) (lf 4362477613) (lf 4362477613)) (node (lf 5302214727) (lf 8043681238323460374586) (lf 5302214727) (lf 5302214727)) (node (lf 16040902862) (lf 1103496269055787046) (lf 16040902862) (lf 16040902862))) (node (node (lf 83418980732527781374738436) (lf 119855827861528) (lf 909835988728627270) (lf 83418980732527781374738436)) (node (lf 105015911276715) (lf 123152416636952) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827027) (lf 9150620998433449492552) (lf 1827027) (lf 1827027)) (node (lf 17249018089) (lf 1130517868833275972) (lf 17249018089) (lf 17249018089))) (node (node (lf 2080595991) (lf 9328951348) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 8043618180232095678508) (lf 13356277955) (lf 13356277955)) (node (lf 14967070927) (lf 1130494775062216712) (lf 14967070927) (lf 14967070927)) (node (lf 3326223) (lf 7305676339897124077576) (lf 3326223) (lf 3326223)))) (node (node (node (lf 73735) (lf 3244363) (lf 8191102047635353419796) (lf 73735)) (node (lf 90068884532267569981440010) (lf 954875280517398604) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 136347495727156) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 860233) (lf 1130534358420930582) (lf 860233) (lf 860233))) (node (node (lf 1302667) (lf 3375481) (lf 855785095276511268) (lf 1302667)) (node (lf 3959873587) (lf 954857684640038936) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125297862) (lf 9150566947541339553850) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974947) (lf 1130514568553513002) (lf 974947) (lf 974947))) (node (node (lf 10256632915856606773254) (lf 837755296490422283) (lf 8560289157077627813956) (lf 10256632915856606773254)) (node (lf 35738356244535) (lf 7084369465202851627036) (lf 35738356244535) (lf 35738356244535)) (node (lf 2040021) (lf 1117004865827848268) (lf 2040021) (lf 2040021)) (node (lf 2007277) (lf 1130525566220091472) (lf 2007277) (lf 2007277))) (node (node (lf 12953313437) (lf 918834384642424843) (lf 12953313437) (lf 12953313437)) (node (lf 55531042021381) (lf 8043735273822407524396) (lf 55531042021381) (lf 55531042021381)) (node (lf 1843409) (lf 1130525561388253192) (lf 1843409) (lf 1843409)) (node (lf 3277083) (lf 7674701293364533772296) (lf 3277083) (lf 3277083)))) (node (node (node (lf 900799099506311300) (lf 3473749) (lf 8191246162823429537812) (lf 900799099506311300)) (node (lf 11068532857727317475340) (lf 116555346771979) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388872717) (lf 8265042165009354391606) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355938164705535475786) (lf 1071941381562155034) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 11879456909) (lf 3359103) (lf 891813892429758502) (lf 11879456909)) (node (lf 65424633159703) (lf 100062672109592) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008921229322191048) (lf 954868680830386240) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056419) (lf 1130517867491098672) (lf 2056419) (lf 2056419))) (node (node (lf 85232590957989897410068490) (lf 837764092583575559) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935550622) (lf 9150485866255372320796) (lf 105565935550622) (lf 105565935550622)) (node (lf 1558297154224209946) (lf 9150621008329054142554) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 17249018049) (lf 828743704423596040) (lf 17249018049) (lf 17249018049))) (node (node (lf 6644129827) (lf 100064887128118) (lf 6644129827) (lf 6644129827)) (node (lf 12027736546106405347334) (lf 900819985864507444) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 107598678058756990325784612) (lf 1130500272888872972) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3260715) (lf 8560289124092278980616) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 286731) (lf 3522861) (lf 6124985642184786214924) (lf 286731)) (node (lf 11476983971) (lf 900822189384204346) (lf 11476983971) (lf 11476983971)) (node (lf 15503843527) (lf 100062672109620) (lf 15503843527) (lf 15503843527)) (node (lf 61029942616103) (lf 1130517865075179532) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1138699) (lf 3440987) (lf 828752501456273430) (lf 1138699)) (node (lf 95119232770189) (lf 1008926172627337306) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124496039062568972) (lf 8265060179407863906358) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 893035) (lf 1103478676735262756) (lf 893035) (lf 893035))) (node (node (lf 1450129) (lf 3506559) (lf 1071957877524906022) (lf 1450129)) (node (lf 105015777091735) (lf 981886979388424216) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008921229187940496) (lf 981890278997311552) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1728691) (lf 1130534360165761072) (lf 1728691) (lf 1728691))) (node (node (lf 120409073885339) (lf 981879286095626284) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926223028272) (lf 954848890023739420) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610245066907) (lf 1117015860944126048) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 8191020976244990836744) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3522875) (lf 7010456379322219577356) (lf 1335435)) (node (lf 11544076420) (lf 102261695397899) (lf 11544076420) (lf 11544076420)) (node (lf 128106595147973) (lf 918844280247222324) (lf 128106595147973) (lf 128106595147973)) (node (lf 127008828350631) (lf 1130507970007253012) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000834017446539126980612) (lf 3391845) (lf 7674611231267590848538) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 1117015860944044043) (lf 3288719399) (lf 3288719399)) (node (lf 8707854109071898132676) (lf 9150593966940080570422) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960495) (lf 1103478676869480486) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013756563) (lf 102258473893899) (lf 8560226095687728234544) (lf 12013756563)) (node (lf 136352328261814) (lf 1008918473160097816) (lf 136352328261814) (lf 136352328261814)) (node (lf 1531287650685304900) (lf 9150539933640156676168) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2040055) (lf 1130512370872401982) (lf 2040055) (lf 2040055))) (node (node (lf 10537361549) (lf 109955995041803) (lf 10537361549) (lf 10537361549)) (node (lf 17248559289) (lf 94564711301164) (lf 17248559289) (lf 17248559289)) (node (lf 14832803997) (lf 138004682154094) (lf 14832803997) (lf 14832803997)) (node (lf 3326217) (lf 7010501413119470108680) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 6125057704176870785044) (lf 9463472261)) (node (lf 3288637449) (lf 981894675969933323) (lf 3288637449) (lf 3288637449)) (node (lf 15638012041) (lf 116554944118836) (lf 15638012041) (lf 15638012041)) (node (lf 7047274569) (lf 1103478675795738646) (lf 7047274569) (lf 7047274569))) (node (node (lf 385035) (lf 3375473) (lf 7010510435711887654948) (lf 385035)) (node (lf 532529) (lf 837755296490422296) (lf 532529) (lf 532529)) (node (lf 7449862223) (lf 8043699252721969889338) (lf 7449862223) (lf 7449862223)) (node (lf 7449944145) (lf 1130531060959739942) (lf 7449944145) (lf 7449944145))) (node (node (lf 116558702747794) (lf 9060515864) (lf 1044946176573243466) (lf 116558702747794)) (node (lf 9224227824150620029082) (lf 6862963500321660567580) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826967) (lf 9150539935839179931724) (lf 1826967) (lf 1826967)) (node (lf 2056411) (lf 1130514570432561222) (lf 2056411) (lf 2056411))) (node (node (lf 6375858207) (lf 7113965579) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 864785693166534700) (lf 14161600707) (lf 14161600707)) (node (lf 23623114846) (lf 134702523547656) (lf 23623114846) (lf 23623114846)) (node (lf 3211543) (lf 8560081958509419560968) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1237127) (lf 3391821) (lf 891813891221798932) (lf 1237127)) (node (lf 837764100167843978) (lf 112159514984524) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8043708269824413548682) (lf 8043618185729653817398) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15638249672) (lf 1130500273828397082) (lf 15638249672) (lf 15638249672))) (node (node (lf 927828394321723526) (lf 3506553) (lf 7674728330355460833316) (lf 927828394321723526)) (node (lf 12282388627) (lf 102258474123288) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 1035930175990972474) (lf 53331750395977) (lf 53331750395977)) (node (lf 679987) (lf 134702523875376) (lf 679987) (lf 679987))) (node (node (lf 1261021641035644936) (lf 954848888546885643) (lf 8560289163674697580624) (lf 1261021641035644936)) (node (lf 4228341815) (lf 8043618171436002656284) (lf 4228341815) (lf 4228341815)) (node (lf 16711950549) (lf 1008922871475208276) (lf 16711950549) (lf 16711950549)) (node (lf 1810621) (lf 1130534363252768862) (lf 1810621) (lf 1810621))) (node (node (lf 15101075613) (lf 981884783385329718) (lf 15101075613) (lf 15101075613)) (node (lf 112713432342661) (lf 8265123224305089069100) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181475939) (lf 1103463281961631756) (lf 7181475939) (lf 7181475939)) (node (lf 3440925) (lf 8191237149027105013768) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548899) (lf 3473717) (lf 7010429357724455305228) (lf 548899)) (node (lf 15235113123) (lf 954865381221548043) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 981886979388424244) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029808136231) (lf 1103464382010146836) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 614411) (lf 3211615) (lf 855785094336987158) (lf 614411)) (node (lf 130304007577765) (lf 119853881704459) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 9150503894947532996662) (lf 130306155323595) (lf 130306155323595)) (node (lf 893029) (lf 1130507971080994852) (lf 893029) (lf 893029))) (node (node (lf 1543675923) (lf 100064618266635) (lf 909828291207708714) (lf 1543675923)) (node (lf 105015642742935) (lf 954868679756480536) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107586579) (lf 9150593972437638709312) (lf 6107586579) (lf 6107586579)) (node (lf 958549) (lf 134703463465030) (lf 958549) (lf 958549))) (node (node (lf 8043618172539944263818) (lf 94565113888779) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575613) (lf 9150566931048665137180) (lf 12953575613) (lf 12953575613)) (node (lf 9224371956933029675162) (lf 1117019159479009382) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 7231799291609604079624) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 3309887) (lf 828753600296828940) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 1116994971498381370) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614601) (lf 109957874253876) (lf 114912455614601) (lf 114912455614601)) (node (lf 135805189808295) (lf 1130517865612050452) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 95118293049477) (lf 3539301) (lf 936849887898239002) (lf 95118293049477)) (node (lf 4228243499) (lf 7114358795) (lf 4228243499) (lf 4228243499)) (node (lf 8707854107422429315212) (lf 1116992771199942710) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 61030076833839) (lf 1103486373450989606) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 29139004465171) (lf 109960223064088) (lf 936853188446388286) (lf 29139004465171)) (node (lf 34638576050203) (lf 116555346771992) (lf 34638576050203) (lf 34638576050203)) (node (lf 14295916741) (lf 9150566955237920948296) (lf 14295916741) (lf 14295916741)) (node (lf 2023607) (lf 1130525565012131902) (lf 2023607) (lf 2023607))) (node (node (lf 10537312397) (lf 116553870114827) (lf 10537312397) (lf 10537312397)) (node (lf 4765294659) (lf 8043600165833586163756) (lf 4765294659) (lf 4765294659)) (node (lf 6510338127) (lf 1103463281693196296) (lf 6510338127) (lf 6510338127)) (node (lf 3260685) (lf 6494001586253917896712) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 7453223277486374420500) (lf 10000375941)) (node (lf 1333122667527831560) (lf 1035937874518523976) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 50032947060803) (lf 119853479051316) (lf 50032947060803) (lf 50032947060803)) (node (lf 7047258185) (lf 1130507970141470742) (lf 7047258185) (lf 7047258185))) (node (node (lf 647199) (lf 3482023) (lf 7010528450110397169700) (lf 647199)) (node (lf 11879678096) (lf 981870486713761816) (lf 11879678096) (lf 11879678096)) (node (lf 16040730831) (lf 8043735281518988918842) (lf 16040730831) (lf 16040730831)) (node (lf 1657385143260479568) (lf 1103478677137915946) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1237015) (lf 7113736203) (lf 1071984267011932264) (lf 1237015)) (node (lf 12953559227) (lf 837755296490618908) (lf 12953559227) (lf 12953559227)) (node (lf 14967005383) (lf 9150566957436944203852) (lf 14967005383) (lf 14967005383)) (node (lf 2056429) (lf 1103509465343000646) (lf 2056429) (lf 2056429))) (node (node (lf 1826975) (lf 136348770959412) (lf 1826975) (lf 1826975)) (node (lf 8338874188302428700867) (lf 900814490185564204) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321425) (lf 1130511267736879112) (lf 15101321425) (lf 15101321425)) (node (lf 3326231) (lf 891813890416492552) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1677795333) (lf 3178833) (lf 1071957876316946452) (lf 1677795333)) (node (lf 26941055131661) (lf 981901276059746388) (lf 26941055131661) (lf 26941055131661)) (node (lf 981897982089117834) (lf 837769593363054646) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030211084363) (lf 1130511268944838682) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 5435957261) (lf 3375485) (lf 828755801064947750) (lf 5435957261)) (node (lf 1387172460461703204) (lf 116553870114840) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53331750363153) (lf 9150485886046581620800) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007267) (lf 1103489672657010736) (lf 2007267) (lf 2007267))) (node (node (lf 32437673631771) (lf 1035913683047514123) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691405495) (lf 7822284264148849655836) (lf 106115691405495) (lf 106115691405495)) (node (lf 1794139) (lf 9150621005030519259220) (lf 1794139) (lf 1794139)) (node (lf 7986733119) (lf 828739306377019400) (lf 7986733119) (lf 7986733119))) (node (node (lf 123158188507280) (lf 1008906378532012043) (lf 123158188507280) (lf 123158188507280)) (node (lf 918844288368394372) (lf 9150566939844758159404) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15504007363) (lf 1130488178260787212) (lf 15504007363) (lf 15504007363)) (node (lf 3227943) (lf 8560181037701221892104) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 7674512144379207122956) (lf 1204357)) (node (lf 6778363941) (lf 981886982677020730) (lf 6778363941) (lf 6778363941)) (node (lf 57729259986953) (lf 1116994970222805044) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608643239) (lf 1103473178103300116) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1663115) (lf 3375457) (lf 1044936278686892054) (lf 1663115)) (node (lf 130303739076749) (lf 1117012563684425818) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849485) (lf 9150539923744552026166) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693613) (lf 1103496268921569316) (lf 7315693613) (lf 7315693613))) (node (node (lf 5570256915) (lf 85770966892568) (lf 855785096081817648) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 1116998268757737496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916691) (lf 7822338331533634011208) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 138002669437008) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 1116987274916986924) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575601) (lf 1116978477548732444) (lf 12953575601) (lf 12953575601)) (node (lf 15101305051) (lf 137999716098084) (lf 15101305051) (lf 15101305051)) (node (lf 3482023) (lf 828747002958528520) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 909828289194442764) (lf 1409359877)) (node (lf 1035927981061849222) (lf 1008911876090232843) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399365) (lf 954875276826345524) (lf 14027399365) (lf 14027399365)) (node (lf 9076843046387410583718) (lf 1130531059751780372) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 6346382602072256233604) (lf 3457383) (lf 8560172040397571784730) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 126450951569419) (lf 7449600047) (lf 7449600047)) (node (lf 5436465223) (lf 864793390150582330) (lf 5436465223) (lf 5436465223)) (node (lf 1958118) (lf 1130512369261789222) (lf 1958118) (lf 1958118))) (node (node (lf 46732801155093) (lf 116557292929048) (lf 936856486981271620) (lf 46732801155093)) (node (lf 1414164371814563866) (lf 119853881704472) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832803989) (lf 109958277136456) (lf 14832803989) (lf 14832803989)) (node (lf 206716307161204) (lf 1130512371275055172) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14832345229) (lf 123151745187851) (lf 14832345229) (lf 14832345229)) (node (lf 6644359235) (lf 9150404810258172526636) (lf 6644359235) (lf 6644359235)) (node (lf 15101321435) (lf 1103472077786349576) (lf 15101321435) (lf 15101321435)) (node (lf 3244303) (lf 7674593206973476683784) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 828753600833699860) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 1117002667811340360) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 123152416636980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047258185) (lf 1130517865746268182) (lf 7047258185) (lf 7047258185))) (node (node (lf 1187975) (lf 3391859) (lf 7674638258362913259556) (lf 1187975)) (node (lf 3691421747) (lf 1116978477548142616) (lf 3691421747) (lf 3691421747)) (node (lf 14966972615) (lf 981886980059775034) (lf 14966972615) (lf 14966972615)) (node (lf 974965) (lf 1130507971483648042) (lf 974965) (lf 974965))) (node (node (lf 10256524826167014998022) (lf 85765396856843) (lf 8560199085085080240196) (lf 10256524826167014998022)) (node (lf 12953559197) (lf 85768618278940) (lf 12953559197) (lf 12953559197)) (node (lf 1108007568218308758) (lf 112157300392012) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2105581) (lf 1130525565817438282) (lf 2105581) (lf 2105581))) (node (node (lf 12819095703) (lf 864791188308672523) (lf 12819095703) (lf 12819095703)) (node (lf 55530505183301) (lf 918828888695078956) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305041) (lf 1130514566271811592) (lf 15101305041) (lf 15101305041)) (node (lf 3162395) (lf 1044936277747367944) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4899151881) (lf 3375445) (lf 8191237155624174780436) (lf 4899151881)) (node (lf 59926403915789) (lf 116554944118795) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921869) (lf 8265006136212335362102) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076801067) (lf 1130517866014703642) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 10035389090457605734408) (lf 3473789) (lf 8560081975002093977638) (lf 10035389090457605734408)) (node (lf 1499191) (lf 136347495333912) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 918839884214009920) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023651) (lf 1103492971191943216) (lf 2023651) (lf 2023651))) (node (node (lf 85231410240267290920763402) (lf 94561490010123) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144299327646) (lf 7822320292945868685340) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 50033349713947) (lf 119853881786458) (lf 50033349713947) (lf 50033349713947)) (node (lf 210014640521278) (lf 6051198663690790535176) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 2885984291) (lf 1035927978913873974) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 94565114347564) (lf 1630279) (lf 1630279)) (node (lf 59930162274341) (lf 1130494775330652172) (lf 59930162274341) (lf 59930162274341)) (node (lf 3457321) (lf 8191291192222633558024) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 828744804203675660) (lf 1204359)) (node (lf 11544076450) (lf 1035930177937129530) (lf 11544076450) (lf 11544076450)) (node (lf 57729796874249) (lf 1008911876090232884) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805324288199) (lf 1130500273425743892) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 24740957888517) (lf 3490145) (lf 6272631660065350516762) (lf 24740957888517)) (node (lf 8707709976289488486540) (lf 123154362876000) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 981884781439172662) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 1103512761596231716) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 9060122648) (lf 1071957878195994672) (lf 14161191059)) (node (lf 136902151184567) (lf 109957874253848) (lf 136902151184567) (lf 136902151184567)) (node (lf 14698569923) (lf 9150503904843137646664) (lf 14698569923) (lf 14698569923)) (node (lf 974951) (lf 138004280049768) (lf 974951) (lf 974951))) (node (node (lf 156132597514252) (lf 102258474123275) (lf 156132597514252) (lf 156132597514252)) (node (lf 12953559225) (lf 900814488306352172) (lf 12953559225) (lf 12953559225)) (node (lf 15101305045) (lf 138001997799494) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 8559982879317617229832) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 8781559983183671934988) (lf 2483134469)) (node (lf 7046750245) (lf 918844284475113544) (lf 7046750245) (lf 7046750245)) (node (lf 128106595131529) (lf 112157300195380) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274597) (lf 1130493676490096662) (lf 7047274597) (lf 7047274597))) (node (node (lf 7527046286980775231620) (lf 3457387) (lf 8781587012478017601562) (lf 7527046286980775231620)) (node (lf 3288702993) (lf 1117019160754192486) (lf 3288702993) (lf 3288702993)) (node (lf 6375989323) (lf 900822186766958650) (lf 6375989323) (lf 6375989323)) (node (lf 16040902862) (lf 1130517866820010022) (lf 16040902862) (lf 16040902862))) (node (node (lf 117108525670547) (lf 119852807421963) (lf 936857586492899398) (lf 117108525670547)) (node (lf 105015911276699) (lf 7114358808) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728711) (lf 1117002666804592712) (lf 1728711) (lf 1728711)) (node (lf 141303956185273) (lf 1130525565414785092) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 4228112411) (lf 126452897726516) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 837764095804915756) (lf 13624713411) (lf 13624713411)) (node (lf 14967070879) (lf 1103475376321282056) (lf 14967070879) (lf 14967070879)) (node (lf 3457297) (lf 8560054936911655288840) (lf 3457297) (lf 3457297)))) (node (node (node (lf 188423) (lf 3260747) (lf 8560036929110215540756) (lf 188423)) (node (lf 102815948431523) (lf 981896874993221643) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410416455883) (lf 1117019159478976564) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121032777) (lf 1130493676758532122) (lf 8121032777) (lf 8121032777))) (node (node (lf 1695883) (lf 3408249) (lf 882806693040783396) (lf 1695883)) (node (lf 3959840803) (lf 981879282806915096) (lf 3959840803) (lf 3959840803)) (node (lf 1712209) (lf 1008908577824047162) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 1130517867088445482) (lf 974931) (lf 974931))) (node (node (lf 12282159251) (lf 864776894657298443) (lf 8781695121958818873412) (lf 12282159251)) (node (lf 4362592315) (lf 8043600157037493141532) (lf 4362592315) (lf 4362592315)) (node (lf 1843401) (lf 8265123246295321624660) (lf 1843401) (lf 1843401)) (node (lf 2007261) (lf 1103509466014089296) (lf 2007261) (lf 2007261))) (node (node (lf 15100797085) (lf 918834388870463542) (lf 15100797085) (lf 15100797085)) (node (lf 97926090784102505085681668) (lf 8265096202707324796972) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2105569) (lf 1103509461182251016) (lf 2105569) (lf 2105569)) (node (lf 3293467) (lf 8560145008904202862600) (lf 3293467) (lf 3293467)))) (node (node (node (lf 900799099506311300) (lf 3490133) (lf 8560181044298291658772) (lf 900799099506311300)) (node (lf 11068532859376786243596) (lf 1117009264881107028) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12249124497688531386436) (lf 900819987743703094) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13355938164705535475754) (lf 1130534358689366042) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 14026940557) (lf 3383707) (lf 909828290939273254) (lf 14026940557)) (node (lf 11437512784544503578662) (lf 1116992771199516696) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8265082710607389065360) (lf 954868681233039424) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056403) (lf 1130525564072607792) (lf 2056403) (lf 2056403))) (node (node (lf 102815008792731) (lf 837764092583575563) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015844192414) (lf 7822338307344378200092) (lf 105015844192414) (lf 105015844192414)) (node (lf 1558295504352788506) (lf 1117012562409242714) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 17248821441) (lf 7010429355525432049672) (lf 17248821441) (lf 17248821441))) (node (node (lf 11208532131) (lf 1116992772206690358) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 981884780365135924) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 107598678076771388835266596) (lf 138001058463756) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309867) (lf 8781695088973470040072) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p38704 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d406952f385de482419a52f191fe2072977c1090bba07ba976d25f1cc14bae072837ea5d31d1c04b91e108d6380c2488f4aa5cf09b46f952e580924752971c6a919594b863a487010dea0734933831906fd4b7e75d860f1e8d4b7647687aaa3131ba43a5918911a94b6e3ce8776a5b345d445252d79e9615547ae525b8dd2496c45252d580a202da969c8ed0ff14b463d988eb0f514b3e0488047016d4b363a486a319cd01f6033807d25971d4c3a892c9808e01240dc525589924952963c4c1098a3d1a3c8c85101a61e443de47898f124b163db80d2a5871b2c76f52c181a60fec3db92bf91b6212a95ec06100c63ada95dc1f304d14ae630792b4a4ab02443a39254a56f06bc0f452b587660ffa958d22b251f00ac1344ee98e920bdc1bc83931dd149ee77c91e11de9490e0499242a4b347847a64dffa51e49ec92c92671bfe3b52957c7c902a94a36086811324be39926ffd2af249a4a3c933927b0e9207341bd837f05ee0c3c9468dfe888b012c222528d9c9a01a494681bd0226017c076826f0562023495892b501ce12cc95052b582124ace3658f16a563025c4c886791e254a360348e6b245649ac00b802b03c601ec10e928ca55f499c77452ad809201ea955c0970992039a952d2a501a54aa646d87c8a54f1f2446d87b6a54b1ee4951d1d102a94a3e941928ea543034c3db87890f92057294fc6cb1bb54a763658e56a5371b2c73b5299837a070472c529781160234732528f839a4a3a94ace67037a392291fc091035e48fa3e2c8eb0f894a3e3a4837f060a4a3c023928ca48349043cf529380d20c141195291918a1f72947c0690e920dfc18280fb00f64a36746928b9dd2091c6e452898e920e441828378a49b07343a4924d06f54a1e1208ecca50b069c935528380a24a060ff8222a4ff49bc93d527d91da1f6293dc7530e9e1d2414f9279854649ce04a9272a4ef0a8c939c20104d1468e238874723c212542488f531e8a3d8c03184b7075e10349398f6709a617042e191a2a4eb23ac4235273896e018c0e0927181a61edc42fc78910960fe23c6c7d90f0b23b43da400382f21f643ee87850f1a1ed442f80d30006115a937c1cd0e9249b61cb837aa4d71d243a392698126063a91cc7010dea019c03483192471499e3a481cd07260dea932c0d324c71edc3c487c902ad498607c807aa4bf074c915525d8232058a3e0c8ed0f81496e47f88d4a4b31d2492bc09504c94956248846aa38f025c8e3478f8f1e1fca929c04700f54946480924f91e622ea926c3931e45492e1838162a4871d243a39242844f46647b3421f843e006411352498e920c1c923c39306f1491604992438242064a920c8eb0f6548fe02780b6a47b1d1c26184bf24773d4c8f08f5aa4731d24070837ea46f03641bf523583fe08ca919c5390291233636887978f2e2332918c04d00fd48be3ba879d91fa1e74477c8ef0e9548b6080807aa4571d243a391f18126064a8bcc71922f1206e276865923e11e6e3cd881a8f270cd440e881f0f3a1e4c40488dd102e0bbc39a823f05fd4826904881c8f33082410587088e6f14a443f87370f32239a914c0ab0961489e0b9819ca44b23743ce88fd24471c643bb522191be487e479880a8f2b23843ca88370705482e3a585c9241623c290ec83b0709486e1ad8384a433081401852178f3a20ca90ac7210eed484e3ce883307094846419881591fe2052907c5c5241b21e4905c8f31131203640683850f2a20da904c8ff1011481e17891c98e96472440652058e161cda46cc8d90dd1480e3f3887b91c621ea3e9c7990fa5480602a8220a3ff21dc441c8ff110547f63a4834706920ba413151fb8fce47e6471880ca3ef00ac01685f2a3eb0d5c3b451f38ee61b3c47e88ff118d47c639991ef8b8a141e47088e3113513f627e80db0a0d47b6390836105fd47ae8ed91e9812a080413151e78aaa153c09551e580ca040c03d51e380ca111c040519f878a467a8f0c09709a20f1423751df8232050a8eec1430056088a1a5c74906a20d2a8edc749069547661aa8768a3af036c07281eaa3ab0194080807ca3a721348e8c8c50f95473e20486150c3e1c228e6c0df01c600c28e5c74b1152472647188f4840b080c1028708a38f134c23751c58e8615b28e1c0650212110c03e51c18202072c0f451bf89b6039a8dec5a1095946ee2d685c8a37304040e581eaa36f04048dac06500f546ce0808065087a01f28d8c119028907c62d084b083db07c406c81eca35f2f2c1a88cb8888b0194222807ea35b174c8d5c4cd0a0946a6032843f887e01fa8d3c107234b0e8c16851a387f24686278884711d621ba8cfc09709a2119a2edc5e10bb61da28cec4cd0a0a03642e0519b9bae15d46ee5195812e0efc8ca5199839e465e2e984cd0b8110be03284cb085e102221cc065020a10e403e51958916132423351938e960e0c47888f3106946462d483590ed1463e2d48768a31b15e48c5c74b1106462647f88eea30f1a2c2288680a30b1c2c39a85fb11be229e47988a6a3071a6413c91818e96201446788f6a2ff16843b445818b6616042608772a2fb11442bf517b8e161c6431b863b0c7a1a7c8bcc73522ef1dd446e917591fe23f28b9c70b22e31c7439b45178a2a145c018516f8d2211fa8b6c2c30d2609e2399c70b0e6545ae27484ed1aa9) (ReplayFast.packedGroup 6 0x49bc73340819cd61bb472f80811b6a2c2e02591b690174d4c41b40818102202c3c98749182a308c57a835f02ca39b41838e3c8103202c7358329161602046da4b0b8dda202c3c9832915aa059471e83090e8639841228e7a95ab1d245858b1506be4a8a376c80b0f261d2463c8e6b065202046da8247047a399c7309289061239b471e816516160d7c58a4081825a1d4437686ff00ca338456a853b0ad201340404ce180ca1d4c3a881b92596498263cc80b0f261d2460a8c231cd60d7c1948e6d060a398411f87431cf5253e0328c789017202c6da80651cd6253c72f83a31cce092473d8c798202111c041494f9016253c6da4b2f840e09a24a7cb2f236d202e3c98e6b063e04b46ca874918f22c2c4a78af51686202c47988df0cb64daa405c2d900ba36543c982f71016207c17783350672084c10a823d06d20dac12c8e610ff60c2446d8e3d0f924bda63cc1651c7a0c241d18b879cc209047334b2f825a1d4c3a886ed0dfe0164028853b03722b5457a8c49026a2d6256acad5026604dc5c34ad5965e04e456a4a25882239ba39ac73513f31d2c46f88f311e11fde40788cf0fed1e4e4fc8a2506ce1e4a603c0d3248201e24fccc0719c21e4c51289f926764d0c63c8e13039248ac0158e230746387c12082331c3131e63c98a2518f2301c4fc933b268605949a683a31c8638f473381cb048209340b18e611cf600ac2a382370c3a4d02721d243039248ac724802b048208cc7214c07980e1e4c512836b06d227f43a38c9f13f64cec9a187491b6a490c0e4922b250a36cc0c7810d1b56079c65285ad1b9237741d185c11b8a12cc07692a0980f33845128793020227e43a886ed0dfe31e403d804b009a14ec6548c07192a086409b8e1499c31d1c3a48ce101264d524fcc36713f133863c9933b2686338498fcdb51c230194024922c99c339ac1d18e67049a39ec3a1832498f30d9c57e4b6b80ce3382512c749144a31e47088e3d16d6338608c8cd38396058a5b5cc791c2238f45b585471cf12dae7088e130e8e1d2466d879326764d0c2d68ce1161615640f38cd3026a2daa708d24318f21e4c708811b245603940ea8e590ee248c635d8e5c9c2331e4708855d064a4d32708c74919a6490c63c8e11182a1d2409b8b0a8e6f1c2c28587368a0f141c2e34c798e9231bc3c982fb144a4cec9a1835b18f248c47358e131cc20e8c9a38e67263e08cc6da81ff048e397a918c74914521d1c9189355823606940c8523198f238643a48a2514521d1c0e48193005608ca63cc749182a2c2c51287530ea21bb43a686ff025a059409b8cd30a7615742ad83250756372408392308f271e4c63c8e6d1e160c841d18749182a1d4c3a78eed26ce07249428e8f054608545df4c798e920de499a9354903b1d241c883788f2720749ae879326da0e4c63c536d903a1d2499a8e6a903b1e4c6038d9d0f260b6419a881d11fe2024177821919514dae38c8734a6d300ac00b8222a6cf024c3a987470e9e1d2415c81c903264a140158017043a09a414f52b1a5623aa29b0c8f311091e4e16e879326c21c4419a881d104e23fc41f880912120bbc10c8d8d242a1d1c6bb85ad0ac236029b2c69f0c654d863c98c6126c648549b08900a6c71d1c62885ad0ac2315a3c9c7210e161e4c9af873511be4d86479881f26594d7e32a8c5a8f271c2c16e8792a6bb4d749acc2dd26b14d76603935b85b24d669098334a6af0b1c1c15213a42620729aac3931cd54d4e47188e0a6a31eec069534f9cda490c727534d9c9a4d2e9218e6a90f323cc43c53498e220b64178533d82064ab299dc3810e924cf499d53438e924d0a9a3ce7f1cce1d1c3b88e79268b466494d5343a67a32da9a0ce7f0ee239e299fc3911cd54cf61b3835f18f1485e1c1921710394cee1b08c6ea6730b64177533781261d24132533583a60dfa999c25107464a149738dfd04e23a22921c1d124854cbe04987470e924cba998c0930e8e1d2401a80371c02389c997c11b035a0642996c2dd06ce0cd291fc0fb247d4cae26786baa62f1c2c16c8335103a23fc46e8734a567399433c8e749e3f0ae498b8dff249a499c756823b0482090c7468dc91e3e040422292b2a62f499c9958ead047609047468dc900964c5a8cdd19b1b694cae3a481cd06fe0c3c35b86f50dfe18b4994c557264f136c35d5325899e039a991c2a5054e3a92990c4db0b814a3602f8ee1251a07140ae531f80924c5a98ed31306fd3a0e1238e82a63703e496753198236497a951c71125454c5e032807b262b036c35d524b80ce075c925531381ca1aea988c4b30d754bce00b922ca5470b6497946b3a5461aca97bc1550226043c70946b380c21ee43f880d30d6608ba973d2f725ce37e28f1c04b23c54c3e3a38edd23c23b6a986cf5523323d5a985c1f90c1e08ba984c8db0fdd4c1e7228e1b1b824c160b28154a60703c40768daaa60308ec1208db8a5ef09d41378e848f47236c3d152ed8e8e375c8f08dd2a56349246ff92b125ee49343a38e4325da0714761919925ff1b2c75f52b18e92021c045808d1cc23a940e992b0a5ef03a40788dbd00ca4bda976cdff1c864bb492692f905561d241c9837905ee4a8297ec05f02ad4bee33c8ebaa5f31d1c26084c51d76478475b52a180be4a8297bc0f101da36f49298df6a5db043408992eca5eb)) (q (ReplayFast.packedGroup 6 0x23b43ec87f910b64f349bd8747279a47849e993cb278e044c0be832f066236747978f290cf2117422d800f07720eec3b5938904b14f2e72e93cb1e654f4e76b93d19dc24f3e3b88ee4a79b394476d8f272797044c9e4c32f02f94f1e7278e5326d611729e2d2891da94de63b893788f7b1ef406953b3a65e07240a78e85252e06ec072805d0e8e07340e793b527764ecc9be80d30f6a23b43ec87f910b64c4c9df91e1278236949c6c7711ead369619786790aea15dc9b5825b04ba11646d2876d27194f0e72c85751ca54f067b3857524754efe7a987711e994ef672e84c11ca54ede7428edb26f64eda9ddd3bb055e0ac4793937b1e654eee7428ed71db64dec9bb53b991b61e1a9dbd30f09823b929d7d377275d4df607287470d7648f47a6937d255d48ee3a3923aa76b1d1c7938f2f23c215d479453b3a61e15d477053b18cf23ca29d7ced705623cca9ccc46f27320efc79253ad8a7215b29d5c47108d54ea60b28156a74f0364167436d84720b2c17b838106d94dbe02e80d30f72231441687b711b6212c3da88ed0ff210441d783fb0c0608d411c81f305ee095c9b7836c9c6739647198e090226065c0bb53a5829e3a140e493a3831e4e869598e7e88bb19e422e5377855e4dda9cfc5ab273b0fdc9cdc6f50dfe155a9ccc7b711b6212c1d6802f00ba10449ba83faa72f0bdc119539588de3b729c9d2891e354e463d18872a71b07f40fd93898d3246229b5c2af065e0034007817d08aa0972997c3f70dea1bfc0e581cf0aad4b1e3c883fc944b0eb41df8a2507f14abe8f08f56a4b3236c9575231a58e3d4c25e8f5a9cf71ecc0694c77a4aa3ca2634d37f05523b5a5aecf030c363bd257ccaf9056a0adc7584af99d9a0acc79949d7a4b23d5a3f9c7711dad0b4e33c8cda829f072c0a780e52462053c0e78e590ee24b84727414fa65e31a43f9814f0e021bd41ad831d05f60acc0e481bb01ca0174120823d15f239ec7358e671cbe0e8c70a82d313ae4dac7324af9847a090417d82b3039e2be49c48f1b07463bfa57ccaf9065e49cc74683a3270e05cc2d68b5d03be31da746ced51c2a3a3257cc7470e922be463347f3a65e1fcc1208f0b1dda0e8c9c6538f8cf23b5a634cc6907024cbc0a7824125c24e3606c82d11dd9235e47988d70dd11fce0a792e08f9b1fcc44987cd02b931a61c0932f029e1c0437a835b063a31a40e7938981b209041688efea6e707e4197826b04ad39ee0e78e7898d30bec9b982b3029e072407286f50e921bfc2d593890ee20d7c2d68e7f18d21afc2ab861b0806177473d8c63083e39da9c5c5dd085614129c4d37306be2be6089808b03761d242d985ad254231a42af8af900e6318a9c2c36126e54cbe0729385265d4e1e3a3874918ea0d9c65a5385839e3b0c0a792e10ee23ac2352c6a5193d4e0e197836ca7033b9470a8ea0a6ff0abc1528eeca6fb039425e84c11e9a3d9c9bdc62d0d7d4de633c8f56a65f1aec7664e19806a00dc6fb932f1c314dde15b8ee4a6eb180c11a523d898e48f29b9c7470e920d7c633537181b20b429b7c38104d60b2a169c0e901d637bc1d1828d05a54db699d8cb68f0b004406987850f051eee3dd82570fff224c3ff52738e923a249398ed0a6d707e49b5836d065e1dc435d8e7ea6d720ac41788db11261fbc3dd822f01a6180c26386bd24794d9e9b38e7e9c2b080470a5367865e3b92949c1bf01164a4a9b1c22326bb080414f53559062214299fc39105a14cce048874905060992951c1af23bd4a4e1b68177105e224c3ef527fa5a2034a92fc051050e080410e52358f6a034a3c6c32f01a61e340bb52179da20cbc7764e85812a143a71fc80b071138563a480950502099a597c1ff252523f602e80eb11f92b560b28e2291fb028c03c88e18f461eb2442c069246916060e9837a8a1b023412b418f8f2602040c7924301261d4c38086f50e9e0724942927f0a1a0c5a1b4c70b26d5063e2c083691d1a020492183690b0238fc04987470e9207240c781a51c2a059404081c9266e3a1457a8ae326662b522c0c0810f26160410e92430e021bd401581ff24be0c7240fc2bd0711160604987470e92005c0e481928a1b0c7428791a7053d0dae1af838286d3092c2c0870b26d623844718837048e0844040924301261e4c03681c9165e48ac942802b25164cdc1b482150712308c99983a31da10da6040809304220724942922b00564a2c3a3874904961604385936b11ba23fc47e88df11e6221440f8719007201745d48bed131e2efc10982d9066a0ce41b5836904b214340388ae28b03091c10880812486024c3c9806d0e920724915928500562cbc90b821525162efc5fd8581063e2f22945c7530e9e1d2413482a0a42f1e4c3a48c61182a4d8c18f8c2307120d7c41a883d11e620fc40f8909066a1b843bb4b2f8e021bd418b926f251516061af92168a1f1d24597450d8ff61fe446d88ed0f0e1ed406985810a1a143c008521785b24a8c19a8247242d4c7e479881ea5ab23143fe4e1380aa088a040c0811c264c7c96a8e670102384c12382411cbe3984940c05525014cf6032933ca5ab365499f8d950f261c0437a92d5268f0e8c18b52d59b2a1e4c38086f525aa4d0e1d18314a5ef1d0c19452d58f260c24735524190ea390e41887b09b2b041c1684c79812203f414692d48ddb) (q (ReplayFast.packedGroup 6 0x53c9d2942327ab49bc79651a38382022c9f782af28161dc491e82af00ba034c3db88db10961ecc475886f0f521d1c8f08f531e0e468c04b874727aa3d8ca08c26f09924eae9d5940ea8171dc40a793a5247a017406987b711b6212c3d988eb10de1d1c8f08f5323463d8a9f7c0eb01e61dc49ea53eba802504c9f580f101d603cc63b926f28214fae3c4938b28263ccc15887472802478404b923d0382022c0a7805d01a61edc46d87ef282e4fac9f79419099211bc011940aa7df48f404581c11e660ac402e80d30f6e236c425941d0c1e4fbaa0eceb125634ac47565417a71648f404581c10f12504c79982b100ba034c3db88db0fde1d1ca0091e1029e4e94a0e808b03820ac402e80d3282e507aa11c74723c2053c3a491a328433c9c1bd83911e215076a0c8f4aa82f5074a0b541f829e1d24946ceb1251a0deaa0ec7b711b6212c30793eca8370bdc1bf53a5812e1d1c9d254198562053c02e87491d7e3cb40fc860f06fe0bdc1175417a4de3c9aa09d38b28021e240e0808b0ee2504aa0ac3bf01fa12c2a09d41301d603cc9ea5413855e48f402e80d30f661edc47588db10de212c9e7874723c23d4c04b923d029e468c7b193a58992042c9d2846ea347017420a80970e8e16b41fc84f1075a11c423647898e8e50048f0814f0dea1d2437f91a30f123a1476b940d86fe0c3c2ab53b39d6249261208eec8f131e249c591a31e6650040a787492766492457c82ab056a0dec754928d87223ab2924c747012e1d24134802f08da11c4100826504d61bd48f086fd0c7648f40e0808b00ba034c3d988eb0f52503ca0680b50d461aa4966817317313cce9268f328f13468ca00938b247a0704045805d1dca3a9476b82b527661e243e4814f0e920dfc17b928d1c8a492476a5411a7ea495477e53cf9d9a090478351a3a8024e2c9d991a31d0a4f3a9d9c097029e1d2407480f101d603cc9d982690042039c2648efd2666381a8d1d38b06b62be4a00923d0382022c02e80d30f6623ac3d487712345503e01a80a6a81b37dc11e8df2a347025c045814f0e8e1d24772826504d209ac017820108da3a8423891a30072029c7065401a71615d47ad87711e525014a0053db81e24f6aa05c10901cd50261d18f12a80f036c1685405a4de37faa01c6cb1df150060a787491d761dc4794837b27ff090478983911df14fee3b88f5aa7174f84995938aa7f33bfc1208ec2a7174e2c35d53e5896a01741d993e4a7cf01749f2c41507f54e2e9c58f571eba037c26c8f4d27f63cbc74d8ee127ca4f9c94c53e5882a4e2c7ab83b3096a01749f293f8a7fb0e4478d53e59eae12d4079808b00ba212c46d87b701a60a949f253fba71613647a684150766037c25a80f3011601740df8e9b1dc20abc06987b711b6212c9fcc3fb27ef180c35b4e9b8e923a6a9fac0f101d637f29f9ced104823a929f8cebf04823bf29f5ceb704823bd29f1cef927bf090475d538b8d764e2c2ba86f50dfe136426a93df0aad4f6e9378ef8a7174cac9c553958e920254134802127b54e2e9f0938b055e4fac2ba81c1272a022c02e93c31eaa044c07984b901a61ecc3da87b711d623b446d886f0fb21fe442587ef02ee4f8c35f860327de3d1c9bd8ebb05f607e411753e39eaa12e407980df01c6036c26c8f47082a4dd49f18256a71715d43a3932f2716025c26a802308dd4fae99593eaa7b71d4c3a78749012a099413480e704024f6a9f5c067272a4e2c15793e10aea0704045805d1eaa03cc25c80d30f6e236c42593eb0d7e180c9f78f4726f6186c75d82451eb14fbe25c93ed80ba10541fe53eb811615d47aa80f30382017425c80d30f6e236c42587b511da1fe43ec87b311d621bc03380df01b613647a3841526ea095c9f1817727d300341fc537580ba07cc00781f907f64dd475d53e3832a1d443a7826b27c602dc05e8053094d4f8e7aa84b91c0a02842d684f0a72b4e549f18f2f24ce3c6a9d2c02301cd4e569f093950aea3ca49338f12a72b15d43a38749065e4e94010801d0046038c1349394a7cf492478d53e5a4de3bfa9f1c749065e3b8404a8e9b8a1e09a47618201047a3a6a9f0c4d50d754f7e79492491e254f6e07f82a2a7631d2404a8269005e1d1c26a846ea74b0cbc995938b8aea053c3a887470e9e4cbc04b84d508d611bc1df84b126fb03ec073532f8e923b7404a850f04d23aec1008157847a3a520a7c0e503924df407580f3029e37bc73b92550d764e920a7d37d01e603ac07287470e9207340e7932f25d24f6c35d93df029e3cbc7ab8f67065e0b4a0a7d3df27b64df407580f301ca4cbc97481cd0e8e1d249c58cdb029e1dc49d8414fa71606ec0e4814f1d0a4a5c9ed81cb039a4f7c072937d01e64cbc35d93cb0fb6236c3e48e5d02263d8c7a9805d0e8e1d240ab842b00e632f29c5c1cd01ca4df4079932f27be0cbc796938b1e4d4f7e072814f0d763a1477281cd1dae073c9eec7711dc14f6e99780e526fa03ac07992e927b63d549c58f46a7b74cbc0e785751e9a4df407981cf1eba03949c5c0d927154f662ee8504a7af382492a8f5ca7ab383492a8f6298ef3cbc7968e010aea31da9d9cee11bf23b7c2ba92551db94df60a781c901ca1d1c997937d1ce247849bd93a4a6fb4cbc0e4814f1d0a4a5c0dd80e500ba4ecc0e581cd039e4eec9be80d30f6a) (ReplayFast.packedGroup 6 0xcbca1f8091280a5114a2092e923324b5aa23c2fb0cf231ba96bd44506b616ac38086f50e923d5496b8e9b1d7e0c7417d86bb18de19e47b15445899a135c7a554058f12053c3a39405288717442e0544180d2039aa02c78909a65012a1fc7472332381aa1ec74723323bf2a1dc747233250e670393331dbd506677293331c19501630680f301d603c4062878900ba1334a0e8f551dfa381c1d993331dbe07ec47688491e7b01d41fc41fb8fb21fe442d81fa8c1b183479e9405283150de25d94358d7648eaa0cc78909a61aec3a391e1089648ec25d9418a80b3cf43c4860d098a12dca0284d30d754fc68cc93f0a80b1d1ca0587889e7b1d1c3c4814f0c1a134c2e085c3012e11bc1df83ad08d611c48f09405055e06fc045805d01a61ecc3db88eb11b61ea4437884b1e7a3cdc01d94311dea50cc974826f014d50ce20d84f0a863025c3a3846f077e008c235874f274a039c07e81f0a85736842a38e509e7b0174a0b83f90822173c79e460d8f121834a1594310f121834a1584b50a8650be3a39418a8571d1c25e84b728551836a0282af037e1e24045805d01a61ed447687d90ff2216c306942f03f650c62a18f46a85f18343c486710d764dd62a18f5296bb2d7435a4e9ba5ae395a5aec241048a2d726d0c1bf01163a6a338c4d709b63d4a306d405055e022c0df805d01a61edc46d884b0f6a23b442d87f90fb20cbc3c485ab029e1d1ca1781fb1b4218342e08d970ce20fe26cbc4150b9e3d52338c7f90116003c1da825d0ce24632306d405055e022c0df805d01a61ed447687d90ff2216ca1781fb0c1a01a43db88db10960cbc3c484cd1eaa10549ba825704d6500c0fec0db059d07ee19782af037e022c3a4857726d619e422c825d1452096c2388699001607dc0fe81fb04d61db40bb8195014246246c98d9700a202fa306d42f0d3e0fdca0282af011606fc02e80d30f6a23b442d87f90fb20cbc37e86f50c7618346ccd2df2599183634f86f507ee1bf431d832f055e06fc04587490aee4dac33c845904ba339c12d869903f207f40fd860d1b32462245dc8bb11e624043b9542f8f1250bc9938f5aa85f5014157808b037e017406987b711b6212c3da88ed0ff21f643c4936b282e50b60a7805d0e8e50742e083ff0c061afca13c5cf1ec5507626684db1ec5505e02e941ca80b06fc3c4808b0e8e1d24a02809709a611bc017941704d21d1c225930f096e466476f54178e8e134c04b846f005e1d24134874709a6025c23783ad0896017498794271096236c3db80d327c24ddaa02c7890e8e5014a0b84bb098250ae8cc8f54a82f501415b81bf0f12022c02e80d30f6e236c42594171d0a3b74a1294298a863b6aa12ce8500ba0ecca129427829e01743a385c107f210549c55425899a3b7ca0ec41507f1505ea0282b7037e1e2495c8171282e50743c454238a863adaa0ec5431dea1d1c3659419a3323d2aa0bc2b7037e4f8ca09c08b18ee4fac75454118b9e3afa9f5c0950e9209a41008e8298ef0ecc02e80d30f6e236c42593ea82e30254045805d01a61e240a787491c2a4ccc132826904d600840f98171272631dc7a3539389ae37ce08380e698ef1ed447687830f6623ac3d4808b00ba3a4c701803918ed05c6045805d01a61ed447687830f6623ac3d48df3007208f475d8df7076605c26f9c7b511da1e0c3d988eb0f52022c02e8e951be60ecc01a817182e2028a95cc2b7011606fc02e80d30f6e236c4258edd1d4a4ae476d855527254ae602e92b8a80b1e2499387471eb6501425a940ba3323d8aa02cee5012a143c766835b15f206fc045805d01a61edc46d884b280a3d4c2aa8e9b1cb950160a787470766501420a91971ec5501602e83f8a7033b9404a850f1d9a08f49c05401a8023d1c25a932b1e95500625e84b726563d529ebc2a905663aa29c9ce9b1c894e2e2e78ede9d37044c6d2c2fb25411e269c587891b4a3a6c79f8f2f2347468c9c94f3fa7ae022c0df832f1e7d4f5e07580f327ad3cfe7b382b10e8e47847a684c5012e017406987b311d61ea479f8eff0d963d7492a84c92756382279fc74723c23cfc7b38f4d098a0ac402e80d30f6e236c425940100d21ed447687f9029e4e947ae940527ce180c11a81f30d5a0972a02c2b1001e1a8c12e54019ece3d34262805d1d86183c1fe4e9b8f12369474d8ee09e7f1d1c8f08f4d0822105479f91951eb93a6e04b8e9a9b4b1e246d280f11dfe469c78d53fd8c1e339a6d2d38b0f123d5c6d28f2f27fa4e4e76193931bfd4ff63c491a3a802053c3a493fd06f536969c587891ece1304045805d037e0adc06987b511da1f643fc885b23463a146d28ee0a3474e2c3c48f670982022c0df805d056e034c3da88ed0ff23b0c8d18ee10cf20cbc0fc825ca3471e24761938b1ece130404581bf00ba0adc06991a32803090477f53ef8cea46229f5c60f07fd468e04a87b511da1e0c3d988eb0f521e24045805d0e924ccc13282691c1209ac0f9803518ef503c051844f02e305c40084789a71650043c493eb23464fbc07580f3280a31da9f7c789271650049f591a31e660ac404b923d0382022c02e874701a61ecc47587a927de37fc77686cb1e5a504463b53ab84de4eaa9f7d38b247a022c0e087892802468c9f78f32a7db1a849f653ef8562017406987b311d621bc3db88db1096)))) (q (q (ReplayFast.packedGroup 6 0x4cbe083932ea713041c0f552cd8f1205c4045805d0e8e037c25992cd1e5e367479381c123c213647948af91e66034c3d987b511d623b43d487d90ff2216ca248001001a003c1dc83bb02fa512c76b83310cf2096422d876b2711512e3a4933304ca38041358477014d512622e84571dae11dc9998e00875b1d1c8f08f2902e2022c3a8874f075a00341d881791e4a091411e81951e623a3c213805918f212b41f7543f8ee23d5c7708457266611dc70452cd8f1201740b892cd0966022c0df8af901a64dcc9df9403096636843b8854b1cb14dce3da88ed0ff21f640df808b24764e049b59372a8073b0c9f8c7711d994dce3da88ed10b61f640df84b301b6037c0b8808b24764e0422b832f08e211cc23b817b1e8a38340ca805301714cbe1d181e8a59b06fc25980df01161d2426a84d91e8e3adc15980d30f661ed447588ed0f521f643fc885b1e6e115c000936b1c073b6c99982651c0609ac0534f378566036c06f808b08e211cc23b8f371c064ccc0298edb26e602ea963c1bf01164dac76d823d1c2a3a4a3c4c08b00ba12dc20a87890d762be49668f2f03824b1a966c7890d762be420a84b7011601740df92c781a61edc46d884b1c853ba675293331bed390e1fb83f907fa0eb41d9942125be3d6a3c4c415096e022c02e87891e5e3ac40e08e431e662be430792c69c8712dc0b8808b00ba135479483b31c864fdc9f24e439092212c47688db10b61edc22b80d308ee0ab4428ce0126663b5a3c4c4b707ee137c045805d037e1e2457c84dd01a61edc46d884b0f6a23b43ec87b311d621bc0df80db01be105425b81710116053c02e874707f20eb4006846d02f211c40ca84f10b8607aa3c4c4d5037e037c20a84b7011601743a4860d01a60abc159932f1d4a0ecc999826507f237dc135885108ee390ca07460d80ba1ed43db88ed11b61f6442583f9037e05c4045800d076605f4197932e82e31e24306817101e203cc9e2926f287905c63c481711dd24b349938dfe82e305c43a387891dd24fc212dc6bb1e6505c60b8825b0d763ba46ff92cc9dd349bc966425b84b61e2430694031e6612ec966926f1996505c2aa86cb011605b494a8e4902263ba495052cd84b61e2430684658a863c9a12dc78902e2183412d8465259a1aec6ff93c4a59b119412d81710c1a1e24045805d0e8e500c79984c52822332c42588db0f6e034c0ba91990dea0fdc37e863b1d7e183c96653c58e8e4f12a01c1710d754f168cc8f2c88cb096c0b8860d08ca1aeca018f3288cb105425b825b0e8e1e240a781710b82170c306808b00ba1aec7998ccb278a05d4069885f08c94f1637a83f70dfa18ec9e2425b8f12183412d93d4a80b0c3c1bf538b9d0a1d1c9c585c084b7053c3a3878902e21704a18860d280a183402e81710f121d1c0a785c10b86096c20a86bb1e6612dc045874907660fe4423884b11d6236c43787b709e2114435580d302ea28a4083944084b718343c4825b27ab1d1c8cc93d4a82313141fb8747029e170402e9411075a0ecca1092df1b2e0ff2a10c747283f025c237541ba472039aa08c4c50e8e053c2e0805d07fe183ca08425b8c1a05c435d8f3304b6183c9378eb084b701740b887890e8e053c2e085c30c1a0fdc35d8f33082a506c23284c50dea1bf431d808b04b64b32232c4c507ee1d1c3d987b711d6236c437884b09e20fe41fe8471075a119496f541b882a18341fb81710d763ccc26286f50dfa18ec045805d07660fe442588db0f6e332412dc17501a60ad4a0f41718c1a1e2426b84db1e6605c4a22825b282f1b2c77a425b829e1d24306878909ae50840b8c60d0f12136c26681711e5a096c77e8dff2827090475f425b829e1d243068789099a05c4796837b07223c5a0b8c60d0f12136c799825b02e2500e6ff92898d963bb20b8c78909b6096c3068f3302e20ac426984d70966022c02e86fd0dea18ec9f1885f01a605d4664c6a92599217e3db88db10961fee20a805d2519096e306878909a6332412d8f2925123c4a12dd403199218343c484db1e6605c415884150966036c071808b00ba0ecc33c825b046a07cc12e885f0ff5096e30193e510920b3c476826b0ff2096aa01c78909a61834a019405a4de3ca2a01c4b3011618343c484db1e6605c4158805d02ea4b0e06987b711b6212c20a928d87660fe2664c60d0f1205c4269814f0e9233249468f2906f60e44789528d8f12136c37a84d70dfa18ec3068f33029e1d2433c8ce70c1e4a32664c60d0f12136c79981710562134c259808b029e01743a4817501a61edc46d884b0fde507c0fc860f27ca08bca0d8f2882e31e2426d860d02e233247428dff1dad33263c484db099a05c43068f3309a6135c25986fd0dea18ec66492c302ea4f16966860f0d963aa2961cccb2826500a665c2ab056a3aa2664d2c31da105c630681711d0a4f1476b41718c1a1e2426d8f3309a6135c26686fd0dea18ec0b88d991992332c999926f1dad332e306926f1c0133263a8874f013211dc256874919961ab466441718c1a12cc045814f0e9205d40b9940525ae05c49998ed706f60e4476a41718c1a1e2426d8f3309a612cc6fc81711bed5016306878909b63ccc26984b31dba3aec0b8c2b502e14b5e01a83b308ee02943d688db1096505a306c789029e1d1c30680e901e203ac079943d2876) (q (ReplayFast.packedGroup 6 0xb4c2e09375286250a41978cdb142e19e49c98f4685a71d1c3a48f4d1dc23d9c8f0832f05a63d5a198c08b00ba0db40ab8a612776034c3da88ed10b63a140b887470e921a943b58d9d1dae3ccc79391e106623ca2530c36d02ae3a140b8808b029e01743a3841514c21aec9d780d30f6a23b442d8f3f1dae3ccc79783bb0b8250c47944f3f8f6e236c42587b511da216c3ec81571d0a05c4045814f00ba1d1c78885c128620fe476a800d27913c460b8808b1ece3b8479f83bb1ead29861b681571d0a01a40b8808b00ba1d1c35293af01a61ed4476885b0ed63b5c79983bb1e52025c9cc476b86da055c742806902e205b40a787470e92041c0738a170ee24d9a352c36d0d7511d623b8a6086db49bc1b643e589b23c421ddc3b308b90ee626d855686db0db41dc81bf1d36135c79343b986da055c74286a5275e05c4045805d0e8e1d2406987b511da216c1f28d9d1dae3c9c79991e109ae3ca479783318cf2512466d845b07720eec198876b08ea46221f2c1571d0a1a949d7808b00ba034c1b681710e8e1d249b9877107ca0cbc65ec6a319b50f9677084d71db50db6352815702e2022c02e841506da06fc0de8e9b1e66393c2698f290766512442e88db109632f21b6c1571d0a1a949d781710116017406983e50f6a23b442d836d1e5e3ccc2698f29076651221b6c1571d0a1a949d7808b00ba034c3dc88c5105a1edc46d884b0f6a23b43fc87d907ca036c034817125f20cbc0be800d00164f9c12b860304d60db297cce851dc2134c76ac7b711b6212c74294251db90f9620a86a502ae022c02e80d30f6e236c42583e5273e32f676a8f0a87cb022c02e80d30f6a23b43ec84df07ee16ac26e841501b6037c0ab806902e21d1c3a492cd065e4dbc65e817b02fa1dc47a28195021a04441df8e3b08da015c1f28144a59b1dc49c04ed580d20c2411c860307f91a960ab8e8502e2022c02e87470e92136c26a84d91d361a947938d9f1db63d347a38673865e0abc232ccdb01a619cc33d876f0f6a23b43ec846502f93a6e0df81c11e5d1a96045805d1d36034c3528ed5055e3c2a76ac1571d0a1a9476a4e9b8d4a135420a860d1e151a9606d91a4875b1d1c9634157a4de055c1d68f2d021605c40a787470d4a1aec7998e9b1e4e01ac8f092bb9e52039c957c747012a4e3c5484e9b9e664e3475846a582ae0eb47968eb102e21d1c37e86f50996133c793863b258e3cca1d6c15702e21d1c38086f5075a12cc74d86bb255e50bc8f08555063a4ef495d92f905f61a9295dc74728154abe3a384b3029e170426294269d371d1c988923d1ece131426092af277d0eb60df8157011601741d692bb0d762be406987b711b6212c966941128460eb40ab92bb037e022c02e86bb15f2034c3db88db10964b34a0887470b5636848cc8e9aa59b1d1c0a794270b814aee0b887470dfa1bd426684d709b65074a2292cd1d7d0eb61d686bb280606fc045805d02ae0eb435d8af901a605c43a3874925760fdc8f093e9287e0cbc9bc8cdaa87f01ac0a794358ee23d74770942b8216390a9f4c1bf0116017406987b511da216c3fc87d902e21d1c3a48f63270248ec085832f03f24dac22b8a1702f6095c23880a1032a09ac05e8e0ca5772be40b887470dfa1bd431d93bf25764b1e30792c6a5771ed447687f90fb206fc0b8808b0e8e1d247b38da727020cbc0fc8cdb02fa095c66c876f022e0454346860b23110eb60ab83ad15f24aec9df84cb1eba1dc47b152bb8dfa1bd41fb863b280606fc045805d01a61edc46d87ef01be05c43a3874927d2183c66c832f06ce1dc477092bb045d4fa60df808b00ba034c3da88ed0fb205c43a387491ece369c7b1938109924fec1978cdb257305f4339867b0ede119608b811523110eb60df81570116017426a84cf09b23d5475f8f4b07660acc06987b711b6212c9fb83fe82af380c0ab8eb1075a05c495c86bb1e6611949c6c7470dfa1bd41fb92cd8c1e18ec963c6a31af54ae60b8808b09ae136c2698f271e663ca430783b327ca512479bc8491d1b23b442d415782ae380e25984b7097612d4a1a4157837e0eb40b8808b029e01743a381570d762be406987b50f6e23b446d87d90ff2216c42587891c064dd4a11806b23c215546d093c72572041c721c09501cd380e35d808b037e017406987b711b6212c3c4942b1d6d1fee04b846a8f13017420a8e4282af06fc1d6808b00ba135c26d84d315f2034c3db88db1096055c75b87fb1d75055e04581bf00ba034c3da88ed10b61fe43d988eb0f52134c26b80df02e21d240ab84150ce23d1c79b845b08ae19e40008e0282af022c0df805d01a61ed4476885b0ff21f6426d84d709a605c40ab8f471e6e4b1c22b4157811606fc02e80d30f6e236c42587b511da1f640b88157065e4fa40be4157811606fc02e80d30f6e236c42593812572183c70a93e502ad0eb626f8171011601743a38789259a4cbc7468f2f1d623c9c0e091e11e521aec57c8f3301a61ed447687d910b60eb4a24532f8e8e12e425a89d69d1b4b343c486bb15f24efca01808b037e0174069874723c21ed4476885b0fb206fc0b8808b1d1a50fc197817b032a4cbc22e938ca65f053c9978f22a87f1d1c8f087b511da216c0b8808b287e4e02746c7b511da1f640df81710116053c006817d02f208f419781951d1a) (ReplayFast.packedGroup 6 0xf945ae8ecd28462faa548c3e504b60fdc65e8a910dea1bf431d815702e21d1c3a48cdb19b21ab49e74ccb81fe02da65ec25b16ba4fac7524beb8ee23b0a5aec24104b5217e0df93c51d350f96995825b02de504a12dc16f02ae05c40a787471dfa0f9412d8f071bfe3aa43f78ef50662132c9ca8ed10cf20914781842d1a5a01dc59b47ef9bfe3aa478387530e8e1bf437a874f0e920fdc307863b1af6336411e927304a219e412a8ef917d6495414f425b87ca0d6c0b781571dfa1a7c267825a87cb055c3f783e502ae3bb40df808b00ba1fbc78382b701a61edc46d884b0f6a23b442d816f1dfa053c3a3885f1d0a369c8cb8f1090bf3c1c77e8f3f099a50423f7c15702de4cac77e416f9c0605ba358c32f05f6319a198c74724f505be19886b1249a1b2c0b746a584824ac20b7c16f02ae0cc43588dff249a505c665808b02da017475486a501a6070494a85551dfd1a963da88ed10b61a943a391e11df205c4045867908ba116c1d8824509d23bc478184271a591ac635886cb06622d7474293af01160174358885f037e034c3da88ed0ff21f640b687ee96bb1ac43658331250e1ac23f7cee526ce1fba358c157066205bc1f2ceed1dea3c1c2a18ed4866305bc0a7874906620dfc35886bb060a0f923c4cef50c1b136435d433182de055c0b8808b00ba1d1c3a4860d0f123a1435d8c6909b6135426c8e9b1b3e3d1c7a68f2706623b6a3c4c16f0d63183435d84d904823ada306c1571dea13649bd8b5d1d5105be0ab81710e8e1bf437a83f71b3205bc6ff924d0c761b2c9638ea882df055c6cc817102de3a143588cbd1b3205bc742817102ae18320b7c1571b3205bc045805d15f21e2406981bf25123cca3c4c7b711b6212c3c44f3f9dda3c1c76ac7711dfd36660b786ba95230cbc1b6c2411d6105be0ab817102de3a141b68dff0d622a4465ec1bf10bd2a460b8815702de3a141b68dff0c1b1ac49d7808b00ba034c3da88ed0fb21fe430687ef065e217e3658f328fdf05c4045817d00160b0412b46b18e8e1d2490b8cbd1e0d183676886cb1dc90db60b7814f0e92136c1b68e9b280a4a621b6c4db02de0fdc0a786f50e921bfca0684d502ae022c02e836d26fe034c3db88db1096105402e860d251a3ca21b6c4d502de3a1420a836c82df0fdc0ab81710e8e1bf437a816f0c761fbc0df81c11e661b2c7548eff0d62183c2698d7b0cf24f8a3f7c15702de332c045814f00ba1d240698a910f6e236c3f7885f06fe493417b930b2561217e0ab816f19962a44128808b00ba034c1fb86f50dfa18ec0b88ed51e7e09047618eb11d9a134c197885f1b313cfe1fb86f50dfa18ec3a387491d52485c783860f19b13b560ab8da704824fc47584da79dda1dc47834ccb95f2332c9264a9182ae05bc35886cb279d05be0ab84db02de07049fc416f82ae2a44128816f26460ab4754416f829e1d240b7837b09aa369c9ff8eba9b4f022c02e92c295231d2406f815701164fcc13482011522369c1538e829b4f055c35848478f3e23ac42383f89523135402e80d30f6e236c42586b10d6e180c12093e51d751ac675486a5847a49ca0b7c4d502ae4ecc20a8157011601749eb816e86db055c045805d1da23b5c154816f8c1a034a0abc171029e1d1c0ab80691d0a05bc259836d0d4a4edc35d923d1b4e3ccc26084650216039c3588a909b4f48f40b8814f0e8e1d24169832f285e285c9c946a586da12cc1fb84bd098611949d286bb246111963a38f5d1eaa50c42e0436d89661d1c25b84bb096a4cbc91d85c126f650c47a3416f82de0db40df926f27aa3a6a1b6d26f06da05bc0ab8e8500d205c40a783b90d76368c35284650fe5368e7968f3302164e9495d44658e8e1d2423247f38fe63b921dcd445077229846cb8d9d8ee20b4a6cbcf2d09963c9a530c3b91ec6132c7a9476b9dbe132c76d43b9899e13647a5436d82de055c045814f0e920db41bf82f7061e0ee435d924d14c2044c9cf91a327160ac495043b986da055c0a7874906fe0c3c0b78e8502e2022c02e83b9249a4e7c8d184cd09a63b7c7aa82b10ed519ce33980d294c30db40ab814f0e920dfc187816f1d0a05c4045805d1cae39149d282b11ca61dae06983bb0ce73a343da43b987ee1bd437f83b886db05bc0ab8e8502e2022c0a7805d0e8e0db435d93af01a61ed43db88ed11b6216c42586730ed63cfc78885c128623b546cb83b3077650b23b5c15702de0db435d806902e2053c3a38749259a11961978a170ee2039c0858f6286db05bc0ab8e85011601741b68465275e034c3b58f2d099a3cba3b5c7b511da216c0b7846502ae3a140b8808b25f23c4426684d3283a0eec7aa446589b6133c7ae436d82de055c74281710116053c02e836d275e034c3da88ed10b61194339ced71e5a3ccc9d283bb1e511196045805d01a61ed447687f90fb2036c0b7815700d205c43a38749259a0cbc66d936f02fa1dc43b78f450016045c08a8da71ec6465412b93fb0d1a19ec8c4436d81161d1c3a484d5099e3d547968da30ce63b7a198c32f08c905be0ab806902e2022c0a787470e920db419881bf037a49bc0838e9b1c9e039c2aa8091012e285c7938e011e5205bc96b4331a4de0db40ab806902e2053c3a38a6106621aec3528f331e5e3c9c8f09393255e3ca2352ce8500d205c40a787470e92))) (q (ReplayFast.packedGroup 6 0x36647154da580ba397471d8d991d99368e25980df00ba01b42328ea51c8a023c17d80d3254e4c1a6cfc0f30966037c007818f00ba1d1c3a48e711cfe47849598e751c2a4ccc132808f1cbe37bc13580d3007211dc96880a699b3038c06f836d001e063c0a787470e92336492181930056046c134937707ca08d43018d9f09a6367420a80f30966037c02e817108ca394c715808d006e05946034d9f86da365c66c43e58e92037c3a3814f032600ac134811b021a490c007818f1b2e134c1f28d9d8386397472986b38cf239121f2d37701e612cc007818f00ba1acc696808d01a61edc46d87c907ca01743078e5d1c76366617d93048d6703cc25980df00ba05c47ad8ebb08ca394c71581f9011a1aca6cbd243273935ee9428e0c8d670bec0b286b29a5b3b943078ea499b303cc259800f031e017473f82b719b23a1494b92b309a60eb406987b711b6212c9f64cd9801e39fc0c78e6119b24acc269884699b3003c65ece15047a397a423c00f26810db6007814f0e8e1d249958b0706da39b479680930326007c6f9800f269e39b43a387490126053c0c9811b1c4e0594998805d0966135426c8f291e4e0ecc423436d86da1aea4ebc7510e8e1d3c0498091012e37bc25684751ce90db6995800f0dea1bfc26d84d913ae0db45f5c85f1ced275e00784db075a136425980e301be4cac583814f00ba1d1c3a4850f1ce2023415792430326034c728810d02361edc71488db02ca1f240aa89d705f63ada1b6c00f09b6136426a86f50dfe0db473a885fa486155a1b6c85f1d0a003c26d83ad0966038c06f932b160e053c02e87470e920db492181930056043408d82350c064f940b8884d055e23147228e1b0f964ea21b6c85f1d0a003c26d83ad09664cac5838e65055e0db242fc00f09b60eb426a84b301be4cac583814f0e8e1d245f58ebb08ca39d4159808d10bd2fae00784db075a12cc06f814f0e8e1d245f58193005609a465e82af19970acc7524cbd8766023c20a932b160e01749384beb801e136c1d684b326562c1c73082b306d92d760498193003e37ca583c00f029e03ac0798e07250a39da548d3a91c5d275e007814f00ba1d1c3a48e712486064c728802b021a046c7148165272e055242fd2430326394c0868da4908f105442380788fdf49d43cf46a5801e053c3a387491cda3b5c1ddc0930775143e007814f0e8e1d2473883bb1db51196007814f0e8e1d2473a8edd07774a3c0c943ad8386071c72c92431cf10db69fb817180ba023c3c893e4801f053c3a38171001e03a407880f306da0eb49fa8efd012249549ed83b9249a37fc3f78ea91dea132c9ca8ed10cf201d4122850f1a590ee6267926728350eb6937836d801e03cc07883b90d4a022c0b8800f018a0eb41dc836d1e6603cc0a7885f00d2368c6cb80f101d611949d28f290776217446d884b0766017479e485f875a053c0b8800f01e203ac07983b908ca0db47008f331d624954794867910a20eb41dc8f33029e05c400780f101d603cc2328e0124aa3ca433c874700ea0914696842d1e6121467588f330e8e1bf437a863b1e4e183c6bd436d86da0eb600780f101e60ee41d686a5a87a3cfa1d6c00f01d603cc1dc9419287621441d68e8527b90eb600780eb1dd203cca1d83b92832053c0b883ad0d4a4efc03594348d4b1d1c37e86f507ee183c31d8a8b28690eb60a78171001e03c407580f30772119437e86f5099618ec1d693be88cb1d1c3a48efd1e5a3d8ca1c832f0ee2336c7ae86791eaa134c232450f885a3c0a1dcd32b0771116e93e88488773003c07980eb01e23bf4796943906db0cbc00781710e8e1d240388b0684b7469c78b416f84de2ef20abd385270d003e007874702ae48f40b78227098a13048cc874713ad089e3a3822682df003c91e816f0e8e3d8c7ae84c5098250bc8f08f5482af4c44007c15704b6003c1b68dff0d490db6007816f029e1d241bf825b06da0a945ae932b05ee022c75f830f1cae044c0de92a086db096c0b7932b1dbe02542879412801f096c0b7815702e2022c02e874710be0db47428c6901a61ed447687d90ff2216c5488beb19b20ee47968f331e4e478479492af0cf2117422d800d001e11c40bc8259032a09ac1378e0101fe02f21dcc3b918d2217c04587470e920cbc66d8a1702fa05ec65e800b0222044c0ca825704d609bc13692e919964f1c3b8867905a615547a34cd997d62a440b7885f0116017412d815706da3a1463480d30f6a23b442d87b311d61ea40b8874719b23cb479983bb1e52025c92a84c92756380266ccbeb152205bc42f808b00ba096c0ab836d1d0a31a406987b711b6212c3da88ed0ff21f640b887470e920cbc66d8a1702fa05ec006800b0222065412b826b04de09b465e8ccb0d5a0ffa665ce3b1c1a3a8402a8cca997b1d243a38cdb0d463d8a5f5ca9106da3a1476b8beb1dca05c4a148d9c97d70db4742816f1dbe3b5c5488ee510be022c02e825b02ae31a406987b511da216c3a391990ee23c42548c16f10be022c02e825b02ae0db47428c6901a61ed447687f90fb22a445f58f2d099e1afc30e824d1e612fae0b7817101161d1c3a4832f142e05f40bd800b0222065412b826b04de09b49958e2f1c0e3a6435d805501b602da548ce851dbe133c35f861d049a3b8a1f2d2fb1d990db612d836d1522) (q (ReplayFast.packedGroup 6 0xdb49378b06801f089c198814f0e920dfc187837b1d0a119426e809324d64c640ca846f1bfe4a140f183b90a1e3c7c063800f031e387c7688dfd0f123bf401b816504a6105447e450f9c920a9472244dd8ce21aec37a86ff09b6143a232c2270662053c3a4837b00d201743a383e5012649ac0c99319021a078c07384b309ba034c046808f08c91376113814f0e920dfc18282f700ba1edc46d87c909ba2b540aa44dd844e053c3a4837f060a003c9a6446fa4de089a1f2c2270662053c3a4837f060a003c735436d81e2089c00786ec86630cc492192e1044d0cc64238227001e053c38086f50e920dec1bf839126960c62113c00f029e01743a3874906da089c7368eed269e024c9218193160e00ac016810d02360cc4794846f0966135426484d30d4a09a49d78f331e5e02340e28a2501a50cc60078227269e39b43a387490126053c0c9811b1c4e0594086801f00560db4583818f011e0cc47588e851dae1dac33c8f3309ba0f940e293271e5d0f9602e83e501a5137625984bd26f63c9a1f2c05d1b4d0cc61b69249044f0db4007822709ba3a143b593e106620eb42698b5c86631d1c8f08097001e053c37a87490dfe0cc41f28e7086631d1c8f08097029e1bd43a486ff10be0cc43d94a2580ba1edc46d87c90d962a4472b47b3801e01743d9485f801e017492187b39cce4a5c73f80f1098a034c3db88db10961ecc51294208f67003c73f8e6709924a6a26ec36d044e1d1c8f08097029e1bd43a486ff108e0f969218331832600b423784d30aad089e007818f09ba089c74286712486367426e82271d0a19c43a387490126053c0c9811b021a0db4583924326ee0f9402e83311ca638ac76e8165011a1ecc06984b3286e48f498647b380ba498a198c4dd044e3a1433887470e92024c0a78193023604341b68b0724864ddc02e808f0662034c25f84c1096a502c7b34331801e063c74286b300ba1edc46d87c9066219e460343318f6e236c3e4805d18ed089e26e836d001e1d1c4239243044e070c1d68e491cba466494e422786da0f9411393df0661089e26e8af906da0f94423885f0f6612fc26084b5044e3d8a3d9d33704d6023c3a387490126053c0c9811b021a49ac0ca8b072486017406987b30f6e23ac46d87a90f922fac1208e19014637dc1438e8297d701747248e1f1b323aa242fccbd26ea217a1f2c4dd06da003c0c783e51d0a19c49218b071b3a4ddc33887470e92024c0a781930236043492183f72462003c0c7805d17d6023c06987b711b61f243598c690cf231de9d48e3a98d30174603d3a91c351ace3598e5c97d7017476e8e531c5602340b29264970f3be476886791e0d0f9626e836d001e2be45c38c07075a2d741f28bea980f0db426e8af9170e1d1c3a48093029e064c08d810d0056490c5838c07288613741b68af91b2e2e1a603c74904d2368a5c3c3f72462003c3a38e7f1cce39d47308b87268a0eb25c3c08f001e399c0788c7689bb137435d4b5d801e053c3a3944307592c1e0a7928527e9211e0078b868ed74dfc6348ed089bb0db426d84dd24861bd437f850f89b2155a26ec00f09b60eb42678b0709b212cc02e8e671cea39dc73882a9011e4b0a235c3b324e10db6007818f029e01743a3874906da11ac736934f1e66024c0c99331005a046c713816509ba023415886791e5247842378f27096613242698b071e5a3cbc20a81c5180d1376352846b86da053c3a887470e9e13742878e8516ba1dac33884df012e11ac23794152881143e26e800f029e1d1c3a488470a1e025c8f0846f1ce200b40c9450f86da13740a78b5d0a1d32f63a387490126053c0c9811b021a490c007818f00ba023c26086791d4a386c722816505f605543e588c50f72034c07592851bf1217e00783ad0e8e1d24049814f0326046c086924300ba3b947b38da5011a48f43e588c50f7232f4069484789ba1d1c0a794430dea0db41fb86ff10be211a65ec0eb1af52d763a3874916b919c600793a289bb137433880e306da3a143b592430e8e1d2406f814f032600ac38086f514c308cc8d383168ed7003c0c7814f1cee39fc9d292b28ce3003c26e8beb075a037c1b6818f029e1d1c3a48af90ce2298465e9243032600ac086811b04d21dac33c8cd923c24e947a54cd99b462c1c2658f46997b39dc2658e7097d7037c007818f029e1d1c3a484cd283a134c73b8f55032619e401582691dbd19c637a83f709ba003c0a786ff0ce24e945f54671801e0eb41b68af901be063c0a787470e92143c92181930056043408d82691b4603ac9e88d7b0cf24a14702450f801e063c73f8e61197a4aca26ec4b301c6037c1b6800f029e01743a3874901e6336428783ad0ce23a149bb8d9f2486064c015810d023608d426e844b23c24c3c7288e29011a05940698da784661edc17b925889bb3a149bb800f075a03cc26f84b3031e017426e86211b4e023406987b311d61e7c70186790d8e3d62701c0f300ba397471d8f6b006e059420f80789b4f3b943638ee28ce3003c66c850f075a0db457c8da68a1f038c06f800f031e053c338939309a6143c33c8f469b4f03cc25980df029e01743a387491b3e490c0c9802b021a046c1348da3089647849878eb71ca238a404682fb02ca4a926d1c4b3001e063c02e8da3011a034c3db88db0f92369433c8ebb1ca6) (ReplayFast.packedGroup 6 0x3d52196cf5b0e920cbc3518c6e822f01f40e7811685a719e49b641178e021bd404d831d0802094c1fb807d0376037437e874905a6094470a933304ca09a4135802f022e0ee421a8633085d045e1fb808b0dfa1bd408b84350c660cb2169d3d1065e0b4c3a3874918de319c33c93c088034c4c03e425b8e8e1d246378c6708a23192129c07d039e4e6c04dc1cb00fb026c007807d1b69026e04d800f1b9601f6081807d0e92025412982688137022c04d874900fa0254134802104ca09ac9998e15037e096c23a84010a1d0cb63a78751095a0cb42bb843f05f63afc3638ec6887f10fc35092e28aef3b3417d8576886b040c0108019086a01fa2bbc7471ec650649e084771909143e00781171bad11d608584cb01cd100603e80950e9209a4010825b0032040c073840100fd045e0078de5098236f40308116887f1d1c64e8cad08a2322a12dc08b037e026c91892bd0e9201f404a82690042099413593331c2a11d4277843f04b513be08584dd899a039a23ac09b0e9201f404a8269077210fe08182528773003c6f283ad8ee2377204dc74900fa0254134800f0d76036c04d82531b69026e03e86bb09b2036c3a4809504d2003c04d82531b95026e045809b265601f404a874904ca09ac13493331c2a4af435d940101b6094c12d433180224ee43d6432d8e9e1d4425687470e924f0c72b8deb08ee331c1b38c8484b7003c08b8dd684a700840bac01900f5045e0078dbd1bb636e46d582b3007e11dc0778115a4fe029a03ec6fd0dea1d2403e809b02f606fc0de8e9b1e523ac476b8f331c9e155433c863b1e4e2144307817519cd026e04d8e6d264e0eb204dd3271d3501f694b800f00fa04540bd8117066201ac04d8dcb1e16040c1d1825b03d1026e38086f5063a094c3a4832f01363aec7298f5b00c207e408982fb18de1ab43e6822e81371c0437a831d04a60cbc196810301361d2426e832f0e920bec3598e4d267611d2169c3b905a6055c3b883a31e450ee62ba93c305f63b0a04dc32f0e8e1d244e889d318ce31bc22986b30cf211540898ecd03f236840ae87cb0f92231446d878b0ffa1f6c008825702ee00cc04d826b032a02dc7064331822e04540bd86f5001e1bf43a4863b0662372c7948eb11e4e3ccc03281030c1e19e41dc885086631bd408a86fd0c76045c0bd870100fa0c743a4832f06623aec7298f5b25be0bec6364331822e04540bd832f0e021bd403e831d27360cb421f84cd066110fe08180650e8e17042af808286630cbc19687470e9210fc1988c66887f1bd437e863b0e9210fc26ececd0cf24cec7568475874632da21fc74905f6394472e86b327f90cc606d80e30dea1bf431d87510e9e1d246378c6d0cf211447668f5318ca182425684a71ed6011c21f432d801e1d246de8db3288e379208bc11502f61c0437a807d063a094c3a38ed71dba3a947228ee505f6130408b93dd1b4246640078dc1020601943a8874f1dbe03bc6fc8047065a129c214807e865b011c0488103017206bc67041179dca366c3a386fd0dea1d2476d863b1a5a31b464e8cad065a15dc3b686750cde462208ac7010dea01f418e800f0ea21d3c9958331010239b473a8db51cc238f473b806502060bec08a84d901ce024408b89d6866301f4198811500d60fdc26c854326561c0437a831d0ea21d1c3a7846f0206039c04884ad09ba3ca49da8f2d08ea380226ec7470e920cbc4e98a171452282c9e1845105f63aea237c7010dea0c7400787470e9236f46d98dcb23361ac2198d32b0e021bd418e800f0ea21d1c3a78dc11dae3b747528e4500ca040c17d811509b2039c04889fd13d6045e256845113bd045637a86ff265101f6198807d02f604540338117029f053c8e0411780ce1c0437a81168773339c0b98b9904b74b2c03d417ba742020208ac00f0e8e1bf437a87491b7a372c6eb8de5065e19e466d919b0aaa18ec9fe8dd280fb1aec0838067001e1c0437a81151b6a01f408bc3a3062a4bcc0b1411589b6041c0078117022a377403e83a31e35045e083800f1bae502403ec1ef2382157c03e411589b24af4259833100ce094c94b8575022a23b43da8849111e034c08b85b50b8646e40a7d2cb2459045e2ba84d9257a12cc995800f1bb6374c1d983b90b6904562ba84d909664cac033885b08ca04547968f270766115c23b836d1c01045625984db08ca216c3fc87d90aea041c99587470e920cbc9b5825b029e336c0be817b08ae09ac346876f0cf6045c08a819508ee4b3c6c9918888cb1fe43ec8575001e36f46e58d9103f20cbc95c825c877313bc1fc433180ce094c94b800f0e8e370476e8ea500c20cc477284c107ca034c1dc93d287cb3b7477284c11d4a01843db88db10961fcc1f28ee0877346641dc8ede87cb155476d83b31a5a0ffa042c04d01090cc603386bb1dba4cac76f84b51d4a01840078dc104a64a5c26d84d90662034c1dcc0ef1bf20db6023926086633b7476d83b31cca3b842ba84b5001e370494b87b511da216c22b847308ee3b646fc804d24c1094e12982af055a3ac2129cccb1dad089e78985751e35053e12b800b03f205f475d85751d85003e1138f1f0662089c2378dff029e0f94049806924d61d241bd837f03c6039c26d830f001e39240e28efe831f23143e1400f844e003c198846f27c237fa007c227001e))))) (q (q (q (ReplayFast.packedGroup 6 0x38f40768479038604520a7c14f00fa05bc776800f1b9604047428ed71e5201a43a987510e9e2c2c03d8e8f0536012402392cb009a09b47138e0108de3c920b7c00f1b96040474280690ea61d3c169414f88ea01f403487010dea05bc0ba81fb029e0c5c11382571e45089e38086f5062e055c993822683f70404041807b259607b42b5832882eb05bc0808475065e01f474284650ed606fc94b80690ea61d343a7874907020eac585808300f60a6c00c80170092011c9658175057e0ee417b9383105e20b44148893118a23b43ef88610ffa07ec77c8e2b1c0a4b9c0cb8b4683f706fc3a383ad26d646641f281fb08ba4f2a0fdc1fb1e0e3a840fb8252877301a437e86f5064a08dc33084330c610eb619781bf1c6615d43b893ca857f01a40e5830902c505d60b7807d00d204043a684650ea60eac03d804700920064041840b0e9e3a14585829b070211d4197876b037e4a5c1b6823504660ee430182f706124c9c9c1882b105e20b446d8893118a212c3ef87fd1c6605d474a81f7057d05d60df936b097e15d41fd93cc82df11d4197846500fa3a1400787530e8e1d3c3a48dc502ea05bc1d68cb5057a2ef46e4829b03fe10d21d6c00f264e466a0b7c07d0ea61d341d58435003205ba0bac00f1b8a1d1c6f28175075905be742816f01f602440078dc500d21d4c3a3874f0e9210d40ff8db9053609b405b8bbd03ba46fc8cd443586da01a437a86ff04660c24994416f801e37146eb87530ea21d1c3a78749053e36ac0b7826f23322efc5de84ad086911d603e8e8508ca01a40078dc102023b7476887530ea21d3c585807b0536012402392cb009a386c6fc92e71db211be257819708f22d22232c07d1d0a01a43a9874f020e1194169c42f05a611ba12bc2571e2511be08382ce88cb041c20082d088a7072c073442f80d2012c9164401801e0e8c6e443e5896a13047b143b98e92018c50d897d042e3a4a1b6c4d926f50b4e92982a08137012c8f2407d813601f47308e67001e36d4585823b1cbd026e03e809b1d623bb40078dcb161608ec74742678e42462212dc065009601fa0bad19907c9045e1af825a813701f404d8175022d095e3a4832f05a505d63a3919904ae099c1dc83e500ca0db4585810100ca02543a9874f0e9205d2133c2570e8e466413392ff0e8e46641f28b0b0d9608ec74c43e5801e4a7a133c1cf001e1bf437a87491b8a2e1c90b8065020228a40738cc904cb135c31d4257801e37941328f06822f01f400781171bae3aec77c8b0b04763a5208bc07d0136045c1f28257065a0eb20bac2a302ea099a1d6c00f07590f961dc800f1bca099658582648773025400787491b8a040458583b90032011c94582668773003c8da8dc4822f01f40078453022e36f4752842f0a1e100208bc07d0136114c23284c1022e0cb41dc411780c201f4229809b27ae06fc0458117080237e407683e501a5119600787530e8e1d3c3a48de51dca4d9c7b38b0b0aea0a6c750826d1779114e0078dc51da215dc21742659d9a08ec7504257812a1d4c3a7874924ee0992129c32f01161fe40fd825704de383204dc74f0ea601f404d80950e92099413482010546008400c825324c21d2404a826904020b1600793011b79094e00792611b89026e989809a822f01f408b840108de15dc12941178ea61d3c14f87010dea0c7400787471b823b447528ee11c8a15d417d8117175d026e03e93d7037e022c007809b1bae3aec76e806103f20cbc19682bf9dba3be40078dd70ea61d443a3874f0e920a7c702826f01da2ef412b87f911da1ed406985b31eae46647aa84ad096e2eec7a384e108fa2ee42148f38813701f43a3809b233211d42bb8401065a0cbc3a3919900fa4f5c0df808b001e1d246de846f2336377403081f9097e119447687b51052034c15f82c519690afe033832f037e022c1c0938305ee058c086817d0fba23143fe82bf04ad1006197807d27ae06fc04587530e8e1d3c3a4829f02de100413780ed177a25f45df857508a63b0c06981f90f7505be00787470e92466c0b78daa8aef0cbc3a39199001e1d4c3a787491b8a3bfc2ba8b0b05363a245de82711bfa143e02391c288eb1d1c8cc93d7037e003c6e08ed11d4a3b8403084bf0aea0cb40078dc10e8e46647708109011637e407680d30f722314448847503d6170c2da4475a59646da21cc7b901a5026e03e809b087210ba21fc4b525e910e626d8747288510d62288bba885f094c196c04700ca4982129c7530ea21d1c3a78749053e12b4129832f08020cb477e8f5d04de15d45de44018ea61d3c14f87470e9237f47048575022e2ef2196c7470e9211dc5dd8cc704de15d477f42538ea61d3c14f87471da237e47708edf0aea11dc5e9811796164b9a04dd3d7037e022c0078dbd1bb637046e2806101ea12d419781f901a61ed447687d90ff2095c135826f04da36ac6dc809100a248fc07d8db1016e04440ca817680fb003c3a4807d01ba06ec04d8e6d1cea36d4730808f00c20acc989817b1cfe3854999826504d2130472f8def04d6006401f8117022a03bc8e18e76822f003c6da847908ee39bc21c8e768137026c03e87010dea072c18e8f0b07460c8204dc25300fa037400787010dfa1bd43a48401022e375c75d8f5b01360c7472982fb065a3b74134802f086a18cc7ac842f0d8e) (ReplayFast.packedGroup 6 0x29a66dc107198e4ada66cc1cb072e07ba148ccc7247e06bc0278293052207b40a687150bb5334e2ef87689997110c041489588822252664c5f30e11331e083923f035e013c14980b9029a169438a8c8a997b169c3b44cb787920f1c384478d811a0abc3c64cad8bba13f264ec1b705a2322e1d483a10ed13216265840891db0a4c4764c77886601fa639c10b05a131be2138408873b0e743b44c6d806a106c23e807911c323840524c6980b20fca633c1d707220c1c1bb4bbd86f60df41a98bbc88a7019c2294c65872e3652603c2b125892fae2d2876897a70cbc0df8176977b0b8c8ed4bbb83b646fa5dcc3af07f12e660eb806726492e1e16c833296bb11f40524b498a720fc25a3c02f04452c1e177921f106a0e0a57cc20504452b5697e91d100212a4626584fe852f1d0c3364295852e0a543b44395872a0ca2530c6030cd528961ca876894374bc447749d7877a0fb24e8c02f07dd25f60ca814a863706f4089831a91ff0cac1bb48fd8a720fd247dc32b02ed23e602591b491ef0bdc19048f5875e0fea479c5db03dd23c61c9832091db128405d48eb83ae1382471c1bd02264bf214ec4d901cd0a6614e87650531236e34787be91b30ef421383f091ab014407d8295036a02da467d1cb0bfd23163a588bf907a0e1245cc3c307821c2245bc051052e129405d48b58382210a458c7c525f922ae3ce8772915320c42e248a1821213fa3f8c7f1113f47440ae48958e8619aa21ac04f035e10d2449c72f06290c6e954815c86270c4c37d831a9123044c0ae42d3838e0b4a001c08f00050456044811491171c7498b487f80d6473a0b8c4bd02e121d6079943288bb023c22e486d85663682435c4bf2569219e04488fc90c701548ee48618112503a42fc00f2335216e02a814c80f3017403c45fd8e1a17f22ffc70d0bfd05de0458176814f02240534259811a09620bcc08b02f105f6045817c87f7018c1fd40a38112028a22cc08f08b10fe603183f887ff018c1ff43fd80c60ff2117c061045d057602f815c82b3017c0ac415b80be056a0aac05f02a9115e0478456814b0224052485989d645ba179c71105e50bc638882f085eb1c4417a452d8e1e14b2295c70f0a5514a6387852885df1c44177425d811a0972293c70f0a4d180638686008bf31c342fc45fb8e1a17ea42bc0672559215647188d890a3238c45a484b91c6215240cc8e31031211e47188a88f7f23cc3df484591e6219a400c8f310011f9647987e48f0f236c3c3484391d639ea41fc8eb10b120f641f883c904f20fc4134813907e204a403c83f100d1fb641f87ec8fab20fc3ea48319142227a417c8a1111520b6450887e9057228443647eb91421faa07bc8cf01ed20a646788be900b233c45b47f9919e21aa3f9c8cf10ad1f7e46788aa8dd323fc37447dd91fe22e23ecc8ff11611f5e41888948f9b20c443a47cb906221123c1c8ed0f051f2647688428e9723ec3a547c391f21d2a3dfc8f10e951eee47b874a8f1723d43a546e991aa1ba207bc7bf01ed00463c580108f0f1e1c00847838f0600423dcc71126711ede08491ac88cf025c23340bf812202fa05dc091017508ce034823288d3025c234446d812e11b211bc069046d08d60348234847301a411c4269812a09a2130c09504c1098e04a8262868f1d241a3458f8e8e163a2c8c7470b21164e3a385928b1b1d1c2c6440980d610220b1c06702c5020e03280828173024405c40b7812202da05ec091017914ee38a853a80ff019403f47458e261d121a6c74906990d263a48348868b1d241a2418d812606320c5c0930315064604981908b2b1d1c2ca417b889605ea08bc095022d1ed600792ec888b041422247b3809a46ca3d5c00f1bc91e4e0078dda8f13003c6eb476d801e374a3b5c00f1b9d1bfe0078dc48ddb003c6e046b3801e36f2358c00f1b711a960078db28cf7003c6d84675801e36d2338c00f1b9519be0078de08b670814112457784d60872270c06724b911d624f850088df1e043b44465901e10fe4678804886b03ec04880b9016e07a421a869b06aa0a6a21ac0fb012202e405b81eb03d21a6c14a877f22fd0f960338cd287731a6c14d43ad808e019c930436d8d36129a0fdc08b03f50b4e2d992a084af073c2e881ea84a714dc0a641fb82fa07ec12e42278b8214642c941fba5aa1f720c9c7590ece0eaa0bdd26f006505d6418886281a71ea403dc8eb0fad00ce03d80330126003c3a387490392064c00f8017245a375c6e5808f039249ac0d28195250a490c00787471b8a36cc9818dab1b620aa402f81c3007a05d405187ab11da1ed421f80d31bb612fc8cc8ddc82eb003c135826f266e370203dc07b00d200cc92180930e8e1c0437a87490392064c0158a6082df0a8407e82d082af00b41f9407b8066024c3a387490392064c015807b022f1d24134407b8e8e1d2401980930392064c00b801f020e490c38086f5063a003c08b807b1b95045e3a38749012607240c98017003e041c942816d0f26490c08b807b029f003c6e44117820e0e8c03d8157001e1d443a78dbd1bae36cc6e082fb08a219e408b8de5265612b208bc11718e501f610c9184806701f4742814f1cea05ec1b68e7100c612f42328e671cda39ac0078db502023a1473282af252e01a4585807b1cbe005c0198047009a09b415f8def1cde)) (q (ReplayFast.packedGroup 6 0x2540138093029206e43b185a90b3a0a7c10e816714e625044c38137042a410482382fb2099059e16b816712522844522c13705e224d6850922c82cf0b5c0b38934927704dc9164935a6920bbc49a8137042a247249ac2151309059e388881302ce24d409b8a5d1276261249ac813126a247449dc6990e95059e408882d01aa00548da80970122059c49d8935123a142c10a852b209e11e48024167902220b43e98167245a01dc2b18a44a45b142c29452178122009400a809313a6248c4cd871105b2484c1788811102620b490b814913ca06e42ce85290a1627aa90bc09700661c4c2d387690d0a1d2a909c091012604b409b81b90b4e27928d9c097012616648d94d2d9a5a27aa0b3c1671efe0bec7bc51e581ba03540f551dd81aa03742b081eaa39f14a48e0c2f12143204c440509f812202540499023213e09bc85051b38a26164a8d6c091012a0e8c14c46138c261c228d4c711139d466e3be919a9cc71eec3cb86ce8673025404983391cc6286a8d1c2230541233646687baa3370d9c50051978f761f7c2fc517f905219fa8b7c015004e088a889cdeb0cfd1b4e3dd87970da526463438693132142ee645828f059d3d4e4098f528f371e6c47449f58d2e27d281dc2d9240d3dae2d6857a9ecf025c0498f638a32164a7aec02501ba058a7adc85512053d663cb87ba9eaf142c717ce2f0f153d5674985268e6b1c2c39a4f5391d21cca7a6c20704693d2e02980ba9e8f1a3412a88ef25e20cca7a2c20d041e1c2279fc709041e476a79ec8990b8d3ce604682a526a13cce0ff823498df0ef46374f3188d2507c2cd8e069e5f09348824f2d8e3e1dd2794c107039a039a793c3a305993c960838f23839e039a78dc4cb0a0115de3d4857719c13c4e10082609e231a3c5344f078a1615ea781c5e70bfd3bfe72180e70126476a778cef1064d3bf616191929df31b4477ac79711c93bc60e68eed8ac207ba774c10901f6405a47bc39311ed3b9601a847701493b8e2ba84569dc301540a44edf8f52028a76ec8310f853b6e07984b51da93b66087811320053b5e09391f09dab017c9324ed180b2088a766c05900613b1e2f7872d0e113b0e262860507f53ade2688eb69d43074c1a083769d1f19fc73ec35b04a20d1273cc82f120e222441486a30cfa37f636e87729bdb0dec19f8bbc9bcb15642af83ec9bb70a4c07e80ba9ba747e441b4abd84aa1a8c8894aad83661da254ec36f05c60d12546c65b0ca2317253dc22d21f129a62f285fa947318443ec88a49443171c418890693831df43b4498b8e321cda4b7c11b0315051e0a68017028d1ad6351877484f71ad43f5808904f625bc045819e929b1f9444c46b59bca2ab438687c2866f1a3c477427b84f62a3473c8abd066e38ec4a6813713810cde2ae8a7a84f72ab4347870d1cf22af42ce898b0e261d1c53487690efa28e4045808d04f628841af874b104e0cda13dce79157a16744c587130e8e29a43b4877b153a09ec35a808b0112061c6f6808f011a379475087ba956f20a4727498b811602341ac83531316270451082d90672208c21f86931bf909ee2ce87471cf22af4389808b011a29a43b4877d04f628e40dc818714420d7c909833694d32ab43868dd284f739e455e808f011a1dec54e827b131602d453486911b8221943ee8e8e84f739e455e877d147202240468693058609ec4038ddb0e951ad6045808f011a06b455b86871c9e1a8c4608829105637045348ec308be1ad473e87ba9d871adc85d4ebf81fe140a75dc4ed0b993ade1e284089d631fb40d0448387ae120a754c5f91d4b211c45e4ea190523a3a74dc2f30dca17fa241c4e91b9e39242414dcb811202346e543f58e221eea1f5c3eb00360fd274cc7bb0f2e1b5274ac2d710260bba749c82d0f85374e3428deb1ba53a3e7278ab69d1316b42e34e799cf2237c7154e838d12373a73dc6e50bf139e6556868f0e161efa73bc879114e17e437185269c9f1a1c7274e6f8a2614ea736c35f066d39ae3488dc09ccf061c0dc4e5f908a2262340c68d11de1f743404e5d8e5e155a72cc72f062d395e16b83610601394e3dd88290d05394641091f92691393e35186809c9b0d6c1a34e3d8b3a38f2724c7dd10c9391644c85c49c7b061c2c7457d8b5a15f271dc08b011e36cc2858e33910e38be43d85289c571c649024e2991be4812713c899113621e49a985290dbe481270fc4eb0d22121270cce1905e1386e0a0853a9c331b849024e1589be1712706c5130b1938260c38e078a32163a701c3510ed1380640583849bff07940ef80e69bfb0224046835706b228e44c58df7858609ea6f7c139034137ae41487ba9bcb1a3c5564de18fda1d2a6eec8ef05b24bc419c4ddb8e2227026ebc2d90671374e55b8dcf1559370604780891b81373e047808d1b69372e10b827c9b934d4c45e4dc593f248126e0c4eb090936f60458089033d36e69a992049b6b179c3414db38a1615fa6d8c341266936ae3fc87e88ecb02449be44a78eca1d9c2534da780a602e26d2d2dd109113760e7810909b9368e02f886b23a605726d0c7c50f51367e81f860f2075367602380b89b3704841f24d998b7a14642c64d9783a204840c54d938d3612ba6c8c1031af701348d4415583860bec0aa4d2d8a32165c2db858c99cf046c0e481a503153386077804108fa) (q (ReplayFast.packedGroup 6 0x24ae490894312560d849189214a4870384034806706261ca418c845505c60dea91ec5c5112e45d491dc6a90ee547968f287688b971cec2e552319152241a90bc361242a484e1c1883d1211172e4a1891f242624ac18f892105ae172c44c921f05de08644a3521380d2019c1c0832124260d6c1af831d05c62492909c06b00d20b1c1c1883322ea1ddc3bc871f0d3e18e44a551e5802600848eec69b0449476690f82f0a39f47e444d50cb8026008411190ca92cb035c168495592aa25928d6c59d0ed142868509348a3530b8c18e50cb80d201948d491ad219609147d451ad80d2019411f824b1f6d46a603480651ff2443411e90eaa34701a40328fb121e2091c862519b848208f48684e45925e250c4a38e45126d463e0098021044539164f28e44a2e3038c06b8504a2df1d848d1510f888e020a869d1b5003208ca867c7a5109a10541fc800100f1431e134826321830b8c852c351068d034e07781c1032e15d45ae80d31e8d2af60238abca13f136420450838c423cca819c0e501b607ba7aec3bf08cd3d1e088819702f1161e2c391f09d531e641194e9b86a6463a73dc57502f922460de88909a5b146c1e68708970b0ab41174b5780ae14e41f94ad3835a25ba55fc1c302b92af607c807e957338041b44aa38f7620a433e4a9d9052222254bc34f15392a1e5438a9715a604dc5c24a97826604e45964a8795e62d5c09a8c4692cb245c49b8139123d25565438955026e2592543c135026626b2541c069046a009c0734a5191be229c2fc4a2f8e920d3c3b44a238a221cbc3844a1d8c9a0da250cc77f23b128461ec8a110a561b8c37385ff1f4e0bc2508c87d11021f7c4098e9a940f179c2fc49fd8dbe1b848e749f58a32163475b855693e3073472149eb8d0e16b44f586e30dbe22ec33e49eb8b5a1a1c73c89d293cb1a3c32783d91ced149637185250bfd277e8fc88471cf60bc24edc68f0d46179c754867c93a716b42bc49a18d4217b433e499186b21a6c05a829e82af005c0ab498186c20e124bdc711142125d67d890fb082243f248ec167123a25d4393891c92eb11542b18666923b199448e495ba1de43fc33c9106923b24740b380df012e02544ad9111228e1ae455c8679229d256e48e816701be1ae4013823312b625d48a748cb908e232a4bac6a113f9256e1169104923b196c48e865d0c922afc2b18a50923b2474392865b1219248e2018636923b196c0b3863d08aa24363288ab48d4f1c9422ac77d0e89113e3c5809fa3f20bba04ec09d013e28bc4e9871d240a1c2c4c0892313f10ce684690f105f6445a04fc09d13a6059c3be821d0ac21c9c3a2809f144628744c080d5002a009c16782210582085c11690c2813f28644c080df01aa00540138661140e0b3c2828a1d04420b0410b84ed21ad027619c8561013e027406f80dd012a265c1bf86bb13422b0a19cc09d089e059c04f82dd08aa2b0c4cb91a90d1a09548d98a970f763d1c19c843f06b6466c0b9897506ae0eac15c89cf156a086c13c4455813a113c4cb809f15062b0c38782dd06ce3d1a227c0dd01aa07ac1ab877d02ce037406a837f059e0eaa170c097012616742c8421d804e08ca04fc09d02ce280404f821d13d6037406a8f670b3a07aa10ec55d04390b7e76e85c6843b08744ad897b13ca0d5c4f880df01aa00a400a856313b60b7c2d489df09fe0fb427383d5226d0b7e38789f50122024c0dc812d1ead087606e80d5032a07aa04fc167013e079c4ad8173150e25ea04fc0971a5902760b38f5d012e247410e844f1322256c4f88aa31a5a27944fa870b02e6142c47788830fba36cc2bd84bf02e627d44868091010e025404989fd04aa115481290830672027404f81c50dca0b8416f867f0f061a9c91a4aa3a36627ac0b98a87812a024c852825513f9264638e870b13223712532d1750ee926861b38abc889f079c4f8844f03ce025c04a89a10b5216745328a8715460954228910e937320b429349a186ae02440128015012625e60a481b8889f1c740f383570122024c2d381b9025a26e4139c9a12691087648e909f089e09cc3858097012225e441885cd09be45cc46f87bf0d0a1a6410e89598b5212b2139c167089e1c743858091012a256490288df243e1efc3dc827704e640ca227c95b06ae113a84fc1950b8647924bcc70b11ce1f0c8b989f4923b25ec4bc891ca06f11f4239903692f325ec4bc85a70b3e47924bcc9790ab247924bcc70b0122024c1ab81b9025a45c44bc898591be487c9a4491d92f2247416e870b130a04dc178881311d245c2842c9a105e1413e0488015012a009c8d1504d812202548b78298a08317ec7d3c7df101d3ac616b813305e129ce16b82f0933704b40dc49238d2e2872227c70b13ea266c491921320751136226844f0f09299e385836722f12976758874a942347243dc49bd91be487c3dc49a1902623a4902416782ce0c924c3c70b1b8925062f385fa843b1a5c53341679eba035400a80270efa46d411991dd06ae0e8c1c9921702ce2684508821d12f2250410b89bc928302544c34167812e0d5c1c9803307461df438980910126059c2d38769037204b44a04a11802a009c11191ac92830b5c17891f91281261e84f8987065e431c7d3824121a5261e867908505f643024a0c6850e221e2a494c6510bf5059e0488025002a) (ReplayFast.packedGroup 6 0x19c27f91370e8624542b685310aae1cac3a1878489ff038c06b84fe9b5b105c20a8411074a102c07180d720f2456c27fc91509fd0ed62ab872f06490e9600f801324660bf483d8dad247a102c1da8417253241fa1cec3a5073941fe07180d725110ed603280e301ae0ed283dcdad082a48f4209806525323e226d6d23d00d64a3c6d6907b00d601947c1841f20fe4a663a18a60a52f01ac03387030dee155a94ac81305e948f691e928f88164a362ee9170a47b01ac032923d0a723df4833841520d548f691e8dad20d548f69468065082a48f2946c06b1b5a419a91ed23d1ef9499e38386fb0aad48e607080d7036607aa912c7332443488417851a981c6008ca1092670065442e7d386009f0f038c06b8f86a0ef0ae412090c8a0b748941b45051803e004c0d881429f17008c009871507e13e1e24e85009eff007c009871502911e260bd8788876f061c171834685f30be448a83b69b5b14e491e49158ab248f23c2c40b0cd518e610c89b4876f0f4c17c86390f0a298448a83d3154a102c07180d700ca0edc32c8fe9081a14147fc47858f0a36b27bac72f235136b631c83d3154a196403580651fde2986205866c876f102c9d642f9876e0be403580651f061e1631c8914876f0be403585d120f90be617c840b076e45c420a8784922b01dc4a147858f0a463c828478580d208f482d43b788160be420884150ab20edc92e9076876f15642e7925d20e90be617c856107a50be60328f870c720be21dac5051f090bf6205855924b90be6032840b0a7a151417c85590b9e3e1492e857685f301947be840b154a49bc7c28785096e104c17e83b514c2245417c8a9a876b038406b806501ea3dec1d181ee85fb019c0328f7501c2035c0e192391efd0be60328f7d076a01a47bc80671eea36b46d7867b00b60be417e8f8b05aa184a1dac06500d23de406b82b3054e3dfc99f8f7a85fb4b1495f83ff001a0edc1da92a105fa442a17cc60f056a4b1495f83ff001a0edc1da92a105fa0be4885c7330dd2237231cc0650b8613b431c910b24de3e12885c5c30c7213b420580e301ae01ac032910b0a0a3faa555caab15754a2e2078fe4a50b179c34485faa24325441b48653128d442e31c840b01c6035c282910a9557194c5554ffb8c1e1af47fd510b80ca13b420583d3275a3f94207866d1ff143a62c485c08c7313b4205863921d2442c20883d3275a4a12884c069221227cc1d1823b22414a1607180d700d2141411e9108a217038c06b806b00d2141411e910aa1d318e420584ed00424a142088e1301c6035c035850521d14a1631c840b07a64eb427680e301ae4a1431c80211c254a1628290e68c7313b420580e301ae4a1431c8417251314148405287a43e0bd231cc4ed0816038c06b806b250d18d631c86f70c694a1e282907aa50b102c1e9866ca4f745c493bd13f24e7104489b526f881645c28d1d19b23450a361468220a4c71c643b952558d3602d425852498f220ffa91cc39303dd424e1d98456a123237c846d21f05dd41ce10c87b8930b26141b4491380ca022404789131ede12547e8490b92163b52829d26b1f9d407e27689ec9f0320349a443d387a627ca53ac06b00ca3f3c2098fd68f0b01ac032878493e7038406b81ee8f0b3e242098f828b9701ac03380651f2a104c7c844e5807601e41f087c90f410f4e1e985cb0ac6495449743d38efa172c07180e100d601a40338065003e004c82987430e720f4c189831924721c1c2ae81490ac6155c2e084e524ba15dc3c28911081a3f3a488c0651f991e1620d8165212115de0358577082a106c839457780d601947c1840d1f0113965248a410e1e1c4c07080d703d6391416f859d0d0a1da21e9c55d20a61d0c03280230026498c1e9856307e215dc5248a7509ca2a622bbc5630b961d0c2bb86030f0a13b44ec47858046004c1f8806b00ce019402d82291f1a3f347e78151096e0ebc20683fd12222904525884907ba1e0a2bbc02300260fc40358065249227cc2bb822d1f9a3f3c2068a4e8aef01944ec84e587b23f321e9c5cb20a6498c3a180230026158c1f8926f1492290452589d9122203cc31e80d700d6019c02d8013004208b4115822900de090411e84e50d1e49cc1e987852126423484383fd059e49d41468577203d1e160a981510f0949ce73b8f3ca4df01ac935c415083644ca931d0530e86498c0348067003e004c84481650292415a932c79f24ea0fe2931c06900ca3ec2930cda501494976011801307e1414e2b19052a4b31ca418f8454a0a71df42e5905320be496420a8065082601a47dc80130042088c7d5823b07463f1a92cc06b00ca01dc32e8feea0bf1c9c3a2505380d2019400f80130e4e157422a8a41134a052409b905320be3de412683a320a9414e4d2806500260084525822304323ddc1229052a4ab13b44a14b0785ae2c1a929c83521e70b1c1c450c980d601a40328fb52192091c87949d5858e27524f9c9f3045a2aaa926cfa705dd22a645488d0a49329e411689e0a48727b41168a9aa1971aec31c45cb8b96158c86547f18fe208ba91ec01f00260522865c55d003e004c8b890cb247a0524835523d80ce01947e9923182ca4252865c7432195391607080d703de0d5c0f545cb8b96250c495c71f2479172e2e5894b0cc2157472245cb8b96490c495872708a9)))) (q (q (ReplayFast.packedGroup 6 0x5541da8a608de3069c05c43b5881601943a1928d076914d6096840b01c2035c29a8f730ad914d620580650e8615741e983b50b56137c94b907f11a9124e1108155086a0be420584930de214d42b646f1825a038406b8f728a6b102c032874322e20ed2249c4930ac22542249c2210cb20be408784350ab224dc1b488df10f2124c20684b708ea170c032893d0b6e3f9c0e28784892719641b488e50fe6156449b842307b2251a110c1552532088223ac50b0a4d0886110840b02aa10d417c86f102ca1cec92e855d08ea102c0348065251a3edc3048aaa88eb0594205925d021e019430184930a6a3e1c23a8ff3097a0ecc2ac806900ca3edc4f9839307fe3f7442681c305f6227a249c5df092514d62058f8b24ba14d48d487690ab2391246ac06900ca1cec46a8609251a3eda46aca79026e26fa39dc065251a3fe2378c6f10aba0554378873b04420f440358067126e15844a183d30b56155c284852710f21ffe44c85cc8de3102c011801307e208842ac89432242239c2ebc8310b99088621a815519a6156429a840b1f16008c0098021235227cc722849307461da41f7869b04420a5c209841500d20194286cfb91f8e08ec7d54493874e27ca23ac0230026124c1f743ed873a0ca2198cedd0b990bf637886eb0aad0a3628687ff1e710896383831c82ab0be40aa8065086a102c03382251f1a10549469230844b0be40aa8165044a019421a840b122210349468fd2844b01940aa82f902ca102c9468fd314ea08944f9925d0ace19b2112c06900ca055417c81651f62102c9468fd3044a3e940fa83ed0046004c17e83ef02aa0be40b284711226043c21a80e101ae019402d81eb032a16a414684a509263dbc7e880ef014a0ecc198422588164974112855913e50896009840b00460fbc92e853500424774032815505f205946e3814f051a004c0108a1904490a36034806502aa0be40b28fb11b8e053c0338e45051a1da21f6c06900ca055417c81651f62371c0a7840b01c2035c033803d008a010c7b78fcd1f4a0fb446a8475116e1da47e985df03de0a361cd83131f960bec80f4155886a0be40338065002600842eb8f8d021e4a3c7e984b713da07144858fc102aa00f40218f6f051a3e920aac0650bae102c17c928f1fa610d42068fcd02aa1f1c3e0925d00ca019c7c6810f01c2035c291813d032a15640f5490b80ca019c7c680691f620a9c07a890a93db175c0328435251e3f4c209806900ce3f542e884ed07a62a9478689ed06260d6c82d4f0d87a62a9403280671f1a01a47d882fb20b505562eb8065086a4a3c7e9841305f2019c7c6810f00d23ec40aa84e31faa174427683d320b62a9223ac0e301ae11d21f6c0230026128c1f645d7886a105403485d7220208f48c790e28baf10d42088065029e102c07180d700d23dd478690fb047a090486f9119059e31cc14785050bae28627bac065029e102c7ba918f23453dd67c38f8b01c6035c63985010a0a0b3c24d8a1892cb043c97e44e3838a4bf221ac06b09c610d403490fd0026008411e822321c1138e21a8965231e138a7b9c1eb074b169c1d24f719ee2106c20e91609ee3454420f915292cb0e8c4b24f35836a1da266dc41d1e69243e347874a87db14d41f644e3a0ee01ac864823d21a910d6035806505f23f3c035806500ce3e44087840b086a138c8b88fea89c727cc032806b00ce3e441c98fdb038601a47da83a31f860a9c17d890f01ea138c950886d01123e6c0d38f70886b01ac03285dd00ce3e4421a810f121e079c194490f80d201ac0328fb500ce3e4407080d7003e095c0f481eb1fda0e8c1c985dd038a3f0c7ed8feb054e03d417d84b910da4a847cd890f1eea062a669c40b24b9245601e8197027910d620587430ace497429840d3808a034a17cc40b01c6035c21a850505f113fe2d283a58a2214ea17cc4ff074a01ac03282f91f9e3f342068fd285f30e9427f82f90a6115de07186bc8a6301ac03283b51fc23fac20c8fee876b3e147f4840d1ff10be617c85ab00ce13fc1d28577086a102c0358743238a14c41da443589fe0e9417c80e100d6019c032805b00422454884905120f6336c3b68fe11f223e0c2ee8cd3038a3fac21a84b91ee20104077847d234e3f0c153811504d609bc1318fbc99b7102c0328cdb0bba3e142b0866d1fd1336e2ee83af081a41d4261907b20a2038c070806500b615dc7c781c519a610d47b991a71f8a336c9aa83ff0c063fea66dc089054e03b43de443599b648fc1448434a21313fc1d2806b00ca3f3c7e6840d0bba3f4a83fc06b00d21cac31b507b803e004c2eb859f0b4605142bb4f8f80ce01947c7840d1f253e16209928a8aef01942bb8f84a0eb16ac035806727354146032801f00261c540a48dae9eff3bd4367491589fe01a403289151ef1334e8288cd28faf1cac2ab44ff89fe1f5c20d83a5081601ac946927689ff1f5c20e841b09fe102c0359299251a45826d6c275014d1f5e27f83a5081601ac899928f22a2107c14b915289ff13fc20a8411074a36b42ee84ff89fe1054208800f074a102c83a87d71efe038406b91712212439c828923903de0e9c8f25075881601ac93d4dad922a41d23ebd17120e91e1697e85b50fae1f3a27fc41508220e9420584ff01c6035c280907489ff0be42d58dad082a10441d2840b00d6) (q (ReplayFast.packedGroup 6 0x3712749ce930a594b463a482e31d8d24261e284d108d122fe45f8908a59f179c34492cda39617ea848c2d721212a8e2f3868915454b1e39587089c071d2470152c3874646d40a752bd8992141295dd34905e20b5c63552b982e62de295bd41f099212c270dc0e506f9088634782209b7316941f48e1a9043208438c8db8a56b0d544e052b38e161c3462e4a5782aa295a518c155146138e61b08e38a5631c2c38889caa55f03940b152ad805609a2943c0e5250d4a9e082807e9baf05b46eb507b8d1e41ea94fc02d0036052294ec1b9025a0bc294dc4ed0cba1b3a27cc4f901cd4a6609b82f08e6f1c6439b528f8e261dec3b44e3f9c7e481239bc1370e6d36d63448db4a51b1f74463528b8e420d843ba5289825a05b40dc503b879a507a729c72b0c752a76388903a949b135494346db949a1b6436d8683153a15fa526c8ef1ca6220c526528784d200bca0f527b8cb21cca93bc317031b0744090818ca4df48147eec8df243e21e47ee52698dce14a292ec1090a0949568488368a47b2034539523b9d2614aa91cd24f24672324367523189da1b3a910c71f247548262f386809ce339c4368823b0c2147fe3928630a3d747e417a51e5879600b438987490e4e155c69682e302c547760b18556a38b4a1c46f51a98a16274a8d1c03105d645e628e8708a2e3142c6d991ff0a4d45be0908556a2a7057c899c51d025544868ba8e6480fb195403e51198036088a884c2c90545270638989c0a1d3375c90487b8a1c30d7c67250df80b212c21f3c3e70961435616b8139244245ca867ce4f0d4620a448287749c7338048b94e31a3f20bc2712ce311c4a1dc471c50c98e161c3c625509f8d523cb283fc1c901cd41ee32689f895a304dc09c8ad0934b05544d250778d1e41d638c89869bd7393c3438deaa0a31c648c24dc99b92393a80fc70d1f853fee10382689fdb08041114fc38d123f0a7eec5291fb71b9c1784fc38bce394a52ec70f027229727dec7191b893e6e3478d8c93f327e41b4478d8d1e1a1c62d4641837e1e322e5c63f0b95088632082209f271d748b74f9181e6433a786c1010105368e0e28da282e303cc0b846818d1e1a026d6c6891e19367626f8d9c99b3041c66c49158222245201fc03f1b593e1620b8f8493d71a8c4f54e7b838239ea511c715144539e63438e7896bb03bc5ae4c6d81de31b222ec4c108b921ae031886a90cf00d44334f8f8e1645e2521c59d14853e2e2cc8f8a922712d4489489f83aa227a788c5a924a93c0e3448f0283af075ca024e7f8d0e268273ac103059d39c631f8f109ccb0d8490a4e6183b60df2704c59d1c1123b607f88ec90c303ac430486981161d1c0478e7523c239c40468e651d0a39849d88e7f0dfa1bd44344dcf8e8e1d240c8802d24d20394a0f81d3006529de03380230e8e038ca0f806925c200ca2c3c1d50b0d14d630b853492931264144894914ee02ea6e0c7fb08d2144c1df853a94ef00641314a4d8dc615fa521c1870b2128760c389bb8b1e1c1c8ed49b7811602346eb494981b6098c017846890d3183c31d827a890b47ec17840bd81f602f2241c483136e1c44342808f011221a43dd89bb0e221a143dd8dcf154215644db84e90d0a023c04487f9090e290c24287110f164d4c4a4448587b612124a4ca77143a2a02434c9b70d0a37043fc83f4890b023c044855f149a13a41ea848510d221ec296813712913e2e0c38a509b9f023c0468e4f0d0a1c446f54a438ad6159c52683db148526ee3fc8484936f26dc3888685155e37ac047808d1c9d26de3428dcf13761a6c4db8a6a9b9f1a140468089043609f440387110e9526ee342898f136f373c2f388bd108e1a02494c2e306291a0610c892889073e2c7c88681134e1a1404780890d3626ec4e3848313551a067c5868113561a6c7c846818d0226ec342808f0112121443287dd1f1d1a064dd8681135613ac2af89b68d033e2c365870d011e023434d89770d02271a7c8c2c112ed3e3e6e789c69f17271c3518f8a9f1b023c0468e4f138d3e2e34289bb138e373c328924f11921b42534c643042e1a5c5344f8783fe08da7c1c68f0bf13dd638286369deb1b5477a83689ee71c1c18c4ef187263bc27b7c1db0b812e160fc8b849e7301540a54f0d87b63c0a76ec6870d221a3c6ab4e458d262f8a323c64f0c8e19646c54d9d882a3dc269dc6a90d4634ea69ec65b0c9234f2669d1db050247aa555cc2f1a4604e45bc4a758cba196c69c4a6191961b422c3c1290b0d03e607c8d9c94a3144c2c74a3983aa25ba4f6c7091172250e2f8803092270ec4239845692230dfc1be834f23b5242e30d909e91ab081c131458b8252162c8f8489f89a643a23c2c72b0c611cee35487751206206442882ff0dca18422e5c5e51e221aa451c45358dee1bbc37e87030a631e6411a4493875e12dc67087ad257e0fe221ac1eb143207a217cc103221d0a5e34a85f884431c6c2f28a510e65055617c80670442055421a840b0926105420b9171052e4272249c0650442019c17c8155081649bc2498f9285f31774033822100ca0be47c9840b02aa124e14b85ca85f310d4110806702aa105420b909d0e86088421a841700ce1054530909c8443055421a82f90822105420b8221251e4a648ad43b58b4a14ea17cc22105f2055421a84930a6a177421a82210a62) (ReplayFast.packedGroup 6 0xb8c4418cffa85e13e267dc70d2742517467d8cff28ae308c58a81371ead515ea2e8353274233ec67f870d0bce1a8c99ac5ad0f7e23bc48088830fba1de47b5867f06b64cd2a22c50b0a4616b4390941712024d8446b8f6b05aa05b427c4cffa88a157467f54458aba1944a224cfb8e1a2c4460e821b0aba33ec09b9294a463193c91846d38ca21b4213fc44b05861c343a5880704fe02648b687bb0fbe3c0c33c83d128ae1b4aa33c7bf28cb20d440f53a18d0e4e82a31c3d10bfd518610d827ca7f74feca2fc5e70cfd4fee45e882923f224149fd82f09f4f08647d3545d8b3a061c38983530e4e3d9c70485190b7e3cfc17191fc9e7f1d2479f9382a8b711849e95455a8aa2f3a7d3d3071f4e2502926d24d128151663ea88a2a87350e41c1545789be12a2a2ac4ed0661514e1ec864f0a1626e28bfc7bb0bce45faa28c711178a4ccc68251879ba60bc2391c5ed0e461a84116861089f30d4c8c3938289e713cc27c429d80d60a72a27c21b089d5136571930b15f9512e1ec9340a89304dca0654479cee214c211532f88a20f6c23a917110fa05b4414932f23b5511667e8c1b17861c34999544391062292a20c70d259d36b638791cb1b5950fe1ed89b8a87b0064015941ca87704dc8e04cf789d633da8bbd177240950e63cb88389deb196c1638ef4a85b1b44464942d118d50de26987faa86b0b04368543389921feaa18c65b05823bd2a17c16d1ed550b692791751d1d1b4e16186d2a853220c2bd5427910e21ec23a542580a606e2a11c8d5060a0d12a0ec1490175506e1be8346a7fb0b1c3685187803200ac9fe4bd597aa461c5f35419826e481aa0bc6a30e421dca455c7210d4622aa8fec37d23f950563df89010ef1504e16184eb0d461b4aa08c4d308d1503e2d58a4292471cac491540d85ae481aa05cbfb05c60d1c1ad87770dc24ee2a04c4030f0905de3fc887c802305dc9488010a3df47bc902518ba3163c1a05dc1b901f602ea9dec36f27795016285917ca8071a8c3674f6b8a163daa722c6871c891cee390873aa8030b5c38e82fea7ff101c72953fd82924f7a9fdc6e10ee94fe615e8382a7eb35d42858d68a70303749c0492f82aa24ba00ec093003a4f729f9d3d306894fc601080e6a7db024c0139382a7d7042491453e989d613b461353e78b5a31429f1c4eb0d9d4f7e1a993d1039a0d1a4fcc70b13f14f761a38349012a4f4a9edc093012a0d229ebc0d501ba07ba9eac18327054f4e17482eb00613b6e0478edaa40f1c4490352afa3c21fec9578556a7a306e407d81eea79f0b0c5fd52b7a56e12ba9e6c8ef110645f29e5c4eb24154f261df8468a78f1c6484253c588a2274a9e1c45113d53dfe7bf83689d1f17b43568e8f1e59397e23f8e5f0b894eae34393aaa7831b7c1ad867f0af64cd61289334a77f1a1c97c53bd8e5e24a29ddc2d505dd4ee610a82eea30f1a8c2289187276619f4128835b0dc60d240b6917ca76f11446f587bb11de09444149175068a0d6c9d94ef99df20da29dac6a90c8a1b3a9c0c1db23f9274e47788830f7620a42d6857d13a605b437186df0d064b6c12893808aff05b42bf53b38d4619f436e877490070b0c1a98803106e45b412892df06894ec638893ac933704e40ce427d8e221e2c3dd91f9087e0bcc13e809913354ebe10a9306a5ab1c7496a53ad8f7e20d41c453ab8d262fea9d4d3a117e6360410d93a58c9a4e7e38c939ea74705b497d53a18d261a3c5fb4b078586086c583539f86d2461446f86e521194e7641786950f8547168e28368a73716b496d4de18e2237829bec74926f94e6610d937aa72f04cc91e539597de4c2c650539399420d84684538f84363a529c3c721270d4e3639685f10e114e2e03b816aa70f0d8496d538587d212c29c1c26323b538c63858e30a6ef1b9c9bb51d9825a47629c0c35b06914dfe2839204a6fb0b8c511537b8f164dde8fc884705e64ddc2ff448585ae04cc24281a09c634b543c586e11c614de698c8f02a6ef0f44096853aa083410417a521d8fd648729bac5990a264dce02c80550a753936911816d1c993a563888e9493431ab44d092511e594dbe389874905c61ca4384536da3f24c1a9b5c7110f7d1e563ca8732a6cf0ae41c453518d2e1efa9a7c219160d26e650389b9115948a62d49228a69b472c503534b826e14a274dc7491d354d1602c83f0a683142c7aa4e2985ae235c714533f87b639da99dc217230914962929188a67304dc937533582da0d22999c21b259d02de07d80b6a6631bac3778630a1a7040c869532f84a236d28e0d1c10a594ca61718a9706de1ca418f88d506294c8e394831f06294c667d382f4a62f1c6496a5213a4264a2a7aac70f1ea92b2e09b8acaa12342448b94979815625e2988c8810faa05aa987c6ad18bd4c3602880bea617086c983c2d705dd121e1ed868b0e1e1f0c3c58fc31056211c24382711b5928762ce835314394a5694a874aa60b1eec41489a0a6070d3c4e0530184360bd25ebc68917ad3a5674a874aa5ff135407352fb869e0b8c1b78346a5f34be434b869517b14be65fb86991aad2f5e346868b17ad4bd68c0827ca5e704e493752ed82aa2762974c05101714b9e1b088c4a4df27f4937523d86c248f2971c68b0d123562970c3cd0be54b7e1ad8382a5af14840c4858e9fb73f6c29552d58e22))) (q (ReplayFast.packedGroup 6 0x26ec521420f887e027c5e4870d17ae083c5d58bef0f16101e43d893b15c9083e5eb809f087e2f24386874b1026083c16a82e314ca284438688ef11063dac0b6850b0e96204c1a985e7118e46242d489d319fe1c8433c94611811083e04f8bc90e1a10fc47788830e96204c3df890117ae0d4c1078c611afe4c2c2d68f6b195e05b4a05420f8e1a027c5e4843f11de1f74441874b10261efc4808bd706a63a3c5fb8407118e353c6208d5b19fe3dac36f93330e5a1a7c0b688d50c7a18cc1079382880f0d4c04f843f17922f5c38688ef0f7e220c3a58807106a101c0b68f6b18a6342461e825124360d1261ec21b22d9101e04f8bd7148a0d4c9f68bc923b64e0c46a840697ef1c349e28be79b5a086c62948c79422121c46344078bce1c3447787dd06a6476c128867f0d3e1efc480834706b6083c00c8e8f0b5225e45f3837527e22fdc2d692db0e2e1b84a308407261d2fde9ff8d7c880f101c31d4be786a60d1c5efc1cd283509fe0b6827f1b652f5e27c8bd58b3a061c1a9870705c638f47b385bf23f913e60c3859d09f12f2634b868917f526ee2d58bb084fb16740c3872105ae0d4c13e92db04a216ac4dd4bb18d46505c928867e887f027c6b8843f1ad20d4c5d8946b1ac92ec604f8c4b06a6061c5f2821b1ae210fc38687bf11de4ccc74a89010fba18f464b82e323b64e0c747825111aa083c6b7945f0e5a4d925d7d24109e11e16382878494cb31849858cae94231a5c3868c5323924e52463cc412616323a136c6970e1a1efc47792cf11921f74368826d28bd0a36152828c8bff1c74714443f8d2e1a245f142c39b0e35d45fa84871aa90af6a218f02813f0af404f8d8117e21a3416193291946315438882d70f1647e49dc42c3857a027c68582c3194610fc2ae8d66889f2994463443f857a027c6c08bf10d1a0d4c38787bb087e31545e482e317e20d14128821522d90b0e04f82bd1a162fc41618d8106c21a8c909409f857a027c62b85ff265232945f9821b0d2e0b5c386844e8bff0af404f8d0d17e6315c1a9821b0d2e1c343dd8e95087e329467d916c813f027c2ff82bd06a61a2438688ef22ea220c3ee8bd51373085c3868651259d027e2ff85e70e1a0af45d793290aba027c5d28be717622f7c39082d70a161ba44528680813f1a2450889b904361a24386878b2666027c32782d70ac631f24dccc450a1626e42b18c2c9423158c6268b331a52357c10d813714212ebe15e8baf174a179c344870d285d2ebe2d482bd175e085c3518ba6975f1c3460f865126652e9e344870d04fe2a8a4dcc6890c9e0f644dc4adf8d1219441638a61128129161a9802b27a928be1b08c988bff16747b38e090b5616f42df83d319ee517215ec2bd265217fc56f8c5b19522cfc16b8a2f0aba35dc5228d6a945f4ca46548c5b05ae1c4c3be8ce90e4e0d4c0c3859d1c12146479f8a2f0b7a164c1758ba7093206e4096920695bf17fc15e93290efa1c4c5eb8d4d0aba2b7c38887bf12020d4c5d785ad175a505c6494baf99362cd4a248d6095bf313c2d68bf68bff0af4994877d0e2635342ff8adf19d21c34994878b23f221ec64f8c3d0aba2eba61ec93b28992ebe64a930b17c52b7e344870d06a615743c5946b23f230f46ab821b175e2b7c6fec2d72531355e8fc809f05ea0b5c09b8afa987b2f7461e8c908bff353438682bd0efa1c4c2ff93e719d20b7a2ffc6891a9a1c341a9855d0f761f7ca358ba31886085c2f386890bfe0f642b18c2a9a9b0af42ce8f671c1216ac2de85bf07a633de0f180e697af1a1474d8bd699d31a1474d92f8993f327c9858bec987b086c9b64bf798b6300c3519417120a1e5c94d8563185d2f66423889a974f11a400d855d2839288651087768da7517c9288778857b0d4ca2e8ba7277e1b4c5ec8ce90b5a30f49e18c5b17ee1c443df88ef1202220c7328ca905c61b7c1288215057a460a61ec5ad1aae30f438887bf11de240444187dd1cca32241718cf58dbe09443518dfd0cfd33a69df8be91aee352c627871128252f661a98d1119ea34149e287111841121e22884868da71c345d393bf28ba0d4c67486d30b5a51ac67b93cb17b133de386874b11de201c409888319ee086c8b6825127761b7e2d6834523b60d6c0b692db0dbe15ea67bc7bf113230fc27591ba8da751745d38ce9277e1c34a22870d05861b4c6a684eb0ca23a62674d3bf19d216b4386835328d633dc9054ce99a0e3074a28864f0ac633a27abc4eb06612eb63518cfe974f2eb49d0945d1eae2e9c62d8bf70e22515a5d3d45d06a64e845d68f57266a1a8ca348ba70e2233fca2a855b17c151a61a993a1266a1a8c1618cff0aba4ec4623533597d2313c16193b09eaf0d4c6888d050d4633fc2ae8cfc99ff16b438787bf266a24046fe4bad8e1a16a49d08bad1eae16b4a34946d0f7e23bc48088831cca2ed4171855d19fe2f8aa36cf5706a64e84a35c70d0f7e23bc48088830fba4f02a34cbad0e1a515e16193a127594f062d685e70d461de49e087729eaf1c349d0945d1eae51165d18bed0bce50be3dd87df0d013d5e5d6870d06a64e84a2e874b0da6201c628821b1d2a45b464f8cfb84a20b8c1a28bc986b63bf2369c70d0f7e232416186a30da52f0e16386d2975b1c342d4945d19f62b6c5e28bc9173a179c2ae8bc3026e51149168bad10ee) (q (ReplayFast.packedGroup 6 0xb549d0870d0e96204c177821b13a5004609880110b4e0ba403e8707013e2f2427c8bfa82630ba4386809f18c2231c5d4401180fa0b8c10782e90e321c340ca832b0a0e264c4a08bed131e26345f18bb50a1616b42ff92050bd217ac46f88dd10f24d848ba84750a523dac91183dd026200424c9c07d041e1c1c71e85ab0a4b1c649bf450780fa083c174871905aa1c340ca832b138e270c5d48c490d2e141c62893e70a164d7c1b488df11ba21e49b088d71cee45d42948f6b0bd217ac1ee9223022200460df80108a0f01f4174820f0e0e38f42d58507139d0ba64bc82e8880f044494942f3a86e4aba174c2f305d2083c03e82e305aa1c1c04f8407176e2fbc2d687210d12156c5e886a309da193c8f944078b4e2f5a179c09f05d2314c1a9868928d50ba6203820f0b4e01f417582e905aa1c1c04f83531f16061c2c985bf0b7a09f40a082f3089616ac8d985a70d122f5c4c980310ab611845e8852517b52f5e2f38689179b1c349cc452587ae139c72f4407841e169c344807d05aa1c1c386809f080e149410d8bcb0f161d2c9038847107a04b41c4853b07a20cc43668a068a4b169c2f386890e1a4dea203c6890e1a027c292427d8b4e14ec0dc84951b8101f604f840704fa01f45d6d3a91b0d01f65eb85e700fa4e8413e840704322eb482886530ab62f325ebc407013e2fd45d6c07d274209f42d3851109f12aa63958709128717bc4a1407d84fa101c03e8bf304361a5c9d2820e80fb179c344820f04fa1c6403e4a658d121c346e24a119b724b449c6803086e31c541a98513030e3cfc397837084fb101c62b8407174a284438c827c94870f8c29d4a11880e027c62c49d3a5aa2ed22bdc50b0af5273e9af83688af7237c46e936122ea39342bd427d8bce1a2413e4407a0ee101a4bcc70d0d123ef24a0c6970e1a3ef2463c6971f7920465228353030e1464704859d2706164c2df85bd00320084017846912f23bfa36fc69709f110fe344931686e30d4c0c383711c11101e04f8749041e1c5420385110dbe10fc54b872f128113e63868810887f0d4c38a85110b4e2f2438685ad09f2231c0b689cf04361e2c3e1882f087e15ea4e7c5ad17920d4c5fd8bb70bce1c844e78251068a0d6c3bb8901120a4d843cb857d0cf2156c9188bd0939f16b45d848c797921c341a38f3f06b61c5c96d44f986a61c5428885ad179231846048721118e05b427c8251068a0d6c3bb8901120a4d843cb857d0cf2156c9188c3489f316b427c48c798c22f241a391db1e7e0d6c128872b261e1b4a408c21b10221e2a36fc20f0a22101c38a809f17920d4c3868749118e1cbc3e1882f0dbe25067a28262918f083c28884070b4e027c5e4870d0b5a231c3c587bf1022240410d8bcb1cca2eda463cc25270e3022408c84723f20bd4177812d0dca518c29d45259756519c61244f998c230242f38bb0887f1b8c9bb4407841e027c38684070586314c5f78d7f0436156c6978657259d101e10785a70e2a027c5e483530e1a101c288872f1e7e061c6298bef1afe2ce410d843f025a14ec1e891cb1e0510fe9bc82f5101e20443ef87d30ab625040b5841d1a5d101e04f8407030e28445f74407841e14442d38715013e2f241a9834723b6506c9ef8f3f06b609449c0812d0e563e2c6be8c531afe1ab49fd43718b7e506a161c35327da0dc213ec6552675083e04f8353041e360c5fc8d6d1b1a1a34387827d0e0e0b541718cab0e421efc480827f1af2142c4e993ef19fd09fe6558d8d1c7a16aca0b427d841e027c6c18d6d1b1a2fe4346835304fa2eb46bc427d948a2ac41a981870b3a476c9c18019005e382428c93810b7a164c721897908d1083e04f8bc9041e2fd462c827d04360b8c74a8ca684fb09f404f820f17ea316410d8d870bce2f2421f870d06a609fc9fa92cf0f7e23bc3dd878b0c7a24043ee87df10aa3a3c7818ca71b0a0f6454b8d3504a2235433f84030d3e18d213fc09f1552149213ec09f041e2fd462c821b1b0e2f2421f870d06a6343c27c8d7505861d2c47785a9100e220c61e825104fe476a107c09f179210fc3868353041e09f45d58bfb0bce101c38382e3176e273c5f7850b10aa231a4e7c09f06a6061c71e93810b7a265c4c98cf6880f027c1a989cf17de142c2d68a4302da3dac203888690ab0b5c390885494874bec1a38bb706b60b5c3908f5b2429273e04f89970a4b0d4c1b8c18727060d4c0c3834706e238242de81e327e109f6107843f04fa0b8c16a8707013e2f24386944f013e2f24386835318c230242f387210a4a314c2858855118f221c45e89032781149604f8353030e38f49c085bd05e7272c4e78cf684fb083c21f809f17921c341a9827d05e635fc2d687bf11de24044418f6b02da4bec1a38caf06b64852179c09f17920bcc54b825114850bce2f3809f17921c341a988c704361d2c47787bb1026220c3ef8a4304a21b7c65082d70e4214941794a438e1a23bc3ee85e713771a8c33f48c7813e2f241a98c0918a616b4463816d1ed620bc4839416918f16b42f391db04a22ec213ecbc90e1a0d4c0c392fb068e0d6c4638c61195e086c13e48c786a6061c8ed8251068e0d6c2ce8bc90e1a179c46387bf28c23f0c48086e10896503c3bb48c786a6061c9c1859d27da50f40c392fb18120d4c8ed8251068e0dc40f193f108be) (ReplayFast.packedGroup 6 0x29241468a9b0e3e1aa433f909f06b61ee492186390b951ee60348067063e0c4a33fc5e50d1e24044818905114e21443cb8e70851b01ac03486610c6903d61468a9b0e36481446e917511ca1e5c40288df249e487c32d92210d52427c0e38e5701ea26d43dc8219153103d602d8a9f0d521c6c3438e7f0bda19fc9da8ef9097e18440fc80f49caf196c16086931df10a3603580691cae394a07ac0f50519395e38c806915321a3c32d80650bc6461454f86a31df2091c11d8fba946b28d41638e5700d201ac31a815514922a643478661154a18f477c86a3153d395e51a82c701ae0b4454d86491cae199416386491cae1aa43a1911e9caf01ac03491292246183c87b4e4d9e8a431a714c62d0469172e38f85ca9c0312dc7c8498f816a263a136c68904d9121e2ce84869bbb1a24a2f4a078d12281a01fc0ed007d33a62cb8ce8830b16740c24dd38e224aca226c08f0899327602f92a4955b0d5c55644ab81fe3272254c4ab0ec612a26e2c41b007601e26e0c70d26a136b63878e929b330b240734d85809201fa6bed22723f64d226bace010e6535c616c8133210935be28581351ad314a490192269abf461c5f94d5b8d0e1a446ae4d57815244226a6c04d23a934fe0af83189a5312fc2ba90929a331c1c72c4bbd8df21bec095431b86361f6a00ec3530126025406e8bbd003926362ce898c9a2b0d7c605462b8c561c22295c50b0a5534360ed837a931b26342c98d9903aa039a67fc72d0c6d2f569e985a717aa00c267dc11f037133de0e491f099eb00c40c193dc84f3509c8d4425584aa09e2674c5b71c0d32e678f86fe994b0b6463d4bed842a2fb264fc72b22f131f6049809523b531c604b8c7098f70d7c19a48038dfe3c7c0194185830a200a113c2270b212d760208b5c98e30efc01842598cf20962626d4210065235e1e58466901b20341774573a63e235c2b98334987b1c448644407855e0cbc2034bf78e42395a5f9c35f07092fb69fc8dd30f712f5e2ce8521030a2f5c5f3d4110b252f5e2ce898d0b1e11a40c291cc830306042c74bd5827e060c9ef4aff8e5a2ed438449c393862bfa5e8c03700f1274e4e98fa5233643125e6c2150f712f2606c837a95bf2b7c8a44bb78826107c7e7453d8a7a15141024bb585ca2ed2455c06911552ac62a0870893a72ac44e94bb585ce00c25d6c71922ed2e9e194814e960f073c9e84aff99720d9c63d4adfa29a1dc48974ab1848e08ec7d84a659fae44741209104948b02d44ac4a118e2237724e9d0f123363f024e7c2ed1171271e02b814893870d841af8c70937b058472e4993839a0dea374c6e921e209147e0498f8b52364a4c6c59d0b19261e28d83ce92f326f41b44941845a47b2466c2c7242d231e3a191369157019c070837b06252046348874a900714842c746e9848609347d8460b8c161ba22ffc4ed09d634622f5c2c7119917a628f84688bab1a8c8f9457184364102283c79d0d6913ee247876889f31cac31944f7a2160bba13ec7071b72061c13e4487830e164a04fc09f087f156400842bd857a45f21b8c0d906f909f638391b328b6164a136c5e70cf9027e83b809e84cf0f6c13e409f813e0dc45e482e30de60b5438680110b460d4c3a4826d0d3a1da43bf84f9087e121c27b850b26820f6c6ae8c8f0bce099a243cc4118c22eac2438c5289f3004438385d51c7909b600881e704d910fe5e4870d1ae2325c6b285e704ce1a8c38687bf154624042b8941684db004427a8bc905c61c342d1843f04da13dc28587c3105a14a409b8b1725ce2bfa27bcd0917de32849c98b0684db2f246128c61175609b4629443f97922f94625938f192d027e3868011013e10fc27a84f709f235746bf83db08ea21ec9df878a89f3027c21f84f70022157c00884f5277e0d4c27c932f2896347a27ccbef17ce353a27bc09f087e00449df8d711a8e13d46b2870d06a64eda27ac5b71c1110fe00885a306a61d2434e928e813f0dc404f81e700210f764539232813f2f24386801110220f7421f8d151afe1efc4779341106a220c1e883d91a7e13dc27a93cf013d13d62d1816d1b66112c0d384a8887f179c5e4870d087e50bc5d5443f90220f745e480110b4610fc27a826d8a161a8c13644f587ba2044629821b18a62ce4401813723d510fe2af8d0928a633ba1eecd0117ca35c4174c6a305d10dc62b0801085d3085c56f42c3a85223ba136cba71eaa17d4136427f9d1a21c213ec3d91a3d027e1a992df068d01f627d84f501cd0046008807d1b022fc4346809f20ea360a03ec01100fa027c1078d8c80fb01f4107c7192742261a098c7190b5a4dfa03ec011013e2fe462e87110d1a01f438382d505c632ac0988d790b5a22aa098c011013e083c2d38353030e38f413f85930b7a24048ec827c80fb01f4008809f17f23174388868d06a60b0c6bc85ad0f7e1eec47789011052220c67a407d8022027c5fc8c5d0e221a34689807d05c632ac390836117aa4e6c6bc407d8022027c6898bf918ba1c44346820f0e2a2ac455a83530e9229141b88d790b5a4f143df87bb1ab224044148e8f1cca14446c58a1119550046008807d18ae027c5d6407d80fa10fc098407d80fa004409882e318021c745324131813e004403e8c590e0e04c42d3868917ea0b542f38bcc826325e4107401180fa0ba4098801105c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13141fe4e919cbe39fe182900c88530ecc1d89013202210a40424445848608ec120901b200a3db43658445202d39862458e7e9be3091c8024ba187ca048480181c1037e406480783931cc12d2e365901c8c33394433f46138c32184a213c42712152d168708d128aa7152429f87088a9f153c2a9879895bb3a5c748847d1be12b165628add169604dc5a24add826604d45d04ac595ba2b1409c8ad8830316740c05149875e3b0a6eacdcd1baa430e0298715077e4522765cecb0c0e18247a84ecb9d96181475a4faf801a0fe27d1ca6521ca441411e8fd694cb2994122823f1f492996862824b1f611ba63748a649c67142c719857881bb170406e80e69f43049c0c5450d8a1a3ebc8618fa10a1a3ebc8618fa2a40704146c24faf8a1a0924125823f1f5d3e861218fa0a3fb10542068fe8a3eb142c8c8c68b2799416628892c6945313ac2e64a178272481a3dcc7b90f85243632d890c844f285c5058451145103763a380df01ba025c049822695471c345514f718d36464204ec355069e0272776c16520c5357e16c8d5e922318f420b8f70921b243448880dd01aa3bb248ec16520b1244631e92591222059c353891c9223037431e9259012a024c43589110df60e4c22a50c3848a093412590c298fb0b8c63e4ff18c123fc27bac6fb1ee947ce1d984bd07fd21ae04a809310d547b604a809306a20d22435c34f0691116e435845b1cf5476632a821923894736017802d05d93e9e3448fa6a39702b41a8869b05420a8c12f810b270a00c23cdc6550f35276e25884ad07a2112c4ed51bb86a246ec12f93f2a37700c40c493dc84fb1d2438a818704fa0e3c1a340fd854203f405c42978c9e0a5a8d4c2db025e0bc28d0c35f26b546266ef91891ebd466e080825aa31310547a74f93832a448a013c6f30ec2009c04a8015012231f47c9809ca11b423437285fca30f03cc0788efa82b3043c0ac4f538e3a3d4c983518598ba085c5d5518398aa085c5d24b4780b22d1c1f8517f843208545f8517d8dca0bba8bcc7130cd91fbe3f789b4a2ef124407f84c90a0145b692d85f8a29b12dc8d089b4a29312541f95125893e369a891c0ef136a11dc930511da5ba0292884c1c312c917962f291969b8b03cc6e250f78d124d326bac71d1ae943663268d22a19b2e2409b8b5aa193100c84fc7131e3d426e328865b1ad94266396831ca11713e472984030cd9421635a92d9250941f610c8978a0f7441484b82fb226141c60e49388a0bb0ae41e94cbd8e2a0d6465e5041842e4a1251cca390b193f3e463915a9f87097c1a549d1803227423cdc219273d1d0608081ea8c97136c792463986ce1c7432586390f360da231cc22d0c7114362868741048208f486c4741a19a091c87b43958e820e527dec4b7097644927c8c02f004e008400c835327e53e2e38a87470b321da27adcc4d077e00ca7aac36705ba0cca577c70f0e222bba79fc5a70a751e763438f3f105219f49d986d90f393cfe48287bb0dae1dd279ac70f0f7d3c7e32d8f1e9e5b085410b8c5c97372e6c601821517652e6e10c821717353c7e32886491b15087610e80e69e0708e411a830b0f311a7624e869c9dff044c0bc4ef99e8a098275fc56f09a63d7274ac3b3097a0fea749c03500f12f3e349868f179d39fe26493c89ce3005c738433585ba0cd273bc08d01164092738c02d07dd273e017802d139d332e0828cca9ccb04040e581ee9cbf081c1194e5783964f426aec10103dd22fe45f909e954b04d429643cd8e06163c2c983cd28211dde7ad8776953f4c442964a9b8b6a05e493e888e91971a8c1ee9284852f13a41eb86cf11960a5a146c6b506b60a321e9c5e70fbe20a41e985fa953348e433e4a7b80b231c253cc4911d7d2946386917e94931a546ae4a3d8392062a51ac1b71e6928360e6926c937f07144b249b5897a0ecc1fc438f87360e3c3b4415d838a05724cec59914a125562d585c69207061c383834690a30b649e34805a3f606723dcc7eb0339088611089f28e2f0d4c1a3467f85b20cd231cc2dd05fd182e208915a8af7169c8fa454580d601a4033909b2116183c84c42218a8a0884393855b14ad08862a2872b02aa08842ad8a4e84431cbc2a2857b02aa1c5c2ad89d905ae088430584ff025a4212305c54502aa156c51e86910a8a1cbc2bd855b02aa4b544ec42218ab60f440aa8221149515ee2ad89a48a8b1cac39787270e2e15142bd8abb139627fc16b80f514fe4ac407080d700d601a400f801312a2052409b86390c162a4c70481ea8c1704dc2d6893b0a16417483e860b10ed18e64ff80e100d601a4515837f26920d9c404905920e245d43078f2c8af71514395872f0e4e1c5c37d80f501c201a431c8999135a26fc902864506ae15ec1bf899d06ce0c9453d457b9c1226c42d6857a8c8b038406b81ea8c731cbc31c89e12672248231cc7170e5618e490288df243e29e46fe894a8c730b5c38b80f5240a23748ba88df243e151439392b10c8a18e4354922114ce16b45068a6f1c12255453946398e2e481446f921f05e204dc83d89468b9701a403385778e0a1bdc18c43d39bba0844128829a81eb26d454c82190d1e03d49d28aa481eb055452480f500d601a41e987250cc216ac94b863681eb15dc07a428d85720eaa07aca3502aa292407a8aa5051a2a6c3248a9902aa) (ReplayFast.packedGroup 6 0x23dc80741fb805608da068c0612002031c08680d10966135c26884cb2032405480b81c5011e498495040d1802e0a2c156901701a24a9c7b640d183f6402c016828b08120904803862101a10ab612e9261005a0a2c20486030a3a018480080c7021a37a46f381c509724a8404580052006401c09382b4851708bc7b681fb201610c4068425d8a8640620fdc01f004a01d46f941f980563a42092c2e722650346126901a80c3009400f807500c2039c12e900f01a2401c092901d088a402c806830707220dc2092c02501a2401c030862b203604940918de91bce184c35e406184ba403c068900700c20484801808b0246031c01280db09660a2c15681f9202607ec80e8b9909b61354188901683f71114805900d18ce0e441a582ca83f30344803828b055a40240fc84b301b6097480780610242400c04580c7021a135c26884d92032405480e81c10aea19e43de81fb02ea0cac22e84291eda09048068c6720150c4680c90150382485c235428b81a2498480b822f1eda03c4145900a855b097480782ad201a0c1c5d042ad8966036c12e900f01a2401c03081212006022c063843925220ab480e8445201648cc16842ad821a00ac26d84d5203240541568e7a84bb04848018123021a00ac1ad825d069a4a4431284db09aa406480a8e7b065e0c42312c25d01a2401c0928123004a37a46f386250c26406c315c0750486091480592991ed9189635e825c8aa7507c234859b0b1d0d3612e833b0242400c0df80d1200e018404580c7003e009403a84390966039c1a690190aa612dc2aa90128aa709740909003037e022c06380d1200e018419d8439004a007c03a84b307f73ba4073434d89723ba219dc01f004a01d4074926101ce133c80b425d803e009403a901d04ba03a493080e7202e13341fd43118622402212ed01d0242400c0df835b01a2401c030808b0246031c086802d00560c4480481f9065e0cec12e8679202a0d3421c929102fa15bc8e383fb8ee240621a6c1230242131c262901923ce404a19dc08b018e04343fe92d3252248d40be84c5098215bc80991e120290c4613490a504c5034690980d0856b189c3178708855b0cac13441d7805608d2068c02b0465031e063802b0466031c068901d056e153a068c0c7021a00ac15684cf09b2136c26a90172026406480a80d1046e0bdc90b81d7200205748e989b483af00ac06380d1046e37a46f38121024a0c44187900f1c9a3c9a068c2ad09b2404c26a90150766136c80c84cf202e031c068810d005a005c00f80251bd2379c301861d2036104c1fd884924fa075c19593d31cf607d4094900283af0ab430184d5202a136c80c84d92026031c086802b00ea09a480482af201e0dfc0eb82f71b464002156c0c7003e0094015807501ce0ab41349009055e403c11a92af25350ab6012801f018e00b400b802b1bd2379c9e9851d046a07d6312862a8197429446a834c818f401c159900f054e402c01280c7003e3ca2063d007054e402c159900f141a0ad480e84d5202a136480983b309b6406400f8553202e0ab480482a720160acc80780d10196031c086802d002e009419593d306820cec80185751cf61f6c3f092bf02ea244c8088cd3200a07d43c380391eda364492d92508aa70ad480e8075099e49b2104cde91bce082410585529e4f0abc80448f389760adc962428f888a402a145c22f1eda042c03a8de91bce401c11e900d200a3c9c1d1828f051623ca968d00f2466365215fc2bf20194b3e30183fc84b30ac412c52b38566001a930c0f30d713b662068bb880eb1ae403a90071c530904918900a993b3d1413447f181e21ae61178f6c8a9f39fc807415b8c4208d203ac075200203640ad8f6d236a0064909823282b701d480092b3203a403435c8309110901d60ad82f7045e3db403a92b300ee407435c81c9039e07fc7998ed9203238a4301901302ba130c967415b81b208cc00c81ff236a3db495986b9203901d60dd8f6d00ea3ccc11a8f4d0472401435c900905ee091c930901d011a0ac4805900102b631cc80b854f01e6072476c8c9c80eb01d40e5900080eb4b4480d861d203a188480984c51eda01d47b680d9046607fc802824720160b440adcf6d201a091c1d1900a80eb404c80e860303760bdc0ad87cf26aa0ff41ff80750012003464e82b705621fc480752d19eda036412691a5a34a403235cd00504961ae480d52cf8f9e4d541fe52b3a01a4acc80d80e501b2469c80586cb202e4b1e22093d8a567036436491a5a34a402a35cc0e50c3a1ae290dc00920120ffc3018f4c85030a041674e9185ee08ca4a7c10720151fc67489008845f253c80d8b0b24364012005c4330105001e0e1805f05f6001496292a12612002c1174005800a001c3f852b1a0020c3c80752af8c3a406c06d80d901aa4abc7b681052532488480b52af8c3a092c80d454f9bd2379c25b84b92026153c80c52a5838a07048008d9b20054a6e8068b2f20094a66032810301cd4a4e04682af258949b615382ad201650ac8045261847a403418490069d9b22e4766525b881a4044026840b23a949461fd86092035490e365900aa47304041238f6ca4670e4480652319b2a0e8c8065223802e475290dc24b04923db490d900aa4431b34805521ba01a04048d25217882a10347b687b32021484e184900ca1c3)) (q (ReplayFast.packedGroup 6 0x1e2311c4bf1dc5187e02a80510371185651c8f62817303ec02780b88c27191c69e454fa29213143c845358ca21a4c3548a6114d113663448a5088d71c448c943b587d20ed222ec7590961116e2f784050c61115e8989111065e42c2222c68f0f3510b603b8fd6885350e43684427877e507a1fdc8d521310dde09a8e2e86e300b400d8142869b0d345c1813318850d3609a813716a90cee04b806925fd0c5e26484910ff50c5604b84d31e450c4684a906b02ca3f4a185c1c90e810c1e389872924b24c8c18b853515610afe0e481ea855b04e4850852c854f1a6405092f4854b0f44225898e851f00c428b83e31e7d0a2e06b93eb021229ec256425d8d360042117c70f2315075e34d8a4482b71c1437b8314825312e40e3884280eb012463b4001897203bc23b857502f21f8494881750f5e115c00080a4800b01d4083900b000a0aa480782a7200e48e494d4005800a01d47748129202612e412e4129855a01d2002c1d7200e0014806830511e1001603a894f000a08bc7b68247048204a480281ff200d04a61178f6d048208cc8034005a01e075c8038075129e0014046900900ea3ba41178f6d049a406c0ad8f4c800b04a480081c300ea03a41178f6d00ba4b1495f828b246200148059011049a091c80d900521063ccc809860303f10a2e7748074800b08bc7b6807501ae03540028de91bce48c4805900d06060c2c6f881ff1d9908262b1832883af08bc7148f6c825301d4083900b03ae001415f4075a34a01d40eb412583fe3b4203ac069234a1fc41178f6d00ba01d40949017255640540478209202612f41d9824d048e0494802900d203a3ccc597888506120aac301900f2002070c92442098252405c03480750996039c014890d203618842168c848253469415c81292442406a094d1a50252056e30e8b4a825304a480991a5057201d4921823502b62a0a030c50100c2141434d8a18840f397c44282a083f701348da41f9896e103447a415ba03a135480a84db2032485c1d9808f00c64984259820720120a9493892a5038a071c95841298412056a092d2312016406c2678075045e04247b68241200e187454140d18212133c96340c7877a109a030c5010b421412004c4171d85001e0859324800b034480981252006001426184bd096e406480a90170b124662002c007203a04a480380052032007c012822f0c960c1c7b64007800a40640fc900b00c2400409490070012031c06890130c1e001a0fcc12903af0a3c803412982520344809806120020434015822f1eda10540eb860307fa21348e8823305ee2afc2a7415d8b8613c2094c0052032007c01284dd202d002600f802500ea03a493080e7099a405a002c02b000a401c7488005200e00240309001038a049480180c7021a04a4950808d20120d047fd4129805604a2004c005200e00ac0fd8009025307e430182348013403c09480d120260434030900103f605743e79355000a401c0e281252006049c063802b254200241ff86031cb208da094c0d120260434030900103f605743e793552552001480381c500be031c09492a12526486a094c125200604a46f48de71e06180c0fc41fb800a401c17b806101a216ac0929003025200ac3eb8236800b0184800800505f60a2c807400581a2404c0fd901d0c1e018480081c5018e04340fc800525410a2e147900b00ea0bdc145900c800f001c96841fb851e402c0309001038a049480180c7021a01d419d81fb25420bdc17d900f072e041c1bb818303d107ee0929003005a00ac046808f201207ec80a428f84821ae20fdc4d504d20624a0f4125804a07ec805801f00ea1fc414780e701a2404c09282ad896e3ba2092c125201e009400f807500c205b40168017055a0bdc1bf93d322650ab60458061200206f40fd900b0fe20c42092c1fb024a402a0fdc1fb203a007c0128075067637cc147c1fb203a018480081bd01160344809805f018e12cc26a84cf0f7a405480b93550766485c1fc41258fe204948038061200221b40689013003e009403a82ac83f703448098125200e183c0309001021a007c012807503f60a3c07492610fe207e4073901720160bec26684c9201e403480c9015072223fc22d428f824a401c147806120020494803834d201a0bec80781fb00ea0a2a1a6c0d1069a404a0fdc0d12026131409290070c1e018480081bd0116031c08682f7254207e6068901300c24004086801f004a01d4074926101ce405c26684c92032368c80a412582da07e4030802b024a08da0fcc02b03f239fc11941f980c205b45de802b03f249843f89017201608cc63982e7268d07e60fd901b0c3a07e40689013203a0d3626280612002022c0de8311821a031c95041fb81a2404c00f802500ea07ec156c4b3096e0fea0fdc06101a205b431e81fb067640040de808b00be031c21c91d103f222420fdcbbd0f0a18c4381812a81a3018480080d1055a401c80682fb201e0bdc03a81fb20160a2e1c8837c83f7018480080d1201a0bec807839303f60c44311862900c2400406882fb201e0bdc0168017003e009401580751bd2379c145431180c2400406882fb201e4074364901b03f6187c30a80d105ee00b400b801f004a00ac03a8de91bce468c1bf43078482402a156c1f901a10a2e8d1837683f7034417b8061200240340fd900705f6) (q (ReplayFast.packedGroup 6 0xd3c1a24ae9a2be445433c915695cf0b3488d47f799a63cdc4da424f8fee093a56bc0b50d364ada34ccad71ab21a645fc4ad78d2e1a545ed4ac98432194427b4ac782da4d6a4fac6510ff90bfe17f838491b71c3446d499b8e1a43da4c5c2c70e1a1a3c9d648d986ba4d62440c2c7269d21de38e922490a313ac36a48218ab6051a039c35506b201cc0f6427381de09ca405c68713f11f565b18133160516de1ae8d748af3202c1b443658d4602021b1c6a30d0e398a1a6c02d0036052a191c71924490c6661283190c9a308218cc9f90d1e308216dc05911b10b4e1a68b2b02722bc2139c477096a0452076c17302660c8a039c31906b20d442b0855904e601cc07682d3171e29845c4873716d90b4e55f8df316c903b62db8b5a80e709cc2b085590abe0c641ac835100e603b45738abf15ed03b607682d3182e262c60742d39ade2afc62940ed98962afc6064073904204cc6af8851272e0d8c1b2807319aa283c6678719240a4f1c71f88df11ba239c37382db0fca4d848ba87d3034605a407682d32542498c260857880e70d941b193970266357c93789fd145a330c66e922d10ee22048ba87d5102605ac0b491a900e60b4c9508773098238ca428c13313ea266c1c28cdd106a21e4916482190a2298409c8ac7104205cc595485195922cc44288b04959349bc59c8b0d245a0b640b9887725e231ea4fac133133633546be8d6493370e1441a8837243e4d4c70c4737a14248b2139c5590ac20c641aa83590e6e0d441358273183a306c6128ae9131704d44c542738e6e09cc6848d01235e35bc58b42738e6e1c641398b11161e2c0428581391ad109ce099827324de32ca39bcb7116de2dd45a88737159120166f0899a86330c6467190748b6f2afc5a74323900a4d2218cc3591c5a1d9c1a88e0d0ab2157c6748d970b6e0d5428c83230e5e39744fa83290631298656b90cd026a04cc62543199b2e298418c4323828e0de419189c320c6393456bcb3115ae04e457b4e4da0c6365c8478165147a488c7e54e2f86be23bc96d92f10dc231ea18cc7610ea60c6250dca1b265938b62b08e0c9c530b64a0c4c4985b208646244e2584320b641af880c9c1b0d641aa81ec9be30d7c45f42ad87b20ab2652c6670e8920864108ca499c70d641a88df106aa1a3c543868719c52afe55f8e2a9be749bc563cdf316ca04dc5634df3827204cc5824319856a0c626f8c35506b237a62ac81ec9bcf1a3c3438b3e85671a3c59442af85660abc8774ce399c634446af80809b4f1bec37987010e0e32726d1c36724291c7e27684e91a9117b638f85ec9b23104c8fe4d8f8e2a41626abc6871375095634682548cab195483e48558056215269ec3571aad33d61208f2e99a712f48494c1588563052085c10b14d1321625b8ed888b71cac22d4c7783964bba521c5a5148531ce0758e9294f3132453c401580520052633c5991c1902e60d780b898c3110c9014c5b811239da62bc1d12489183637a86fd0d6e183431b40ff81fe4492249c40d092531461a98cf4931b14644c64c498d124932369c6890da530fe344943e97631a1c5d84c33878a47925ebc70f2391215600b8bd6803b1c4442a4015802a0072611c3bd078e14ea60ac4cb14712ef61a793dc975303ec6d34ba18e161c4462946f181f61bc25ccc05524312d661a9835904c12cbe02983bf092a0fba57ac1d31c850e361c683990ed11be637c8f7286e7414c89f408181020dca4f2c0110d363a6a3ffc2c7275902062b18c330aba31240408c5709da1ffc4f28c5a921710c448547f38fe622724e4c6cb0711271633086a68acb1a449f140818ba20202161c17305850206040877b06e731843c6907481031e3462d8b2f17321584630836911ca1fcc46f8ba118462bd4a188ba90aca30fc34d808103ce0dca2b2d33f1892159461983d700ee108a1b9cb590ac2318457a8c5b17322cbc1b488e50f2e1b3c34f88df1742308c4e289c90e2a31240a3933f026a30fc7168e211c4a0dcc192408186aa16843b481e701012e662b08b98974315846308b2f1de90dde387837697334d7c630437386e601f2597cb2f0ab231225a4c69b1c052cbe57a84df169230fc2d085610abe3184619871924f6237c47493530fca21e441e8b9916b2079c6118bf3103e30545d484f5165e3c425ccc70f026a2d2c294922d0a5a2ea42848c5107a21a6c2c784b102da02640cd4b4b8d261e2a597c3d1165d2d2634884e9186615ac83a8c60965f11d4628408196b21d243a38dcf010230540b98c50957f202c5f94ab19862224660c889117f92a0e35186a91b1d29a6267850494c30b8c0938a3c8c23224c0b145ed8bda1ab430841818b7e060229ac2c10a692946386870f1a4517c62f8826887bb1a3c35183dd140d113e22786ce948b14e43234a398bba2282506c0571691253e08381ee91ff473465b47238c921c8a47ec05711f923de10c93190d0123d62d5899c91e31a447ab48bb8e1e38ba17fd21105fd22461b088be90db1c7439a47fd84321f5e38887bb0e961f7c40987d68fe31a5c10d88a7243e1f5e8be85fa8f7b1efc41a8bf28a9f018c2a747918d4622ea3a0d0c521ba0bec84346b9888213f227bc2d909ed109e26984268c8f015c94f83f08c5f309c1ed8c288c57505c314d2d9140d18963518ddc818b21243d083f9018a) (ReplayFast.packedGroup 6 0x472a10ec0130439245e0098d988c97004c325490380263142457c013131922ae0098bd48ecb004c638407d802601f23a0c013176913ce00984f28e37004c9e946e380264f7232ac01313d9191600989f08c73004c79245fb8026390a2e3c0131e51165600987648aff004c6ff44dd802613722a2c013177513be00984ee81cf004c0734031802600c228bc0130a2d0e0e34b83828a4b04e409a8aea889b0f6c58c43c188a22a8a1c1c21b1609099e5a4809e845724242ca422982663e02112c38304a20ae44c842218d364ad2104c359016a263c0dc844b0afd05566918c2902a71a3c4fa40e181c24a120a8c8470dc617ea098c64d197d03d634d80b50541038e3cb868f20ba1b42070cb75115d035e3478a1080e345748ab8575216d01be1a98903090d01ae1cd878080d3349c1338d3880cf0d4c733406584be16a405a806507820f2c6c9406580260d4c6288031068233ea011c013143a38f412f8b38804307240d281e8803f0c1472f40138046158401185630046463c010806900ca0884009845507461432009c0670046463c00f801302aa269452582190aba0524520892f026e412a033c7430045016e1d783de8047008c52b805b004601a40328325231e19b47d1405b82aa008c397805b140a26940aa80230caa292a011c55f00460c9403380e301c2170411240678262157c2ce864480b70084034806705c60dbc18e40238abe0884098875f0eb21d8c07a8a7701c6038406b806900ce019402d8023003e004c2a2855b029207ac0d58a350b521674233820900d627fc4e58a7f14da2a4c09b8f7d20ae410c834807100de08ac114815102a61132035c0e30046119c2ad806b135a26644d48525136101ae071802308ce019c009801f0ab60524035863922e6237c47388791062171c2d585570a124d2c5148a588c7327844f381371c4e41a482285750b8d15162af81310ab6247c49b895125e6245c2d4859d126224f4104892122e6237c43c847507b6251a104c0e301c217041044525a2e6237c4738879106211d481b85cc8263156c0984339847636ea180d1d11c0104c62af86450abe0c0419c802101ea038c07081310b5617040c392fb0a4a27fa098c0f51c1208944ff813113cd0ce6180855f01ea0ce42a28a7f0c723824549894b1d1118e639080f501c603842d585c10b8e28840c3889706b645d438b87730e0a1c6a2a2c55f22e6239c418854512aa03d22a2c55f01ea0c0419c917311ce20c474488df10f201ac0338e0914de15142848529026e26c219cc72112a24dfc2d585ad1c1224f2180c55f01ea0ce418085250b5616b43a08921127a146449243018abe03d419c806b00ce0c0438c937f0b5616b43a0863913cd0896010806b00d2019c1124741804201ac03480670b560896104872f1cba0e4c11243018abe03d419c871d26fe157c07a85ab00d6019c2d6830106ce284c31cc5190a8b08842ab43018abe03d42d685ab01c20bdc1bf833900d601a40328bad0d3e0c045098e07252e339c7298a1f045a151448e8fb28603157c07a83390b5a45cc46e88150b56038417b837f0e3a019416e830111562c3c67392971c0e18e219cc02106720e8c3a0473b845a192439d474194fe254400f80130292463c4e5813713a90ce6010806900ce019419c89ff06260e5c8c789d2867328ac0108a7701c2035c034806700ca0bdc1b3837f1e1243e47e5823d04821d0485d83389297226443c893b139518e603580690c720d9c545872b22f5249603580670aae382439589250c72252a4eac06900ca27544ec8f7904763dea4ecc23d048e41524eac06900ca411c7bb8241209122ae17b83248e3701ac034869f0d52394c55d402180424bdc38d48778b3239ba38dc06900ca035c168918f0a190ede1a983b68d03229c90f917d0d011be616b88768b970d6405a869b0545030e0618078804300842af89f2841301ac03480670df23972010c20914ae00840aa85cb115627622e5c06900ce0c4c2e5835b02aa01ac0348385157220dc31e935319fe481438d8a4e915726948b988e9107a42441c4821105723402392c539138d0826034806704121be42e5936f115508264ea8725041218f4010815514961a3c4fb928b120a1e5c9fe49f78d46294a4ead2ed0e4b082433080e30d7a035c168872513ee1aa44ea911e8e4b0084070837d01ae0b441b082c7222d08262b180e106fa0554525820902aa2764527863f14610826071806b00d21c94865402181ae004c01082d104460824680c06900ca274a518c06900ce41ea104c2091461338e02b942499a71c241a18ef89977193c69a460b99763fe43059160997736746c88fee996713b42758cba97af2f5c17886e724751b3e33e86ce98f711dc430426d940e3a941364c259ff60a62606d17f23052fae07c931b0b420db25c4c09320fd2dd6403825494eb194453a4b6f9af216b46c148d78112023c81445858b0a134c46b479d8d461e725b6c35106892d963288d5896c712d423b84f12482029a5a8c3af09892d3e6c18d8d13d635e2262c063098a4b0259cc5210a3e00c2598c05104452c5e29c814696232c447e386cb1ff12c4636386c91f89173e2e784fc961f3bb47e54b058e2204e494a4b03812a46fa45ac08b1169074e0e9833f1f412c0606c80e50a0919f623d84730cf92bde38a8bea95e3)))) (q (q (ReplayFast.packedGroup 6 0x45ac58142b38d220aca4fbc74713ed0f3e17983ce97331c3496648eb91d64bac7b78556971314cc32644638302118c4574b75993a0a625b9d127221a08ec8754b5780ee2c9254cc7510e8e1d3c0198f5b15312c663368b18967316b47194b318cc6247a593c6b71a76453a304c66d0c112c6653a866e9213150c4848c6685e70bcc016846c962b15d47fa464d993e19340184b11805a0fc2587c4cb0a092c0e68f84eb1a692bfe2d385a907d52bf658c84eb16392bde7ca82fb1f712bd627684e9164d118e23180e695772aec7d84ae380b20fba565c2210cd918261bb81308c0f167c50c46058c0a181c30491448c0b43f4302910695532aa47da86051f752aee87e841522012ae602b83f09553181c7f84271a18a40bc13890ee953312c43fd4911806e00d4002460b9222182a545cff51f7e19e47ff4a6996223ffa512c7930ed610343b6437786ee289420f84191f9928967eb841b2275247e5128a68889f1a8c227437386e6247c9398fd294d33f5c8a584152285263634d8434923f49ac2068fcc915322a436a4903a3ae49721bbd14b1fa6107489b41518d1e1c3c10b8b4b02a20dda40ac4ed00ee04d42e6945902d50dd62898375077e164a3cacec71262247a38ecc9d01e91bde2e589911e22075c100809500b20efc4928903255917f632d870b06d24d4c534878a841348b423a812d04110a8604a8091054110fe2f3916c86eb144c5f3899c86bb202c1ae8afd01020dd499c8c9486eb202c1ae865b06d2237c4538ca90f36086434a9255238a3234372812d0bfa0f4427f435d90160d741ba8b1486bb202c1ae83758cb61c7439988dd102a237c90f8a9901010d761ae865b0e3a1ccc46f921f10160dd45b9435d931a2a2c32d871d0e66237440a88df243e202c040835d087e4ebc37b435d8cb61e549d7835c887f10fc4c6c80b131a020254dc3791e152a661b08794931b2a2c32d871d0e66237c90f88e9107a2634549cedd13f12a2e405865b0e3a1ccc46f921f1a22020453fc219260d29ee34387be8f2b1c7498387950476500253bcd950b95290e13482a09017196c40549cb9e221d940eb49518432085c5ce46f795c637f45f1462789da3542292c52512a22d4a1baceb10101032e1ba80ca8a671bdc31342e18df6272a011c2e10045099e2d48266823f14cc08f40678b3a019a42ac02d10a9235e04588d68a2b1454521404980924b2a3a9c1b30a6e051a08bc7530e9e045c1504049802e373c3a987510e921d1c023804913490c1e18f830685171c343c540ab81560a2a13ec5a504f9247606a891c94df1a1c54c4a6d83822a6a000c1c100010a5e34a829691971a3c4654921a3da2482534c68f0d0e32a21aec35d177d296600d80b300ae4ada52bc05707e5294e1ec83d71645293e202863a925f1d1c7b3892e884f00cc8f084270aad0a3635188c912020a34368420987a20822525c7570eb60a6a520cd6b25e62e52322c4250aad02a61ac8183120606e41a580a90bbe0e6c8198644940b281414d4a3582724702518c0fb053d0f4e39883d294571a6c57b491192223e147f084191fd528965db8fd3082e44fa497c519125d251e4a3858c943f0b8c747411f823e271a1c5c38b1449287698a8a6893db27b40194a1b98220d7c60f4a1382be0c72502d2e9053d1a2e3458451260927fe7a2829a93ef165c3b445319a3214c24fac5110aad060628c818093e74afc94943fb85c60dbc97d8a97031a0fea4f8c7150e8e144c38449ed8f1232e24f3cb570891272e383830d0aad261603982a091eb0a6c598829e8c4f1c0c313855691b31c642d691ee91170b8c1b7927725f51b0615481288c9b146c49745b7815e0fba2b2c6a30ac90f4e53a83d2888b2de47588b1e87a7272c4fc437f8d8234aa19ac1cd06fd076634483d2826304c40ec8d391906330c386868f088a2df43268d2f066a23ba222c13103b234e43478c83088a30d4661888b1a5e0cd44049072866b0d9c8ba92f1242a16ac2db83349117330c38683670e424e6c0f38d34888b04c40ec8c83198633bc222888b1a5d11160ec8cef190611142ac81309117233446c85ab0b6f05b44ce44459a6a16b446641d994ea16dc098844520ee31fc61783671116416c0b688f503b116de53a81310b6e11144f08c7f185e0d9c1b4888b20b6239c0b685ab106226740f38d2b1d1234c2222ccbf088a302a2dbc9e10b6d1b062d68d308c9b05cc50d4131826230d46418d391a4e1a3ca248b20826304c469190d913c104c6098864d13c204c60988c7f185e0d9c3608c2f130a21b609b8b1e8d834b543608bac826332fc63181310d1e21b24f0c68f13f1276635180e2841316a410441d9a57234aa065c2e303b20754065831c93ab063418e49cf8e1a465a43fccb710fd15ee38a857a914b22943ee8ddc825704ac1da803093971a3c4d8c6871a6d26b606d80e503d126a6348868f1a35269667b81b8931b4c1c108898c9333273c1f7498da6ce172a07ac35901e916de65f8d3919d616dc63f416f82de0a6a4aacd9b1cad04c60988cc292a31494565401380262c0a4a5c0131711251e0098b389287004c5cc493d80262ef249bc01315e90c5600983149263004c4a1492f80262aa2492c01314f5001e0098006851f004c1474921802646ea48fc01315fd09f6009827c81bb004c06e491d8026) (q (ReplayFast.packedGroup 6 0x13c443889d325ba2184135826f1c6d394e084910101b611c423e93c921f531be95f90e0916b04047d8486f9f6200d402e90f10112042488084b9020603a423b8b6309e209ac137886f13a643bc45a81291e26428c1a090f8820704248808c6f220a107c7d881030d9a43c2637ce530212036c792861b020231ba792cf251e4f041c8784f25a20e042436591009e471b2c8784e53881604248808abb21fa10346a690fa9c6f47a48774e35a206375e2a3908898df3ec48808abb083631bc87d43378e1a0cda4edce371c6a1da2152c5e7016a276c26f82a481c30b0410b865101c1362e18a84dd03ad2dde35b914e963706e41288dd68a4b149458d8b77026630a262fc6a30d0e444a449c74111252e1e6c5815318bd2b1e228879c844b2b1c09693491012487c9788835044a2e1a563c5a9016a0d6456381b88cff0d7c05a8bf3106a487c98f9349251219fa5ebc70f17ad0f9e34d84f307ce272a721c4f303ad0a2e344828a98c71c841b3939a980f04cc7218eb094db199478f914e949f1c4488986e5240d225660c815319d514be3868e5287e314bc1f846ed811a301a338c57514d918360f183148a2f087c17d8e9c87cb050428b42fb85f63cb45fc42fb843246120bdc01b020a053c17d801b020a1d24016802f07ca05ec35b860d263a186c019876501a228920bdc3e505f6006c08287470dfa1bd4016802f0dda1e240bd91e10eca1ed431d8a250ed6103c33846ed803604141f282fb0e921bfc376924700651bb63d587470dfa1bd400d802d005e47843b2863b144a1b24338c8950cdd0f96017823285f7006c082802f04661d24016802f0d66293c98e8269262619c4376922b0cea0cbc1f28c6305f61a92527c6fd0dea1eac5278d3a820b1d2455e807f01b6041491b8a988bf7076c2fd4f0b8d2650d2232d21f10f2119217ac879243e0bd479a446585e21b9c9a542558582085412a846517992f1e1638bc69e071c343888c2e978f0b045e34d159a2a3062488c91100f13be63848205024e249277ad0e31fa608f48804eed80c6023c25e92c498431eb495f81f90c06199222ec75708b925464a88c21042a2f1a623c5630106475406c801702c52f865f08215188d3ba602c8053148531f67fd88f48f2b1d2463e87949dc7004492b4ed99fa21a867ea85751f2d18fe350863e9d9b1c4494a427f896a09fc48944b5896a11cc43a44fb8f8a49d42618faf09c502ee14a80ba891b123427d4adb85820b1c56d4e779cee06e2761d371129d2f7e5ef90a49623005c58844679a5a119a752c32d1972020a749d03324b91d6e3ad8759037207246ae426589b60992748d0fd0986440a652c56319492d3e6468b4e930f146c4c385571d1f134c2e04a319b2a0a8a502ca31140939fe2d6920f245939ee3a3859b044134fe69f8e889cef07244a74d3fa41a48b268dc72f1a7d189e31384eb1a3539be17391529ccf144c3a3871526ea16ca72ec6930c921aa472e4bd587a22f5272ecf592869395e2d68d2a9ca71c3c3888c469c9b19a403f8fa29c8747ec0d14e3f9e22075c1e8844b04f1136635184d89c67086410b8b9e9c5b179c3518296854b0f741528a6e9c4f0864a2043078e920c1a5d1c219042e2e8a5dacbb509f914c639487130a620c4a70cc21704322b62572cb4d02662b9269fc2e71a7d34660b081cf1a323972183c2e306de0c1a1b8c3710a293836696846c9c0f0a7c151820113f937fe2d3814119c63cfa61bc3d9186d18a635187750c9e18a2455cdb9115503f67a280fc8f2b0b8c3ca4dfd812a024414f4cff8be23fec67f4df3820a12c26cec25f1f213666a2080809b2f16a405890de87cf16a405883e69b27060c8ed4d91899649724a1cd69128535f621d84411e2135d63368d6f864a3c726b4c02f22312e666cd816305d61c5a2fbc69717310bd609c82f50bee3f6a2b2c625251a1592693cc5516762e447588ca294a72ca459683d5163d1136529844c88c700a423143758b320dd2095c5150255334e99b8cd28a9f103c2a740ab8b5202aa13ec35304f924762d2891c80cb02540324ac98d1e2b22169c19505a52a4e32d8a929a3f4ce46b54d0d8d461b3a64ac65b192934061ab8325075533ee04980970b21339e1ab8bac928f1d944a34b6381de2d8a664c5a7002e05044d2464d8c9a00c438384050aad27f61b7826881531c6c2d380310a7202a246cc4ed11b11cce09c89fd1fba1cca428c69110a132e608182a2985b13a49f48c2c993f44b489784151f9527564ea90a493ef1dfc4fb4c958e324efc39a409b865a026c14f4af795ee3f7a5e5c2c7179532366ac8d7908a23632452c8a52509187e1028cc88177187c05d4c718ca235b2628c6911aa12f2e1608bca9733085c5cc4bf1858e38fa56bc5a915ad2ef63478bbc97cf0f64a234b9d80fa46f24b7c6871f3512be69684ae8c4f13a431346158c2a11a4a0880e512de163a034cb9d00d1233e38688ce857b0f6c15e4afd93a222e42f94af595ea2bf25f1c5811a1a163a3ecc7d911dd2f5626f84a6977b1a4c5f84a2f945e340a524d2e31491179638685e4869b14e41a64b438d462d0a226cb1b089a2c7a1a6c34d15712eee349868f15c12ede2588bb5a57a12ba31fc63f01c52eb63a391ac81fb03f414d4b9d973a35b41ea83d91ab12e761eb83d91a8d08ae2a1822a9607) (ReplayFast.packedGroup 6 0x1ecc7d8816520ae015c63290f9002607a44a78021032a06c40d985d10bbe428c3b49103022612e4000864121fe43bc1df82850dc6495a009c03f21f6045484487b31f62059482b853900ae004c0f3814c802703541d4811521123aac036803f21f61ecc7d8816520ae319487c81c300be40bc0778ead03d606540d28aad2146044c00991030972190487782851dc5004e077808900da150c87e84b70c8243bc0098315220e43fc15b927f1dc904562a5902f0396045406a8163004a047407790fd00c6072c27090571b36428c0cb8163021a00b400b802b00da04ac87c864121de09a45cc893d03d104ae0e58163004a0e5c70d85c6822b0354632818b205e00fc87d80d5022a04ac0ca9057007a346c0e5861105ca152c88290fd0826448c87f8765124a01347d1418ba05e00fc87d80d5022a04ac0ca9057007a03bc04484df00da35ec7d8805d0a9615042a390fd1576440c748912321fe025c1df818b18ca43e444981c7055e016442182711dbd062e3978eab1d5a3d140d5818b072e074e1a0899283572d640dc85a319b2062e49482688257415c68d82f7039601b40f48381072e4ef487c8611147a0b948518197080e431c87741219f6200d402b84df077e0ef487f90fd15763e4c8ef4115807e034c87d40d580da00fc87d81fb13a60354036803f21f607ec7d890f1022a43fc1df8cf500b210ec10f83ef1fda264208ac0d5032a40bc036803f21f607ec7d890f101de3b943d686cb0dd24afc883843b018e199c87e860327c90356036803f21f607ec7d890f109be1b2c3669107220a031c55d843b01aa42240b2834d20ad035621d806d039607ac06990570ab21492069c1190e4900fe036803f0816106c0418fb0807f40bc23e83d109be035401f80d318ca04546ca40d3823a3ec402e847d01de02247558ead18ca43e4095826b19c21ec496e87cd10ea170c76183a90742034c9c481bb039648d484482af02ca0a1482b87530ed1034e1d083a904d633843d490f9023a3aac75681dd122e048415782b7050a441c3b48aad0c9613540d59057220643fc06990a2824343e4077808900da210c09481c3037e440c84490a309a604846cd88af0c220b8c67b412b80da0b3a08ad0f90126025404b886b214643bc254832f141500fe06a8fb121e240bc01f8cf5257e11f41e884df022a025c2548a3f190a10c487e403f88fa1eb4430803f04d638da08ad0f11f624afc67a89d3022a415c0958c8521fa3aac75686cb220e242c28d8549128504ae01686cb220e242c64290fc822b05948448c850a9643f206ad02f022a012c862812b220a17d406a818b086643f20c5c47d00820ebc1f08f29108104ae036910e824f1f440b5411d897612e4883864b2205045603691b4820701b46bd90fb0a96111c8f182f921fa2af486290f1205e09d424940fb865a40ba06ac06d0105033695f8bb880db0354881812b01b603642ca8107205e43c4066905701f61f6c036826b04de14f487790a3038208341308197022223ea036c0fb0f5a036406d8595205e04047d8803500da042488080e919c231ec05390fb21fe11c47ae40fb819a415c06c80db0b2a40bc0808fb101aa440c08192bf0f4631cc0b290890a9643f472989b510e1033609580cd01f6080c11140fb8202041c4e940cd820e040408e406d8ade033403690a301f640bc0cb90570202041c08a811d80aa274a08ac12b0ade033403690a301f640bc0cb9057023a03544ce897c80db1fdc793812b019a065409380d903160d0c87781d321f20abc06a9103038e0ae413788b50212440406a9103097204ac38286fb0e0e03a47558ead00da017401a8273022a274c87f847d1df243ea066c1092202035488184b901d203ec81780890202041c7d890f100ba00d40668e5321fa21bc2a5908905763bfc851853d10ce028c87c86c10f510aee01a805d01124a443d784390576028a433c10721e204047d8812b0206074c29e81a510ce059482b486f81aa394c87e9103038a16d62a59088819b041c08080fb205e035488185b5019a21bc438c87121fd16d607481092202035488184b901f640bc0808fb1020e43c42da8035111e4b7416080a28c7311f45d78b5c8a7b04ac38286fb0e0e3aac135826f0c71035608080d521f604248808fb10a8643f4642884925ba036c06c8595205e11f429e463999a643ba06ac0db01aa040431c812b13a6080c76847f781f640ba095c10101f640bc5b190fd10fe040c06d80d901aa3aac7568fb10ba218e48788f131e4a274c44f90fb025643fc2e0856f0fed227e08491010a7a0fc61f887ac8a7b035406d863921e20b0443043f1a57e3212095c3bf0876174402c9345141a0fc41f7889f0a8e14f40954f1381aa036c43f80fb0c7243c47d8902f02124404238847708fa43fc87d83bf19ea3c4c4e94f29a4ea32125b1c54310ff036c7558ead16c6041c8788e5321fa3c9421885490a7e21fa792c10922021b348824e538212440488184eb1ca53c4e21d8ae29ca7036406d8595205e041c8788e5304d609d471bc26f1c6e4312729c0d901b604248808595205e04047d8810721e212e408188610f5a4afc67a8c8507fa43ec301843b0ccd2d8e08491012206040c07d902f0202041c7d890f1006a21c487f886f05762d8a438c1011f62041c8788109220212e408180e91ca6))) (q (ReplayFast.packedGroup 6 0x3ec401a802121f6015c0ca800900020694851803b211233a42ee910102420104058847108ee11b487f40418a962aea01dc001037a00ec2e9910311c61f1c93e8eff0ade15d48ca90fe8077044c0de8001116244047d8803501d61ea477280a521fe11c41df8de48043008407581148043065400485c300da008463080751b0a440487e840b096e18e2010c19500023ec463680208013016c03d8001081605340ca803b08e20024248902f01a643ec02080b118c23ec2058cc7301d6238201dc07b0176002603d805b001201b4058811910ae110401d818b028900ee06990fb00da02c442b8fb1007643fc02d840b000206540d7902f18e603ac23c88e0816301ec02d8441211202c487f418b80aa3e8a058c07b00b6102c0008c6108563ec487e8003136a40bc42686e91f4647440588c78823b06bc81740d380f610dc02d40b1835a02c2048cda111c501ee880805b08160024000806d012243ec02b843d084a3ec487e807b04ae05148d89103021a422418084e280f744047d880f321fa00040ca81af034a40bc851803518e61e7c3d0807b25ba0294772847121fe1c94069810d211206f427d81791d7e440a048c091022b38447d840918012051c0008195035e047202dc00100da016c87d8d851f6202448808dc50f3e49d43e28c8521fa152c84488e32146069415f4091822a016c87d806d1b0a3ec401d8b0f21fa02443cf927517721edc748409180023ab4048411580da361408a414d8012051a08ecc6d205d045602d90fb00da04544ba8b0f220103fe57a910080b7016c0048b1080b7271c004c55b0012440402d855d01fd016e00491010a7243ec08a8523000201b458e8d851f6200ec6e2879f0f421f143e4805b07be43f400685430a96440c2d892fd21110456036840d083643f403a8fb081ff14e487d812d000211f423d902f157a3ec420d8aeb1c622c82004c0090ab613f205dc06d0992140a058c8e321450026238852300023ab463085391f6243ec01d800921fa25d402d87cb0f4e02466398079205e03c414890f0801310ac6c84003876612f49328c728003000c81780911f6203ac02e80890002440403685dd001207ac12b81bb039a43e4058840b088210ac21b910521fa3a4487d83af07f24afc96282a9055e43c41408a64816301b400091010bba002458081ea8013000488085dd000640bc0488fb1006a03ac0368ead032a02c4749850509fa12cc26584c9099e11c42d490fd21fe441c05283b30f5a1ea495f883f00121164882895b15963b8a058c001220210dc87d842b21fa0ebc2209105121a102c2ee8003205e02447d880eb011201b467a90f114ca3b0c63280b10502077487c90a3055e001c0d2910720ae153c0b281c71c6902c648690fd000640bc0488fb101d6022400091011d8631940ee90f9000e06fc8838605056e1312048c00119964402009c3a50ad9000e000910100260244058800323863ec2001c0012202024424890ff094211c400981a7214606bc82b8111036e06547558ead02ca422463b81150a8e0e3c645910321f243c425f8575055203c400140918176000488084fd002606bc82b80ff1f6205948448001220231dc2a391030396024408e8007072e441c095c77121f10476000910101fe110437440ff8002143c88040bb800200862ee910080270004880806d002617740f54013865a3ec402e8001220203fc87d8ead037607240e781cd0396428c88190f92112022c0b29057052202e48788471092203c415490ff076212fc339862280030004009832d1f61004e009802100da02ec2ec81ea8177004c01080011d5a07340e5811d211207b40b28193198e415a009c06d004202ec08e801303d10476000832d039642240108fb102ca415c066c559028d004e05d85c30042004c87e84b70002137c0368eab1d5a078406a8fb1157603cc08e80bd016e11c402984f121f60334439411d9d5a3aac0368001004202ec0f080d50efe0a5421a829313a5035607c898d263502ee000832d002643f4036802103d6072c84481c92146022c0e690f90376475c0f684b700c6000426f8ead1f622aec079816520ae331c87886cb0552441c96286bd257e4b3a010c01321fa12dc031800109be01b47558ead032a06bc0d381b720ae428c08880211f622aec07981652112072c05d81ef022a035487d83af0a8e440c08e90f907f2022c42492bf24fa23cc0bc91070aea165426a90fe823b06dc66c839b0a9a15044e98051052a16ca08ac1c10a8e440a06acfb101e63aac75680d5071e322c87c864121de497c4e940d580a601b406a40bb800200840da81b700da3aac75685df0ed202ec87d805301ab22dc2528ddb13a502ee00081a7214600847d885d12206177c2e180bb21fe15d413f40bb9d5a00040db8eab036a1da40108fb101e606bc82b81a7214604440ca801321fa12dc0318499129202ec87789d30c82319487c4021865a0002009c001065a000426f806d1d563ab47d880130042415c05c81af247e1a6c12b803f078a125c268843503923cc202fc04f254500fe91f804f035e02e4129836c804300847d840138002004c82b802182ca16d2009c1af162d00060008013022a422401f90fb1f62059482b853901aa051c0ee8d94802700fc87d806d03f5000601f90fb01aa0454844805f205e03bc0368eab1d5a) (q (ReplayFast.packedGroup 6 0x415c0058fb100ba000c00690ff011e00040368021018e441c2608037220203cc2a1854b2206422403a810f038a1f1c9548edb11e61bb496e82ab21f243bc8788397059609ac1418c7b205d00de001806d099614047568eab00da000c01e902f0996003487f8021018e441c260800920ae11c424d849d006e42242aa85512206163428285c30bb600ec85181a9031900ee08881970ce100de0368003007a40bc26580370f6e440a01bc00b1f6203ac0049057006e00040e2807b12ca428c3e3819722390086001800d21fe002482b806d00424404265803b211200f481785432206071403a807b0f8e428c93e805a807b127c78d403b80064414486800b0396155401d803d000e1ba201ed0f9019a440a01dc00309964414486800b0b8e1ba2010d1050006008484481cb00750086000800b1f62441420f800920ae00dc07980790f3e1f14001806d12ca238c0e290a32206135c4a5400b8016000e01e8ccb007a010c0e590fd1d563ab47d88003082e25d488292ef01a2441c010849b093a151c1c7812b2205008601e8fb1000643f420b91050bba1ae2001c00920ae00dc01e8021032a003487f90fd0766018c04780011d563ab400189b5018a40bc9aa87c1034e1e9c8518bd1022203c43c1813b21e2084c25590c500a223b201ec0450042065401e902f036a06dc0d3840b15764b248ea40458042065401e902f2202010c05280f30089029600690ff21fa26d49aa87a70042065401e902f0086002482b800117a201161d68fb08043010c87e800d21fe002482b8001008a440401091b91f622aec01b80f30175008602291010086072c87e800d21fe01b47558ead0b860084052902f01de11dc8a6841302064412052c0f901aa128c5f54021808a440400690ff21fa12f47d88abb004101162ee8043039601b40f54021801a43fc0049057000200dc079802100f243ec3d387cd09e211c423b8ba9205d010e87e800d21fe0ecc25e9089008a02c41ff93f721fa003487f83b3097a422402280b107fe010c3e38e8d08b21ab48834091868209a2021c00d21fe43f48448045016226d420583b3097a02440049057021e018c047800100da056427188e322120bdc88190a321f2096c8628043014a116442e878703ee36c487740a580da024c2a2800d014902c60049057021e003487f83b3097a00040368849109a3a348e8845902b2138c471910905ee440c85190f901261514052cdb112b5024684490fd001a43fc004905700023ec401b8091016226d2048c00920ae3ec401b80452112043c00690ff21fa0ecc25e8063011e00042058abb082e441406891070f6e440c0e284e315aa1f1c3e781f31d1a4d5422c83ff12b61abc76a80f101d643c4817828304c5011600490572112003487f90fd097a00040489101014a43ec23c902f0a1e3ec44ba8045177202c6426935523a21e9c0618964814b4224048910108e210dc656409188e2003487f806d08ee11cc81790fb00a62ea47a586f1032a428c05280f3012102960de800920ae043c87e800d21fe02943e392a924fa3bb40bc85752206073c2ca84db220e0aac15890f1050643ba052c1bd0012415c0008964808307dc12c400d80da0104817800d099212442ee8502801b003488040858ade507a006c00d21f60004052879f1b8a02147d840a5801a43ec93a87c5190a034c87e408581f6010600690fb0012415c020808521fa332c880803d01de11f464284b7081a06540cb92bf214621cc0ae830a810b0104005c06d0015010604c800920ae01b47d880eb0082065c851808509a2252a042cfb1001a43ec0049057000243f44ba89110f3e49d43e28bb9019e3a444b28dd680833ec4075800920ae003487d8045000201b401e84c90bba01044ba80b108e2140a020c03d0012415c00690fb008a30542a1847122060214052400d8082003481740cd8ee2441a05dc7ef00f100f688080ef0012415c01e8001019a3ec405d90ff08ee3b9405887ad15764aa4069c54300ea440a05dc00d017503363d980bba20243ec0008c6d1f62033405d90fc819b0fc45ae40bb81de002482b803d000210cc2a1854b2206422403a810f0f8e4b743e08b5d014a04f487d84710a4601344eb40858f5a4aa403ac00920ae00042a580748083125402983bf00023794020917701fd01060298495077e156c1f9400d812e000403680410816109421e8437087643f47d89101220a31cc25b879f24ea0fe41fe800d0c0a02ec26a84532111010600490570002021402085430a96440c84481c512ca47443d28c7301231ecc7d84085810a4404264848b1471021604880851f610246077809121fa002482b803d0002380403c818f0f424b7406690a3032e2454052852308e20faa066d0fd012203bc000800920ae00f403c84b70f3e49d41fc800d017642240e885472206025c03680cd09aa039a066d0fd0002002482b803d01de01e43cf80630112441c06690f9056e04a2066cc651e4502ee0008e0123a201b427183152205021603680848123137c3d98aba8083102c0368091010a0102048c4d100f701b44a540419f62150c205800920ae00dc00090a300f611c424584952202010481780ef2112065c04880a480f7467c4ce83ea80eb26fc844405b8aea3d1a01dc90d00da1b1c14e9106804337149c884b480130024066811d1c22) (ReplayFast.packedGroup 6 0x29d407640958aba0b94173809500620c0c1d191b71ad2156c336850c812b1c04039807f145615649eb855d23660b8c2ad866d209a0e5c1d1809480ff15643ab807300fe1d046fe83a927ad01fe3ac875705c61c040398715012e322c03f83711b4e281203fc7010eb21d5c38a8097071e322c2ae82e5044e0b8c03985110ab6078c05c853b0a2a01fc63e831280ff01fc3ac875705ce0b941718073061a151c0bc89a511ea13f41438a9316063bd205cc7150eb21d5c380809719160b8c39780730a2206bc64e829e812f0b9401482270eae0b9c17187050e0201cc38a81ed0172055c0d7809702c2073c0e6831303263cca0abc75903da089c3ab82e300e6144428a8c2302ae06b43788097929e025a05cc75905ca07b43ab82e30e021cbc03985110e2a290c38e80b90366308c0ab4227874e07ce2ae832883130ea40d6894e804b0f4c0124157960e26f49e84129957a32e403f40ed9606452a05bc5a703d902b65498b0309fa0e8c8a540259a5e074461a8cc301da2df200bc5f50085000e1138e6f03aa02dc2e08003004a1372001c2e702be1cbc18e82271cde41c4056801723aa089c73781891ff6373c1738a230bc615741e8872f0252399c001815714ea47540f9807714d107ce0f980cd168600844bc415794ea010c1308ac90faa23da094c073005639c434d88f4816f16ec8eb40ad8e5e14740af86450ab610dc9b4822707a2055c1428e6f0b1216f42c1855f0ac6075406e8e6f0312005c05680b7095a1a1483a8a6105f636b409440ad805601cc34d80ad14850a16397851d02be19142af82271cde07548eb85c0844f20840168a0c812f369c14f4095921a025c04a809308ae089c8a34129989633540948be484ff367400842759c42388c3b4427398423382138cb53185206c4615426f8432232a134c6872891059e9ed816684c70cb447c82a2820b1acc024810484c317dc5cf4259a6d23b8212bc49d09f9094e4e18c9e849f144c43b8b2f0b25037e06f893104c908ae86b90f5047e2dca109c74b119e204c8be420d826e2f5a104cdd31ab235e43458d8c836706cc0d389ac83ef03340a98b0883e72c243478b0d0f3603320f7c3d503a107ae18f814e83d3086406641e182a6010a0e8c0430397054c06641c18b5a50520dfc8a7043242320ddc5e718bd06de3ab8a30836b24d4539418b8e1a062a0d9c1c90b2906c609a8d3e835b073468c41ab8e2a181a0d4c7492605065e0de8efe83271cac326418f8d0e0a320c5c689087d05e667d894682bb1a4c6fb414d8a7e08aa0a2c687089d04f6099819c8257099c02141298d2625ea022c711169608548f54043825633ac617804318fe04a469c8307197e0b640228d23027a481c39b8bcf028a26a209ecc2f008a21b469140458aba04a469c404387a634e42ae83d31a7204ac6758c2f05ae348c09e8043197e01145bc8aab142e18645e789a902e6051673d8d2a808b04ac6758c2f1a4601141e98d390efa1c4c0a28d311cae339c3429449163d051609581e719d5010e6918045025633ac61782d7008504f66918045025633ac61782d706ce32fc021c043142e2de409e8144808704ac675834f0e9201141e98d39179e26a40218e7b06fd0116022814d101245d4a0b8d36829b11146174045825633ac022814583ce34c2022c2f7185e3c0c0a28cbf1b46240490f931f25764c1c09682110f7e2f3c02289a8828b170c0958ceb07a634e43be871313ca26a43138f03241504f62d58e091cad010e3428043135104ae4d8812a827736544c8412b9e061ffa094c7190cb626c439a411d8d12195c5f341198102046408e83550d0e31542f386510d4604a43ef88290f2e038c503869b1a1a30ea094cc550e1a1a1c3dd406390f24d84031411d823a315460f812918020d84390870d0d1e141c040412981021a8c3438119183e04a4368842911920d6c50d924f06a20b8c1a282511bba3152094c2c7183d048631f87ba8233046408ec65118a904661b28ba50582020434686d11192229c8208c54822b30ec34a907518b104465518e6308e6273a087c68f18a1040e38886930f8502ee1b780ba8027004c0f640ff8bba3a4a041cabd010635346f940fb8582085412793b881f31d0c83540ef99be054c60840eb87ae1a5432b8219221629fa06acddf1e9e10447a040d394c241dc54340d185f625ea067c13317250336579865101021a8c4dc8ad901025104108899b07a21c3434387bf11920cdc3ee85e71cc6444c55186cf0da2137c128844b15da0ae425383b8818f16845a440c586a2287a061c679010102ee17189d481630bec74540219c320082052c2fb21c901ee35185a90d360a9203cc16d00eb0d6c860406d8d0e1a8c7bf40638a16082202dc78d0d0e1a3c68f8de6808b16a41ac80b5163603d2021c5a1251d00f6622803b82a6359a01bd19b1d4900360b9932c801700dc005800d13c100de005800d059a2f1c10f832921a225442bc838880432b8410a8af2801b196c005c2cd043e2f2c17d832921a100263eb8d988007000c0048fff048e43b2004c24d04923eb2001d1291f92092c86d40018012102c0058fb10006003487f8001085610c42129101220a43ec07984730762194427240098042440c00490fb00163ec4001800100da01d48e887a51b8a440426593d88043150c00140098012))))) (q (q (q (ReplayFast.packedGroup 6 0x40cc4508ea10b822c0c35d8ade80a315642d380730a221a6c05a88ab1cee0092026c5a70ab201cc026869b016a39dc93c8990809b000c2d3855d064e144479f85590ab601cc1f7806b26e6013473b8c2513a5013e2ae835d064e15642888f3f003614541de9033114207248ea837d009e094c098404f9b3615642ae85111e7e0f44193835d0a2a356c0d381c906fa40cc4508a9900360f0c1de802d005e024c38a81870b82064c11b86bf170e18142f28208808f0c948a5403195061adc1928a6c804b4d74151401380621c6c7e140038ab61c54288872f008e000c009855d004a184c334919b0cdd00966b4861e8027000c2ae80470e5e01cc288804f0026156402c805526ea012c9b98051076a3cfc3b181ed017613f4336802506ee182c2a5831d0722381a009c5110e2a004c3978af90005013e28880470e2a004c763800300ae169457185110e5e000c00980470e2a288c30b80570b4a169c2cc88630b3e013c21785e30422157402f84fd1dba29d43058043004a4144029888a80bf167c05b405780261c5439780030a22081400bd3730445004e001855d0e5e144437e87510026017c00b8057250214ea02fc0030a221d448cd814f00be4a041828f5b0a75017e00986fd0e5e1aec31d40578e8e1bf439780db04b6053c00b83050612109a00bc66d0c6d004e001874723c2466c4f640038ab6157402385110e2a005c2ac805701fa004c00184ff0a761d8c3a88a231526017c5498073006e014c53a80ad0a19014e0fa830914ea2c0c03f400381fa015c00b85590aba011c28887151a9a014c0018a931632288c0fa8a75160601fc27e8309229501fe29985cf21023fe484e916902ca2d0a001c05700a608c407e80131a9a01cc02380170ab2157428887150b4a1a6c1da8515054200c40af809700fe0c1459780b5006607d40018b88812f1a6c2d2804700e61c540a78e5914560e344fe8a4a80a7015c07e80131a9a15740398047002e156439785110e2a014c2d2869b076a0a8404b814f1a36195204bc0730d360a843978b190716284c32a407f85462c641ce4053952613f453a8b03015a2dca009c0fd00ae157402380170ab2144438a80130d0a1d3c3b1869b14463b1c29d82570bc60fbc1e8804d065229d4836914b1fae2c0c57a816506d2425c46f854b114e247c2fc80428027157400b85590026156405b807300ae011c2ae85110e2a01fc1518abd00a6025c3a68ec707de172c6f44097974e1da203fc0730e2a01fc55e8b2f012e1e243b4409780ae014c02385590a221c543a68ec707de02d40f6407f80e603f402b85590aba1c5423789850e921bf43a381171d0a33fc27c89d123c2042c256406b8b6e3cfa02bc55d0cd2005c2ac80470e5e01cc288871500ae169434d851500d6288c51585f31e8a082c14d80f503da0e741cc815a80d7005c2ae861300d5015e00b85590aba184c27e806b00ae34ec35b916915262c0a035c0730a221d3c3a8866f0a7601340944057802e011c39780730a221c545118afd1e7e14ec02b8763196e01fa02bc0471446005c39780730a221c5479f853b0c161d8c094801b00fd013e65b8799056a17ca00bc55d002e1a1434d85591ba62a4c581833102ad005e2ae80470e5e01cc2888715002e01ac00c801b009e2614521811726fa17cc02b82b50aee0c744fe832880af01ac00c8073009e290c15182b900ae156400b82a10aba1cbc4fa85370b56032c27784b115262c0c6ad815714ea22a2035c01700e60a842ae80470e5e144438a8559012e03b408a87990062046c29b876900d6396486383ed0535045600b872f008e0c7404b8a230aee01cc38a8537072a1da2076c047012e288c00b80730e2a00bc2f785370ed204542bb872f008e03b208ac097008e288c2f7802f0469025e03981290aba2c6200bc539002e15640b0815f00e6050c02793890545017e27e8096802f03f42ac815f00e6157438a85a70282152c2a38129022a005c0bc8cbd00be0a8c1f6818882f3053c9258032802f01cc094854b0ab2011c397871502f202d418b8e0d144a1ac43b580170cdd05e60b0815f0e5e01cc2888715130a0a8c0bc937d0f2a097c9704179993a053c1d1894e822b05042d3816102be011c39785110e2a1d1c4f88023125e16344ce92e115a63d144c240fd8aba19b2076c235072a0c7203fc5f30c3e006407e404785c60b9403f81ad0ab60454029804701d9045617182e500fe06b40bc855d0ab6198c309855900e614440d9876326e607cc02681151992060411a850d044f02b44a741f385c60b9403f81ad0ab6144407692e50a7506ce17182e500fe06b42ad80731dd2290c02580ec835b01cc288869b01660ed402a8a4282f3156c17182e500fe01cc2888179009601349728abd14861d8c29d417985c601fc2ae807301da014c08a8cc9121219b47ba8785264e0b820abcd871aaa34d47168d82822b0b8c03f80ed00a601642ac855d1ba63b7417387010e5e144438a8a3d15260dd45ba8b03169e0ae41988cbb1d3103b603f855905c615746e98edd00360b54039851101da14ec09681410c2a2a4c5818b4f0662481c08a40ed89fa0b8c3b185a70b3200940f68da7140a0e8c05cc66d06ed01fe2ac807e812b184c3318b2680ff02540f9807e812b025403fc55d0e0201cc03f8a2b0ab613f4549866d012f) (ReplayFast.packedGroup 6 0x4c05a808b011e023404a8a85012e2a8204ac08f012a297c4f58a6a8027069c2ce80ad0172167405780b50116023c00980b70176032c85c90b306f62f8c07285e88197022c047808d09d6282473688231052393c53540bb816a02ec275835f141102ee1ac87130116023c04690b9214e0a2414193e1175a42a485f86c9215e1cfc85e40b994f23d8a05bc08b011a28cc5018691004728444d140138b3a021c0118855079a16ac009851f26de02dc519804d147502de047808d016e29ac4ee872106c2433a05bce6b009a219489089fa815b16740d380af016a023c0468a3714c61a4405680b700460f3455085850d46393c9b7882913de241494540b7946e022c047808d01de39b441188291c9e2a82056ca37010e022c0478e730b261644290851f0b56004c71780ee812f393c460882f1b66017a04ac095009a2a3a04ac08b011e15f444487f91cd501fe62b919f0e261c9c933855708ce03942c5406ba50e0eea030d0270ee240b202bc089011a0574349918080ab373c434402f805e15845598483158200bc74188c31182209c030899500aa015c5168a810e9206aa030ce831186201c3448dca80af015c4b9808b01121fac6f789cc80af079c0174055936e2732017c02f00ae015454a808b011e15f42d68ac1011e39e202ac06b00c201542ae893880ab018402a808f011615f43be87130116023c0448889111a1fe43f68827027a26dc2ae8967141e279470f8a5a80c3022c0478db3111220a47c6808f011636cc4468827110e21ec8b88e3b0efa1c4c49d8139136e249c48c89e500c101ae3be8713011226cc49f855d0ac629c45238483026e01fc50a830713d201ac6038a5f1d3625a2035c08f011201aa03fce51136d015e0178aa7150a157408c803b128a04dc71d402f8062015c017877d0e2601fc2418ce7123101fe1a7877d090606a47c5859b019a24e40458089027237bc3f3887b0a5a01862b181ef1265015e01783070efa1c4c045808900ae120c0d48ce70b3601842b1807f026a066c3f391f910f62a9429486e705e2269c1ea89aa80ff023c044895712c2258c09b806b89ce0f542968177090101860458089023227bc242896a80af00bc183877d0e26157404489af13c6120c6038ce712cd00be3be8713005e015c030855d141d01864cf808b011229742418ce712b9015e349869112fe39ec504402f8efa1c4c045808900ae120c673802f0232255c2b180cd134e04d475d894d034100be0458089011a26dc41188250ff21fac6f7896b1cd62844349802e80af015c02fc55d0079015e02a89b710461fe4735855d136e4bc4045808d14b6284419b8e7b0d26262202ac55d135d014e55b8822809b023c044808d1c3e39247274031939a1c44047808d1bd62b02017c9631cf6254a014c55903da005e2ad800300e614442d380170052156479f81b9016a00bc395803112aa2c1c2ab83bd00d500c600b85a700e600a40ee855b005e1cac0dc80b50a223cfc2ac855d000601ac738824f1846058c4fa93210cda116a017c55d00060c942d380290a22156c00b8073037202d40358c231e7e1ecc2ac855d09fa2cc404a40298a7215642d3855b00521a6c9f58050805300bc2ac813f0aba144403980171bfe156c0018031160600a4371801306b62434561804f140100a62ae855b0ab200c458184fd0a7201cc00b85111bfe4b9409f812d0006013401486b70cd62a0c3099168805300a43958931080a0f3a026c14d00a60c9c1b9804c80a7078c23140318ab6156427e80030ab61574972853920ee014c021402f8a72156c972802f0aba000c38a803106f248dc975806100a9013e3908144806314e42ac855b25ca1574001804f00621a6c27e80558262014e19280b8806300bc00b85a703c614e42ac80730ab614446ff92e5027e1574001871500a213f4018805500a60e743044055a09e24c2018c55b0ab2169c29c81e300a215740018a930061014e00180730a221c543958d8f05da080c4ff4051816a2ed4788404f8a7215642ad80170a224b94017812d0aba000c38a832706ba270c8958fcb009a106c208912f225a042454884cb0a92150c47f8553131d01366778c83247a30d2017c55d002e156c00185110e92156429c802f064e0d744e18a9a805f1d1c37e86f50e92078c972802f11d600cc1798ad703ba2dac4c3402f8ed619d43a3819507ee152c2a191e10f6a1a9442f898f032e2a443f0879302ea244a00bc1a50a223cfc00b83bd0a2a006c016855b0ab2000c6cd8715005e1cac4fa81d5245626640c385c11d52037a017c04f0ab6005c039801b005e01342ae800303c6069c02891a704663932028c0530545013e6b480178ab6144479f804f07de000c0268017009e01442888f3f0b4e15740398019015e4dcc774805385321d5c6d88d0080a315742ac855b0cda29d4056404f809a14442d3855d0ab61c5434d8db923aa013c58c8c8a809f14446dc80b50d3601cc9b185ca802f013404985a700e6144438a87490306005c34d8db9016a0a3c6458024802f156c288806b02fe15642ae855b002e19b453a8226802f169c0398511009e0a8c0128016809f169c2ae804d0ab6144479f80030eae0fbc4e8937305320244680404d8a223cfc2d3855d0ab2000c049855b00e60c9c1ae804f009a061c0bf805107de01ac9b98e770532)) (q (ReplayFast.packedGroup 6 0x1aa445f82c71a2a0d441718051010101ae06d806b03c2306434d808100860ba45cf40db83c2309c342808100863c0c351865101b3179c08840d782a60202035c04302a6020406c806b008603843288c49173e2ff434d82dd01ad036606c865100850366021806b0d0a03645fe92090fbe0fd206cc5e70d461c8406d80d906b61dd4842814512020864453924f184e19f450340db8d461a6c7199285114e23247858fa7173d036606580d70dce0b5416b8c0b184e2bc461f8251185215942b3811881af1c843b1868501963e9c61380d901ae16ac2ea84730c5503662f386a304da29bc03385671859035e613844b08a230ac2c68c670a12019c0c5406b81b23c0c021869b01ae01ac68e88f11a6501ae06592590c7a0c1c0358c49019e0f742ae806680d7302c035826e81b3032c92c863d0d0a010c719800881af158406540cfa7d20462065c3d303c230d2064c71125cd030654b800304a2298452740bb9482020205cc6930d0e2efa05bc0cf0231029610f80a481674e843df40ad917212ba02acaa900a902260e28088812f473c758409599fa054c60d40918c86389a047d2070dce22ea046c6a31ac5022e1b38c0a8027004c5a8408980263b52043c013087101fe00992c480d732cc077404f89da013a033c62f07ae30da031cd61171a04e4191405f826e119202bc69328cd01567dc8fef0c1e3ffa029c1cb16810146324942c8063018c71f88991c2900be6208b5b01422eaa011c39303d9004e00987190026481446f88db155e004c047808d1b9238aa009c02f002600c449680230266268a011c013011602240d0802f0062268c3f5802f004600c408189828063008c033897700ce004c011808b0112246c09981990fd620ec87940138026255c009802f12be1c44011805712a5008e02880230062014c02a805f150a022c04780891b6622343f68def02310156011808b011e023402a88c1105e01ac03f86870db501fe011808f011a407c54440558046023c04680551c9e01ae045808f151e36cc2ac8a7c80ab023c04688831c9e0cdc55740538026023c0468053111220a4727897080a700c4011801312d2022c0478db30aba259a028c01300a625c4009802300a225a2029c08b011e36f43f188830afa1fb4011804d1511014604789ea809b1c344874023809a004c047808d004625c402980508047022c047808d004636f43f487e310524bc47278e6d144d008e017808b011a280c51d868700450146009802f011602344ae8e6d12bd0136018801300aa0d44035807f009a0144550859709064a3a028c013011e02343438e4f0d46230c92787ed119236f45e1896c809b021c343804d00a2258a043c97114d636f46d58e6a80a3023c0468dbd0fd21fb4414805080ff01ac0178a3b146600bc018804d0ac228da035c02f011e02340358a3b0d0e393c41483f5134501ae28c807f00d616ac018859b002601541a8869b251e004c047808d01221e44727406b8062166c009805506a21a6c94792d70b1a021c03f806b012325c45508dbd0fc61fb43f59175114620ec3b989c90b9101fe04686d70dba317c00989711b7a1fb403f40878026023c043876f0f3a25c490e8dbc810f166c2c692d70062004c02a83510d364a3c0358971154236f43f688a3010e3aec52a40878ab629f4387807f8e961a3c557406b88c200c42cd801300aa0d4434d928f011e02343438e4f219e1f741ad892100d614bc477406b81661a6c2cd856926ea0fa448e8bb6802700c401785610025018609b803c8027004c008801301160184033897f234225da030c0131306280c045808d00c1019ea328089011a20040ae40619346085487440518d061b643a5401380d6004c03088d70112023c046903500a2019c81c8bc9126d019e04780610112004c033807f207d019e035806700a2004c03088d718ae021c04780890b0240e439380910aae147467b4091811e022446b8c5720421afc06080c9011e0224301862d256640c203fc087012d01ae033805100260184044808f011a40d446b80e507750186043805100ce004c030813b011a022462d8df900fd01860288067149a02441bd806b010e004c045808900c10246043805100ce2934009808b0112264c0e4806180c240aa043c1cf00ce01440098e8f0e4e1c4c04780891c0a235c8f88ed70b0e00ac38485c10112023c046903509b6135c2f8809504f501460338013015a021c0288e8f012101461ac80870b52097406c80e502fe06e4a0f929f077e15a402840918026019c0568359010e16a412e808b0112023404890250372478452c8065016e506c5b59266816f4dbc819903a812302b40488341129e2642048cd9d0306004c03380ad06b21c4c4f2825d0122272c6cb81b68123021c2458c3315ad021e12e8087011e02240468959206a235c12f817f01224cac7219039207e467404b40ad80ce02b4a1b846d0ff6039461940ada066004c044808f11ae023481a8341207205fc0338089011e1aec2e0903f012f1dc481e40959b3e08d4818406780260254819855d010e061c46b80ad010e019c0c388d709064a7ca088096815b1674033825d08be11842ae8097039e137406e92290ac62ae204bc59d06b2061c03381850b1e3b8438382a30b8e429204ac55d0a5e0254045808d155e289c06b8080812b023c0468dea8027) (q (ReplayFast.packedGroup 6 0x494941821f1dde37ec13582728117001c0488dc3007e3bec20f80430c7a1b1c782862d0892001c092808a81af430c77b4091849a00fc3668dd88117092c743403f807e1c4c53a932b085600fc31e86ef0dd61c4c3188f1e807f00fc00380910882022a065c2411d01031611e8ea681630e0400540918e261c542ee856c8117377c7808087848e3a7201fc08b007d01ae00382450486370a01fc0870c7a01ac37786eb007e031404880b10c6e4a0406b8e0e8163427c043409180d6021c01f80c50c7a1bbc3758091016236ba062c90d0c7a1c4c38a8f1f01a64cc4267832903c6077407340b1a50218dc84f40918e26196c02981650122001c1268e1c8123196c31e86ef0dd61c4c9408637170e3b2c26786bc807f021c864803e810f00fc215803f081601ac003875f0ec21d543ae808701223c0406589db018a396c05880d7800e1d843ae81ff0612397c06ac8f5043d033e0588f008197001c7809281016103160038f0101e205945e8879f0f8a031417b8158818b03140658f871d89032e00382411e01031637786eb110a18da048c441007d021e01f84411bbd00fe0219179007e45e400384cb0122377c7808d690812150c2a58f651cb6021c31680b184823b12043c1c5000e3c04078805d0ebe1bbc37587610eaa1d747b486330556131c940808713b647440b2896481231c4c53a408b80b2001c3b087150eba087c6b4822307e6127c012406b8e26371c0358f1d088219b2035c007049a3b9a01fc0d5007e336c6e8403f881e105c6e640278e262d92003cd950dd61bcc013800718ca4d0a003c0271b2a1bcc01f8027061e0c2404880070c3a3c8478487710a8e3c6201fc3a3072e3962003cd95074602446ca875f0dde1d843aa87130e2a1d7478e890d0cb600fc1648a8d14ea31c4201940900a604dc13a8147253e077419d800703ae38444f3403f8e26087c0584027804e07f49d38e7500d6041c10e402781221bbc065802721a6111c4914027819e12cc07280910196100c20580c51b2a0b2401386030ebe1bbc37587610eaa1c4c38a875d064a014c7878dc701160ff4424927d072e3c2406b8e4b05fa0594277826509a6362c13a8207253e295c01f40d7811606543af87611b36058c2708e69021a06e45e982831da5033e6ca80270e26245c19281dd01171d7c3b087550e261c543ae81470115032e389866d14ea35ba062cd9505920244389907701962a4c0678d7501ae2a4c83b8713064a35f406240d781223654164907701962a4c06787131add033e38980cf1cbe03d419280c48197365483b80910dde1bcc389821105022214845869f019e3e3c065835b18062bc41b38c12819f1bbc389863d124629d2065d0770de63e3c4bc835b15e23d4c63540918e26199404840c58ebe1d843aa87150eba2a1c0a3827481871c4c28b40918e263c7c04887130d6e2a0c7b440918cb61adc7b486a90cb61adc7b490770d463622045c0d304e901ae389821f064a371c745823d0001014677089a48087032c2b080cb0aba010c0288153023101460aa81e100a100c62d6803080a30244021806b00a2294461585ad0a16022c285868f0186302c1a882e30b5a08bc0b691db0102094426c40c386be16b43a5918d2736070441386e101860cca045c05100d630ac0218a51019630641839259181618f4045868f05862d4c03d8080812301ac0f08b9f185616b40218dc11e7901ae035804302a6262c60c406b80d6010c02880cb24b218f40a98c29011639ec5cf8151019901ae021805114a201ac065871302a604645a980910efa339a048c6510d1e30643de8c0b05c60d4c1db818723b60d6c1288091173e020403d8565184d022e1f580da80a3010c0a980cb0aba03145fe811903a2014403580cb01ae1a9c04581a901be14940a382710b36475c45080cf20d5037e062806b019606a43be871302562bfc06dc0670d72033c463408b8196031408c8bfd01ae1a3c386877d00d61c4c605808b19ce318c615408b97fa022c2928147066a418a06bc1d1019601ac06d808b01be09c406b874701db0e7c4e040df8e42032c3be806b0e26339c61585ad1441036e61480cb0efa01ac38981a901ae339c0958c2b184e019c13c84510101035e065874318520744292814704e2166c1f58067153e41e412683a320c1031644a80c506c24d5c41a88db00850316021815317f90146028804302a630c2048c70d0d2e3bf2028c06b01b601441aa809101da010a048c0d700850146301809100a22ac2048c05101220b5c0628817116625043918cec818b014404887110e7629ec082405181be036c02880c516f633b46f88cc1117e43cc1ad883521821f940b6813d03a1031606d868700a21c4453d890111de1f7406288c91166180c69d86490bda1b442f5823b12f632c2028c05101b5037e06f860301b6032c69d864901fa0c7c0f0805181021a1c02840fd8cce2dda076c6870e1a048206fc6030472037c07e809101da1cec082c36119d903f606f889081db1ab411686030d6e1a1c3918ec90fb1037e035860301b608e406587130efa339c06f808117fa30ac11681050af63dc4528868b184d037e06f80919902024402140df8e22032c389806b0efa339c30180db047208b408281d10af63dc406f89a92891037e6928d170d16348206dc0430a6a07845cf40519832) (ReplayFast.packedGroup 6 0x1a3c46280790f71018e6bc8c53171e012c0218bef0ab60e0c6b2404b80fe012c031802705a6021c60e8c530e32481446f88e7157e38e43f287d3033a05a40de8113063605f2043c04b05a6018c0438d6500be1f449c540898d0e023a043c04b004e1c647158d7111be2394474883d1526021c32982f50fe202546678bdd0d360d441c48d63011a0ae40ec40878096196c3998d608097018c5aa8b8f00fe012c9378b8280ff156401c40638ac200e60138039009b024460e4039809a00e46078bf300fe20d2026c039009a2d9c7128b8c809b054c66b835f04522cd201cc04d0072018c08c80271a0635cc517888080c7018c01c8027010e0224048c1531a09022616b87110e42009c1b09397247a015c4c080c9119a0bfc406812f106e20e441986850d1e16bc108881922ea2fdc94586ab0d8a1b0c04480e9047a03dc04c8be906a20b441514039809a009c5ff8c7521e620d401c8c9a80c7009c5b8804d16be2d541b08881171901360268b5502a62e32026c02700c6021c388804d178a02441ad8d070e22009c34386a3245e1b8450b800301290246171802716da341c12881bb1a0901360438063009a054c5f4404d8e220b8c045868f066e013446287dd0fda0d6c8528b6d02da094409e8625166d022e3888d7714f6494a043c027183a016c62980810d0e1ffc387855d1885018e0138063183a015c3868c4e80c7054c34987110f7e20d440f80271a09016e71588df0e16236c53d8d76807f001c063403984321a02013c039007e009c32d806305c60dbc97d834f031a1cbc72c831d2846000c02d89f880c7021c01c803f004e38ac46f865b20ea236c3498cd717d2000c16c8062810f00e401f8e2b11be01fe46d8c4e80d7054c59a40398aba00e401383070ac6010c03581f716562b3c1568b3480d7009c18f85630aba051c01c804b00bb010c03b80599e1a3df201cc55d16aa158408c80cd0ac600e4021404b826604dc5c1403f8096337401f8355171e314c5d0805302664d2440788131022353c34d8d791afe19444ec404b807e009c6bf8c530d0e1a8c060403f97de1a4c5d0878b23f2314c0138e5d179a2e1c1fd8cdc804f00fc01380419af2054c629403fa0ee326c32d8c4f171a1be40998b34804f15842b180430aba009c08c8b8b193200f416b8a3507b235ca013c55d0ac6010c020803f0ac6010c0138b5f17060b5ca1d83d9171901062ae8563008603345678b2b15f60b5c51a83d9166900fe5aa8039902a310a013c2d327161f4490f805f14e63242009c07b013d001e009875d0ec2001c10f804b0446080404d4007807200fc00980070ebe1d84389875d088610f4223832d054612c406182fb15ba009a01fc0130202001c3af87610eba00e4131832d03f6325422184b080733c34009401f807a2b4408c401380b2007c009803f000e1d84389875d0072087c14f807f00ba37646dd8dc71b7e01ac6ef866d0816180c389832505ee2e143fa93550d96378c30d804080bb1d740038761043e23d400c829f1ad24da430187130e2a01748c3824d04823af476280011d4619b404382590652385c0b28e41087610c41c985471d663ad47578ec1096e07e40e389f2810f102c7628603010e3acc6e2879f24ea07e42018eb4810f1c5416d90c318d23ad475c80b527ca052c9aa80871c2d01fe02c80070026007c01f87131df63b3c7538ee700d63c04336807f08763bba043c7a717a101fe30180070e26100c77981f9109e1e3c19282f717090166009803f000e1c4c03f821f0402497c135822300b2021c77d8dc31d4e37ec777806b19c2106c7808c21008610c4779408780fe08041118059043e09ac92f8013007e1c4c043824d04823af46fa8eb31d8a33843368c2108623ad2043c03f00fe497c100822300b2087c135801f00261c4c6ec8dbb1b52373403586cb19c2377c6f18c210c36374203fc013007101066e88e9503f2375201cc0390082032c6db4041848e0ce201cc0071b860314743401f8026001c38986651e3e033c6ef4013800e1c4c00986651e3e3d346ef8f01010e001c3b0875d03fe0352009c01f011600fc020808b00fe004c00f803f043e00e430e80868073087c01c407f803e022c01f86210c5a3d7c3658f688027007c045803f002601066ef861d1bc61b2c6ec4013803e022c01f80131e923d3c30e86cb1ea1004e00f808b007e004c30e9189008611240928086802709ac00f8603007e1bbc37587130c6219b42058041002601fc7a181f910924b7467082471c164a0c74f407f8d96007a009c007230e1c4c7b08f3b0556004c78a8325060a0c2479581c31ca9010609280398072091c74b40398d96091c74f401f8116180c01f80070ec21d747808efb1b86188430e80f31de63c1420a8091014e37ec01c829b1cbe3b9c00f83091dd6391c15b81c3002605c406b8eee8073001c01f86030116370c78086211de618747828efb014e37ec0488e871f7a1c4c17d8a931dce11c401c807f1dde430c77b93e511aa212476792d3008101fe02e80f3000e1c4c0fc92bf064a0c1418486ab1dd6391c0e1807e8073001c6e18039007e3bec77984150086180c21d8eef075e07e442487c9042e0f82053c0071e023bec07980911d0e00e420a87610e261d7404c82a305f62a4c23880a704ee27e2053c0a718de1eb2048c0070e26)))) (q (q (ReplayFast.packedGroup 6 0x14c4b780cf18b900c602b8d130012014c62e8031172e01146c181b1019e35b49d580031956025c744404580a631740188b97026600246e9874900ae344c4b7804500f223bca068d59110632ac97d80031b1a05b4a028d6c808b2fe40298c5d00622e5c09980448063015c07580111b0631740298009002e00c46b68137191a2ce202bcc5d0702002c02b800901622e5c06180d51ab102c6062838101d2168c058801701b635b406480b50122178422e805307a225bc10640c587022d1438888c519ca03141c08b45019633941c08b4517da2fe206bc96f1539033e099940d1bc232ac9d1819c80af033c06b836119560d6c0378b9718ba015c6b6896f100a2c140b690c105f5015e06b83611956374c1c0800300ae2fe206bcdd301bd033e6728c5d00de03160678d5e80df01bc6898dd3018a035c5a288c481af01bc68984f501d103169d58c5d00de344c2ce8359018a13d4672867f1ab501be0f380f301ae01bc063cce518ba25bc0638a9c80df1a6c0f38d8304fa01bc5a040d78a32014c6ad8c5d002e35b409b80d701ef38f4306848681e703cc0088ce481e72fe462e82551b19031e0638b4081d7079c68940c7826e005c6b640c5818a005c61e80e919ca356c3de40c581d2339406380c481d3031c0088017187a037e4b788c4818f0e045a280c7002e0042063c35b07022d141b08cab05c61c5c0b683b70012360c0638d6d12de08ba06dc0df09ea002400b8d6d0d3602d40bf816d156a25bc62e80db110636cc2258b9c81bf05b427a80091ba6356406f80171ada47d46c640df9ab6344c6e9946717f103266ac8d5b1a26037c65580c918b9037e27a800905c61c5c1ad8ac71b19036e38888ee80af015c68940d7953a3392063c5c30b5638245b7406f8b86026455a8031001207740f180e70736117c03740319ada06c40188b9681870e042b78195018e339434d8d8d12de1a8c0148d6d02722c14527821104a2030a06acdd308e2035441a9357070215bc0ca80c719ca0d441ad836119560b8c86083451b1a32346ad816d04a21b6a06ac4711ab61efa067cb9702662d02065c2251ab5031e0048d1306be2e5c0b980291ada317409c8618818b089462e4073816a01cc34d80250546365c9b489ca81530fa405440c386a205ba060c1dd0e9201e413f83e680f31a6c2d08078817744e489a8575215502b67cc85751fc5020e34d8082814f04dc73f4007800e02b204fc0070919026e0038d2c8133001c4f24091800e2d22046c0070569022e0038f70810f001c7014079800e2862036c0071d51018e0038f44809f001c102404d800e176a024c0070ed101060038708807f166c004400d801a0d7201dc8311d1100361078a93007e41dc0068041008638ac01d88df243e349a01dc8d9001241dc71588df0fca1c6401d85a50a261964276881b00da16ac2c7816d172a04f459f403ba0ee00ec32d8048807741dc6518b9121aa00ea024c4ed00da02ea01fc00d0e62005c2b6400d83ce001c32d877f06aa01040248a930d3600fc4fb80090bfa0da437c88df02664c7c00681f68093196c83b8b61172a0b5c1b488df11ba45d45498007263e1c643bf83550e161a6c01f89f716d200245338da306ce3d5433b857280831cc433680430cbe1cc419280cd1e1a10b2013c7290e8900260038087008601240318d050082022c04a83d9009a002463a8721004e13a42768cf11a061dec1338cb506ce18a4683404d8092018c68280870086193c045809507b201e2024c04d009211c402080870086157402784e709fa02341eb864f07d63f3a046c0410aba01240438043011a0f546b0408d809211c4043804d09fa010c02784e7008215741f588c70cba456a027c04d008215740278049010e00240218c99023200f416b813707aa4702027c04f00122bea027c049010e010c06680eb166901362b08040809301042b0808b00920134043804f008602346218119010201dc276811c811b1a3c04380430c9e1ff2027c009189e326c6bb82691ac1013659a80870086193c004808700862bec0fb8b33166e0d9c0274049800e022c01380410efa27946a08d49010e30e402184fd0bfe2c9409b80490e86026c32e908125ca3fe2024c08718722c9409b804320d623f489b83d91a9500260138041010e013402492590c7a0c1c0218009189e335c38882d903ce2cd46b9807711e203ec6a58be90b520882004c0270082021c0268009011a0104026870d063e021c021802703ce3c3427e871f1fa6024404c809b07ae2b2204dc08716ae010a04cc11911e230e2048c041009a0c1c043804300ee07da024c1eb00924752046c5a904423c340f540098d1e2e8c020804d24b218f4004408b8aba0102026c0630099021e2b1804080f30f74683406380f2018c627407980c61a3c163865101162f0c46488d3114e20f41b58c0f00f2009c040801100f6281c00b8087187101e60038063058e0104347808b1786234c41e836b181e009c3bd8267187202042f3829700f1022e0318364810f0f6c621407f8d1e0322035c7430cdd018e0a9808a80b70b1c9d8404180b60102025c4e90085009e013806b019900e61ec8042804f009c01c871917e1009e01c8027183a2dc409991d91a0900e60318039009601e62b5804280c7009c5d08b8f1a12314c09993971abe328466e8d7900c6) (q (ReplayFast.packedGroup 6 0x7606c801306860b8c16a816102da00c438691f9018e179c1779191042203d400e810c802700340f3874900620d4c0098349068e094406c82d505d6031c06285e7137622f48fc804d0052168c0a48079037101362d180af2539004e00685d1001a079c0148013001a168c3a4803106a6019434d80b5009a06e40f88959025a0f444e3844b025e09440638db5117a211c43d8a070a56426a032c35b001a079c018870d023a0194082800d023a079c018870d07b60142032c00d03ce014c08e835b002600c403282e30696094406385e7137622f446188c1108e21ec41e882b140e01a42958111012a114423f86cd070d01a606c8137070a0252032c00d03ce01a4032801306a6506c70d83270df60bac0b18181017619141f5406983be0032032c00d03be004c383800d03ce0054032807506a61d241a5825f0b4601a403cc2890bbe0122034c5a303ce06e41f2811f0abe01a419480ba80eb0f2c0be40658e0e0d2c2d183530d3602d4032807d19c607c2009c00d0b46004c0ad8008802700340f3801500ea079400940758b460d4c1a387070afe05a40044013801a079c0b485fb002500361a9800d00ea1a6c04c8781075237f40734075801a057c0b08167001a057c0b083530f02021c03a8349068e0a2438382eb037205c400494110036005c0a4407580620484006815f02c21d241ad8013067a05440e6807501a240cc0aa4075818e112c4d0812b0e5a026c81984688027057c0b0835323b61c1c0b28008801b004c1a9800d0d3602643c083a91bfa01e2006c0130062031c351800d078203f2006c0c70d4600c42f3870d06a616b49e180170222142c006825117621b4c03a810c801b16b41a491db06b60b5417187770e420032009c0310ca2004c03d80c6802705b400981a90062005c07e803d0262031a009c03102da024c06380c10ca2004a060c0c70b5a00349e1941712024d8400b8f070221024e018809301821c349ce40c1812605b40b780c68127005c0c1816d012600c41a9817501321e04063836f0182050c009417585c616b40888f07111220bc4148907018e1a8c3128e7d0ef105be228857d280a005c01e416783c603760ad80dd001101e62d480b503ba026434d83530372078c1d4839b0dee00941a384f3176a0bac03c89c681cf07740f18d8b01ce05bc068416586a6476c1a481db1bd903760b2816701b903460b0815f02e9030e2f388a5018615c41b240a1a44e068c06780a101a107162268a5283873df40cc90668383054c01840678072019c226813d02662dfa0dec55903ce1584069406b81a6053c0c2806a83772a2c0cc8ae8836f01dc7d24107820e04cc07d41b39ffa2c547cf41b18286266a0cdc76d03361e4a002c0051d9a00ba0d6c72b0a22133426591dc80df057403741ab8e1a084a0d4c0310432036409440a98e5e02a2074c0d901920314074802f0e961fb40d1855901a503a62d080c50f161d2c43d87ed0ab2032407480d30a5248b40ce850902da00220d3c0d901960314a3341a582b601ba021c4210085068621180428337104c02141998822010a0cbc41b0085064e20f80428323105c021407780ee010a0c6c4190085062e207804283131074021418789da010a0c2c65d008506062b787fa82fb15bc23641798ade47c20bbc56f032100262c7800882eb164400441718b2600220b7c45f001105a62dc800882cf16f400441658b7e00220b0c1870011057e2ce800882bb1664004415b8a3200220acc7470011055e3439402813b02740b3412f86a604ba0aacf630b8105461a88bde81c71c9c65240d986ca00c40638dd3018a038c0838a8d01b1038e1b28031018e03146e987bb151a1a6c551844b13360d8c5ea80e281d7505c07540e1818e03cc0708030829b13ac083414b9aae39f435a414589b2031a08bc1170d6e198c30991628287193c02141419336031a09ec3d7008504ee083821b021504d627380428263142c15e412f85d6364a082c8c5012901464628104801b00340284031801a00c2052c00d014902de00680b6805f00340174053801a014a095c00d170d04a600682fa824b00345724069801a01a2090c00d149104760068d5a8237003434c4117801a2a0a08ac00d2755044e0068d0e822300346a3410d801a323a085c00d17b5041e0068c40820b003467c40fd801a355207dc00d170103de0068b4c81e7003460b40eb801a3022074c00d1895037e0068c9681b700345fa40d7801a265a06ac00d194d03460068ccc819f00345e040cb801a2eaa064c00d16b5031e006808102a600c2062c00d12dd030e00686a317f502c6289800881531d241718040812f142428580f70011003632d89f92742202c00690771ad6020483b9339167d0036001855b001901e61f180a880df1634004405787aa010a028ccaf2786323a022c0450e9e0d5c02882a3065a01143a7835700a20a6c74282c50dfd01463a780451a7a0d5c3a48051148600649614051865a1002022cb0b029e1d1c1ab8393006647841d180450086014418b8b2f144901461d183570ea21d1c3a78749004a0a7c9568e13134901163a386ff008a50cc3fd879309aa1b2c3d540458ea21d1c3a4855b016a26449568050806300c46728c5d00a6011402b8031018d015e62e803119ca4eac0684045972e04cc06b4031806201bc5cb80571a26) (ReplayFast.packedGroup 6 0x158c57a400f800e008c001803d0e221df409b801d009a4d24007801723f21a143c5402f800e008c3be8137003a34fc047800f005d014e00180230e2238a401e818706610136011800300c21cdc01e4015800e158c00381e303ba079c1ab877d20be13f48d585050e7216a404c84cb09920694026801503722af425089ed1381005600381dd03ce078c8d5877d20be1ce427e80990a0a132c2d484c9034a013402083571b0a27b44e0869d002901360bc851d22dd01162b080068083001c3be8045011500ce2d080070006051c11080830065008e00385610ac604640c3800700be008c2a3854b019a15842b1800300ee014c92c8c471b363fbc7fc8ffd1f3e13f458084c308e2058c0168b111fd20ebc020860307fe21247468d291fea13247984041800e008c02992590ac20334026856300ee017c6238ff91602058c3938541024647dc0204053800e03343a1856300ee15840348fd3010228743518fd8809b001c008874300d2053a011c05f000e008c06685630e4e01dc0f18f0d00d6004492c84551ff2014c77884cb099e013431a805515ee3012035c00703ba1584393877d0e863f4c02984cb099a13242ab8fd102b61474350817901321ae2029c0070ac6158492e4023800e158406685630006051c035831f0046475c786809d00be001c1cf874300221df403b8ff91f12042445084dd00a6252c04f81b3007d017e02f800680d7001c00181470ac615840348903062101a600385631e19019e03b81851ff101962e287f30341018e0c3892a80c3018408c4053800e014c02fc5630309014e0038563000e000c00f8011030e014c1608ac504422a1c1f584fd00ce456a029c003003e061c02886850daa175c4684051800e0044076404f80ee06147c440318ac6001a008c0070ac63c34337803100221db40c5876b1cc227b2019c00300d619ea018c00724b21bd422a803307ee05ec78680310f6a132c2258c4d103a200a019c3f71a9a1ed4225839300650136003823900da1c0c8ff4049a1d63ea40c490e6808f06240c58fea807745840cc8ff8806319bc3b5818d0f2500460cd866e80170044018803b008e06240058f9c808f45542ba90b48077064c0c680ac806300c40c9818d1fcd00c67fb818922b100460d98071032e004200ac015017500a600380290efa0c1c0778737153a0564017c685002d00a6685802901de2a741af810f044a2ef2014c35305c61c3c01487bb11de481c41491750dca1b840a58d8080531a1c6c0401d826e017c09340159db2066400a4009816201ba003c009000e070400e401786ae057c0244015a28242b42ba913c801b070c832400983820362003c0070382003406480c5000630f43e188ef0fd645d400481bd01d206742d5816d25f603ac0634009800630f406480c50f8620c43f58119002e056c01485ab01a606742e6816d002a00fc00440298006031461e82de802f04640628003187a00ec3e1400d800630f40d38318800715742ad8a750ab21574006801701b200a4018855b0006014c3478187016e503406a400d8aba156c001866d001900a62ac855b0052240c01780290aba00c402383d10281011e02385a50ab6156427f93eb035e2ed2023c0170ab61574001849d091e156427f80c71602318409f925d0996133c0d68ee30cc606ec08b402f8052156c2ac84fc805300a42ae855b0cd900ae09e915a805315740018046802342f48b3857522c9002e7f985751fed00160c3804b1aa1000e2ae80030016001401580190a2200443a880030b4a169c05f872f009e018c08d803102ba2a5c0bb80290099001600885a50006046c6e985a7005e084498692010ab6014c2d380030b4a167c3e180051062041c03280b6805f00442d280030236169c6e9803100a205b43e1804d0fd6014c0cf819d026600ba028c0110b4a000c2d380bd00a1019609a85cc809b169c00185a50099014600885a50006046c2d3803100a20136064804d01ed01460018029825200a2026c0fb04360132014c0110b4a000c08d85a7006205743b380290196042c026c04d035500a608d8dd3006200a403282e3068e4bec8ed835b04a20a9c028406581e6014c09980a123f64c02014c11b02e6408c4bd802e802315740018029002200c428880650dbe0382032c12d0196033c08a8a9c80231564014812d0ab6000c08a8031018e004454b8251025229d40614011818e014c00181151ba600c405981b10fa220d40b581970662004406d40298aba00a2026c55b027900a62ac8003022a00c439785110ab614ec0a183d10052032c06b80db030e013400380cf09ee01944298899034228a4007813b1b7214543a080410bc6273a032c8a7140e031a026c0cb024a17344ef889a8053144429d83d10ab615640188143000600a408c8187003a02a42f18f8317b2173200ec01d01e500a628886df00610076065832b01c100560a681188027061402586d48023207c089400d864a0292003c0070016079c0088007818e004c00681e7003a05fc1be8013003a0cfc00681e703a605840bf8749002a1cbc01485a303ce1a6c05a8991000e2e74a038084805300741ad801302c22b1c00681e700621a2400e835b0e1a014200ec00d03ce00a400e8b6d04a20514018401d8026058400681e700620b8c06c801d0a16025403f80de803b00c400e828b018d))) (q (ReplayFast.packedGroup 6 0x3c57780cd00060b1c23587bb11de1ef40a9835b0f2e220c0fb8b29165a004c011800d1675001634d80b506b216a401c81b9000a007c9b480250156252a003c003000e002c09b80350e220b1c0a9802f2759002e0228119006201340c38010800f00c40228003001604640c38041000d002e001800b006a023c044868f006d002e0018045001600f4000805b0d1e00a400b400ba1e620ec41885cd0062061a004c2590071000601380311e1a011401f804d0002011400a800f001601cc57a80771f82012c004400b843e002c60681b68033054c01540158062061c02680008017087c010804321a100261638032800f00c400a864700620004003801525ca002401d804e801300040138031000e002400a92e50f2614fc0058259003a0122005c3030119002600080150062011402380070a86002400f840880133adc972802d00360f241de83c7004e052400c80a9001203940bc800a808f0004972800700762914027403b808e00ea027cfe522b606448a84005800a39da026c00501fd010e0028ada80830014749403f800a3b0a01cc00514ed00de0028d10806b001404a4033800a33ca015c0051625001e3a18006802b00c400a8006804f00141904011800e000406687430ac60042011c2e30e2e05b47b58160803f0014819401d803a443412582491f6e4cf4115401d847e08f411d8ff9267a449a00ac18501f24202006c56b000d00060038563000a001c00680070002005439e913700063c5c00e4015a26e452c0c48f0d1fa5000600287b31fa600048a5824d1b2a446a000c00700063c5c39e800101160faa000c0010029007600080150116071200cc40900064a7a000c0011fa600c403b4017800a07b2000cf170002011400280071e1a384419681ed1aba39943ad81cd004e1984298400182023c3458591b521c60064223914b046608fc0004015800a2b6c57340138d22004a007c007000a00362b081ec800b001c00a80050006158c0268b2d001a2f841aa80410d36051c543800e801b001c0c280050006011401e8187001a1d0c03b801721d6332c7d54017800e00140018045007a061c00a800d0e86087c8cd80411206019a00ac007000a000c022803d001a1d0c01180151646350c10c86510ac6061c27e8067233643aa00ac0070ac6001c00a8651000a000c022803d09d600343a184fd07d600aa00ac007000a000c022803d09d600343a18b2d0ac613f4008cf0d00cd001600a80110046001409b8003037a04e400f8acd150e0f6c32881bf002d00560088023000a04dc15981bd002a2cec594936b002f22645144015800e00140018023026e004400a8563089900560118005026e08644bd81f70ca21804456882d012e149a008c023000a04dc0088017000e000c0de80230efa00844bd81f70132005200bc0050046000c020801582a62a1a008c003004604dc3478bbb00822a1a002c007001a0c7c00a86930d1e00145d980070d0a00343a18023036a4efc01f8050800b001c34786910d0e1a1400687430022008c95a8017036a00fc5948007001a1d0c0088685256a008c343868f002e06d401f8045000e1a3c2b18004802f001c006831f195100560478022801f001c0068743006e013a002c4fd000a001c0068743030a019c9729080801b001c006877d01c5003600e8007001a271400a800f0006005c0199369168e3ce4832819700b100ce0078003028e412a00bc0070d4e003c00190e310b603e2006c007138a003400a80230432005c0198035030e158401180891b0100d600386a7001e000c0a380f88067008c0018cd105b2481c017c6871ad5005e0118219001e005a006c00f0046003410c8017000e008c0068219138a003c0018035005e051c02e8b2c805f001c0118219060e27140078003005e2e6c651803307d632240a3805720c900be0038023043227143be82d7036a470402b8045181a00bc6a84035800e0c1c01a8899243e21e4011800314e60bc49348c92806b001c4e281870b9900360118153001900be01f8090801b001c00e86a7138a003c001814720962d1c8cd800d1efa186c03b906f0d462cfa00ec00f0046054c00bc003150d00562ee8903001f001c00181e7032a008c3be800f013200c482f863d002e00540c38e890b5a226444d889d1062018c422887910961e5c0818157003a00bc05381c4805f001c0ca800303ce003c3be80990062417c31e8017002a16b40318e891132211443c889b109622743cb80231062040c0c38157003a225c8ba830706ae3514428813d05720eac1ad9215192500760c3800308ea01940218d450d222144244885901e200d40518da523e50056003800f03ce000c01880170efa417c31e830701320d5c01e801d08ea005443c804b190e1c840c78d52803b001c0f38003007a1df4018800f013200e402b8d50802b001c0f38003007a003c00b877d20be18f423a887d0f2e055c59e800700621df40f3800f013200540018061226e23f4835401783c6079c0af816101b9003e003800300461c440078017005e014c4788cc5008202e400e4053800e000c0f3800f002e00bc011871111e201540208e450ac6014a02ac0031a8601360a98022802f003c0268de7000e079c0118711002e0cc2026c00700461c440208bbb003b0cc42b18186801f079c07781e70046003c0a98b3a802f) (q (ReplayFast.packedGroup 1 0x33400c800b00060004007804500120012005c003000e2bbc0668bbb28ce054c5704001800e0acc0668001005607a432887d68003000c00380010566) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38704 : (runProg 6 (evenMask 217) (s38704,get4 s38704 0) p38704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h76 h80 h84 h87 h90 h107 h108 h114 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38704 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3528,Z6884,(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z4364,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1796 107),(R Z5320 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2586,Z6068,Z2586,Z2586⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3715,Z7165,(R (R Z191 u76 76) u84 84)⟩,⟨Z1103,Z4583,Z1103,Z1103⟩,⟨(R Z1946 u46 46),(R Z5450 u117 117),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2743 u61 61),Z6350,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3882,(R Z7592 u28 28),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1364 u28 28),(R Z4813 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2079 u120 120),Z5615,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2960 121),Z6526,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z629,Z4200,Z629,Z629⟩,⟨Z1606,Z5010,Z1606,Z1606⟩,⟨(R Z2321 u61 61),(R (R Z5839 u114 114) u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6740,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3593,Z6911,(R u65 Z26 65)⟩,⟨(R (R Z913 u84 84) u114 114),Z4403,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1839 u44 44),(R (R Z5346 u90 90) u114 114),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2649,(R Z6130 u28 28),Z2649,Z2649⟩⟩,⟨⟨Z267,Z3763,Z7309,Z267⟩,⟨Z1127,(R Z4659 u117 117),Z1127,Z1127⟩,⟨Z1966,Z5486,Z1966,Z1966⟩,⟨(R u56 Z2826 56),Z6400,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3990 u76 76),Z7707,(R u65 Z424 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z4847 u76 76),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2128 121),Z5664,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6566 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4260 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u80 Z1646 80),(R Z5198 u90 90),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u126 Z2388 126),Z5930,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3352,Z6793,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,Z7039,(R u1 Z42 1)⟩,⟨(R u20 Z976 20),Z4474,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u108 Z1861 108),(R Z5371 u90 90),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2668,Z6182,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z302 7),Z3808,Z7489,(R u7 Z302 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z4715 u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u7 Z1993 7),(R Z5528 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u56 Z2879 56),Z6438,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z484,(R Z4020 u76 76),(R Z7751 u28 28),Z484⟩,⟨Z1487,(R (R Z4892 u76 76) u114 114),Z1487,Z1487⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5709,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u108 Z3116 108),Z6622,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4295 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z5233,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2451 u127 127),Z5984,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3413,(R Z6829 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3668,Z7120,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1070 u87 87),Z4524,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1902,(R (R Z5413 u90 90) u117 117),Z1902,Z1902⟩,⟨Z2700,Z6244,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z327 71),Z3860,(R Z7524 u28 28),(R u71 Z327 71)⟩,⟨(R u57 Z1254 57),(R (R Z4778 u76 76) u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2031,(R Z5568 u117 117),Z2031,Z2031⟩,⟨(R u57 Z2941 57),Z6484,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u107 Z538 107),Z4075,Z7825,(R u107 Z538 107)⟩,⟨(R u63 Z1560 63),(R Z4960 u114 114),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5762 u114 114),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3206 126),Z6686,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 Z794 80),Z4330,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1735,(R Z5271 u114 114),Z1735,Z1735⟩,⟨(R u80 Z2500 80),Z6024,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3449,Z6856,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3563,Z6889,(R u1 Z14 1)⟩,⟨(R u65 Z851 65),Z4379,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R Z5325 u90 90),Z1814,Z1814⟩,⟨Z2623,Z6092,Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3738,(R Z7217 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1112,(R Z4627 u114 114),Z1112,Z1112⟩,⟨(R Z1950 u46 46),(R Z5458 u114 114),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2777 62),Z6360,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3886,Z7607,(R u80 (R u71 Z369 71) 80)⟩,⟨Z1375,(R (R Z4820 u76 76) u114 114),Z1375,Z1375⟩,⟨Z2083,Z5630,Z2083,Z2083⟩,⟨(R u121 Z2964 121),(R Z6534 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z644,(R Z4231 u114 114),Z644,Z644⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5019,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2336,(R (R Z5853 u114 114) u117 117),Z2336,Z2336⟩,⟨Z3322,Z6746,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3608,Z6926,(R u65 Z30 65)⟩,⟨(R u20 Z919 20),(R Z4408 u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1848,(R Z5353 u90 90),Z1848,Z1848⟩,⟨Z2656,Z6144,Z2656,Z2656⟩⟩,⟨⟨Z287,Z3778,Z7348,Z287⟩,⟨(R u7 Z1137 7),Z4668,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1972,(R (R Z5495 u114 114) u117 117),Z1972,Z1972⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6408,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3996 u76 76),Z7732,(R u65 Z431 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z4853 u76 76) u114 114),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5680,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u121 Z3048 121),Z6580,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 Z681 80),(R Z4270 u90 90),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u80 Z1652 80),(R (R Z5204 u90 90) u117 117),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u126 Z2394 126),Z5954,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3372,Z6801,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,Z7084,(R u65 Z63 65)⟩,⟨(R u20 Z983 20),Z4486,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1867,(R (R Z5378 u90 90) u117 117),Z1867,Z1867⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6192,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u7 Z310 7),Z3827,Z7494,(R u7 Z310 7)⟩,⟨Z1222,(R Z4738 u76 76),Z1222,Z1222⟩,⟨(R u71 Z2007 71),Z5537,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u56 Z2885 56),Z6445,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4027 u76 76) u114 114),(R Z7760 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨Z1497,Z4926,Z1497,Z1497⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5725,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6634,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4300 u90 90) u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1701 65),(R Z5243 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z5992 u28 28),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3425,Z6838,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3674,(R Z7131 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1075 u87 87) u117 117),Z4535,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R Z1920 u117 117),Z5424,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6254 u28 28),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨Z334,Z3864,Z7547,Z334⟩,⟨(R u121 Z1279 121),(R (R Z4786 u76 76) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u56 Z2042 56),Z5590,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6496 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4091,Z7848,(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u63 Z1568 63),(R Z4973 u114 114),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u108 Z2282 108),Z5772,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u126 Z3210 126),Z6710,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z4339,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1756,(R Z5286 u114 114),Z1756,Z1756⟩,⟨(R u57 Z2515 57),Z6032,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3455,Z6861,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3569,Z6893,(R u1 Z18 1)⟩,⟨Z864,Z4384,Z864,Z864⟩,⟨Z1822,(R Z5333 u90 90),Z1822,Z1822⟩,⟨Z2635,Z6104,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3754,(R Z7249 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1116,(R Z4636 u117 117),Z1116,Z1116⟩,⟨Z1954,Z5465,Z1954,Z1954⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6370,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z3927,(R Z7650 u28 28),(R u1 Z392 1)⟩,⟨Z1387,(R Z4830 u76 76),Z1387,Z1387⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5639 u114 114) u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6544 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z650,(R Z4240 u117 117),Z650,Z650⟩,⟨Z1637,(R Z5036 u114 114),Z1637,Z1637⟩,⟨Z2345,Z5874,Z2345,Z2345⟩,⟨Z3328,Z6757,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z6965,(R u65 Z34 65)⟩,⟨Z958,Z4422,Z958,Z958⟩,⟨(R u108 Z1852 108),(R Z5358 u90 90),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2660,Z6158,Z2660,Z2660⟩⟩,⟨⟨Z291,Z3784,(R Z7360 u28 28),Z291⟩,⟨(R u7 Z1145 7),(R Z4686 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1976,Z5509,Z1976,Z1976⟩,⟨(R u63 Z2839 63),Z6416,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z450,(R Z4006 u76 76),(R Z7739 u28 28),Z450⟩,⟨Z1464,(R Z4866 u76 76),Z1464,Z1464⟩,⟨(R u108 Z2166 108),(R Z5687 u114 114),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3071,Z6596,Z3071,Z3071⟩⟩,⟨⟨(R u80 Z690 80),(R Z4282 u90 90),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u1 Z1666 1),Z5215,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2411 63),Z5960,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3380,(R Z6808 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,Z7090,(R u65 Z67 65)⟩,⟨Z1023,Z4496,Z1023,Z1023⟩,⟨Z1879,(R (R Z5393 u90 90) u117 117),Z1879,Z1879⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6208,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u7 Z316 7),Z3831,(R Z7512 u28 28),(R u7 Z316 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z4744 u76 76),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u71 Z2016 71),(R Z5545 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6452,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z496,(R Z4042 u76 76),Z7798,Z496⟩,⟨(R u126 Z1535 126),(R Z4939 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2230 107),(R Z5732 u114 114),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3198 126),Z6650,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4313,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,Z5256,Z1712,Z1712⟩,⟨(R u108 (R u80 Z2487 80) 108),Z6002,(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,⟨Z3433,(R Z6842 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3690,Z7138,(R u20 Z158 20)⟩,⟨Z1082,Z4559,Z1082,Z1082⟩,⟨Z1924,Z5429,Z1924,Z1924⟩,⟨Z2723,Z6268,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z340 7),Z3874,(R Z7578 u28 28),(R u7 Z340 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z4791 u76 76) u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2052,Z5600,Z2052,Z2052⟩,⟨(R u121 Z2952 121),Z6504,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z606,(R Z4107 u117 117),Z606,Z606⟩,⟨Z1582,Z4983,Z1582,Z1582⟩,⟨Z2306,(R Z5784 u117 117),Z2306,Z2306⟩,⟨(R u63 Z3231 63),Z6724,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z4344,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R Z1762 u114 114),(R Z5292 u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u121 Z2548 121),Z6046,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3503,Z6868,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,Z6898,(R u65 Z22 65)⟩,⟨(R u20 Z879 20),Z4396,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1830,(R Z5340 u90 90),Z1830,Z1830⟩,⟨Z2644,Z6120,Z2644,Z2644⟩⟩,⟨⟨Z247,Z3759,Z7258,Z247⟩,⟨Z1123,(R Z4650 u114 114),Z1123,Z1123⟩,⟨Z1960,Z5481,Z1960,Z1960⟩,⟨(R u62 Z2792 62),Z6384,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3975 u76 76),(R Z7689 u28 28),(R u65 Z415 65)⟩,⟨Z1391,(R Z4838 u76 76),Z1391,Z1391⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5655,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6558 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4254 u90 90),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1641,(R Z5047 u117 117),Z1641,Z1641⟩,⟨(R u126 Z2380 126),Z5902,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3337,Z6771,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,Z7003,(R u1 Z38 1)⟩,⟨(R (R Z968 u84 84) u87 87),Z4451,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1857,(R Z5365 u90 90),Z1857,Z1857⟩,⟨Z2664,Z6166,Z2664,Z2664⟩⟩,⟨⟨Z295,Z3801,Z7383,Z295⟩,⟨Z1182,(R Z4696 u117 117),Z1182,Z1182⟩,⟨(R u7 Z1986 7),Z5519,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6426,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨Z459,(R Z4011 u76 76),(R Z7745 u28 28),Z459⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z4881 u76 76),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2177 108),(R Z5696 u114 114),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3105 108),Z6608,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z703,(R Z4288 u90 90),Z703,Z703⟩,⟨(R u1 Z1677 1),Z5223,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2429,Z5976,Z2429,Z2429⟩,⟨Z3386,Z6816,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,Z7098,(R u65 Z71 65)⟩,⟨Z1046,Z4514,Z1046,Z1046⟩,⟨Z1894,(R Z5401 u90 90),Z1894,Z1894⟩,⟨(R u56 Z2683 56),Z6224,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z320 71),Z3837,Z7520,(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),(R (R Z4768 u76 76) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2022 71),Z5561,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2935 57),Z6464,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4060 u90 90),Z7809,(R Z517 u43 43)⟩,⟨(R u126 Z1546 126),(R (R Z4948 u90 90) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5741 u114 114),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3202 126),Z6668,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4322,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,(R Z5264 u117 117),Z1726,Z1726⟩,⟨(R u108 (R u80 Z2493 80) 108),Z6010,(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,⟨Z3443,(R Z6847 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z163,Z3708,Z7150,Z163⟩,⟨(R Z1098 u30 30),Z4570,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1931,(R Z5439 u117 117),Z1931,Z1931⟩,⟨Z2735,Z6284,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z361 71),Z3878,(R Z7588 u28 28),(R u71 Z361 71)⟩,⟨Z1355,(R Z4799 u76 76),Z1355,Z1355⟩,⟨Z2069,Z5606,Z2069,Z2069⟩,⟨(R u121 Z2956 121),Z6512,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z621,(R Z4192 u90 90),Z621,Z621⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z4996 u114 114),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5826 u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6735,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4354 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1787 u43 43),(R Z5301 u114 114),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2581,Z6056,Z2581,Z2581⟩,⟨Z3519,Z6876,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3530,Z6885,(R u1 Z11 1)⟩,⟨(R u65 Z845 65),Z4371,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1799 107),(R (R Z5321 u90 90) u114 114),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2613,Z6076,Z2613,Z2613⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3733,Z7176,(R (R Z192 u76 76) u84 84)⟩,⟨Z1105,Z4584,Z1105,Z1105⟩,⟨Z1947,Z5452,Z1947,Z1947⟩,⟨(R Z2744 u61 61),Z6352,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z3883,(R Z7594 u28 28),(R u71 Z366 71)⟩,⟨Z1369,(R Z4814 u76 76),Z1369,Z1369⟩,⟨(R Z2080 u120 120),Z5625,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2961 121),Z6528,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z631,Z4203,Z631,Z631⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5013,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2325,(R Z5841 u114 114),Z2325,Z2325⟩,⟨Z3319,Z6741,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3594,Z6918,(R u65 Z27 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4404,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1844 u44 44),(R (R Z5348 u90 90) u117 117),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2651,(R Z6132 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z268,Z3764,(R Z7322 u28 28),Z268⟩,⟨Z1128,(R Z4660 u117 117),Z1128,Z1128⟩,⟨Z1968,(R Z5488 u114 114),Z1968,Z1968⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6402,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3992 u76 76),Z7716,(R u65 Z427 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z4849 u76 76),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2136,(R Z5666 u114 114),Z2136,Z2136⟩,⟨(R u57 Z3033 57),(R Z6568 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4263 u90 90),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u80 Z1649 80),(R Z5200 u90 90),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u126 Z2390 126),Z5934,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3353,Z6795,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R Z7043 u28 28),(R u1 Z43 1)⟩,⟨(R u20 Z977 20),Z4475,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u108 Z1862 108),(R Z5374 u90 90),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u20 Z2670 20),Z6184,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z304 7),Z3809,Z7490,(R u7 Z304 7)⟩,⟨(R u56 Z1197 56),(R Z4716 u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u7 Z1995 7),Z5530,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u56 Z2881 56),Z6440,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4022 u76 76),(R Z7752 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨Z1490,(R (R Z4899 u76 76) u117 117),Z1490,Z1490⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5711 u114 114),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u108 Z3117 108),Z6626,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4297 u90 90) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),Z5237,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z5986,Z2454,Z2454⟩,⟨Z3417,Z6832,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3670,(R Z7128 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1072 u87 87) u117 117),Z4527,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1908,Z5419,Z1908,Z1908⟩,⟨(R (R Z2713 u114 114) u120 120),Z6245,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),Z3861,(R Z7526 u28 28),(R u71 Z329 71)⟩,⟨(R u121 Z1274 121),(R (R Z4780 u76 76) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u56 Z2036 56),(R (R Z5573 u114 114) u117 117),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z2945 57),Z6488,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4079,Z7832,(R Z540 u76 76)⟩,⟨(R u63 Z1562 63),Z4967,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5764 u117 117),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 Z3207 126),Z6688,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 Z798 80),Z4331,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1743,(R Z5273 u117 117),Z1743,Z1743⟩,⟨Z2507,Z6026,Z2507,Z2507⟩,⟨Z3451,Z6857,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,Z6890,(R u1 Z15 1)⟩,⟨(R u65 Z853 65),Z4380,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,(R Z5328 u90 90),Z1818,Z1818⟩,⟨Z2629,Z6098,Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3739,Z7218,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1113,Z4630,Z1113,Z1113⟩,⟨Z1951,Z5459,Z1951,Z1951⟩,⟨(R u62 Z2780 62),(R Z6362 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z3895 u76 76),Z7613,(R u71 Z370 71)⟩,⟨Z1376,(R (R Z4822 u76 76) u117 117),Z1376,Z1376⟩,⟨(R u57 Z2089 57),(R Z5632 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6536 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z646,Z4235,Z646,Z646⟩,⟨Z1633,Z5029,Z1633,Z1633⟩,⟨Z2339,(R Z5855 u114 114),Z2339,Z2339⟩,⟨Z3323,Z6747,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3609,Z6929,(R u65 Z31 65)⟩,⟨(R u20 Z922 20),Z4414,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u108 Z1849 108),(R Z5355 u90 90),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2657,Z6148,Z2657,Z2657⟩⟩,⟨⟨Z288,Z3780,(R Z7354 u28 28),Z288⟩,⟨(R u7 Z1139 7),(R Z4674 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1973,(R Z5497 u114 114),Z1973,Z1973⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z6410 u28 28),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z436,(R Z3998 u76 76),(R Z7733 u28 28),Z436⟩,⟨Z1447,(R Z4860 u76 76),Z1447,Z1447⟩,⟨(R Z2161 u46 46),(R Z5681 u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6582,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u80 Z682 80),(R Z4271 u90 90),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1654,(R Z5206 u90 90),Z1654,Z1654⟩,⟨Z2401,Z5956,Z2401,Z2401⟩,⟨Z3373,Z6804,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R Z7085 u28 28),(R u65 Z64 65)⟩,⟨(R u20 Z986 20),(R Z4490 u114 114),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1871,(R Z5380 u90 90),Z1871,Z1871⟩,⟨(R u20 Z2675 20),(R Z6194 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z312 7),Z3828,Z7496,(R u7 Z312 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z4739 u76 76),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u71 Z2010 71),(R Z5538 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u56 Z2888 56),Z6446,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4030 u76 76),(R Z7761 u28 28),(R Z491 u90 90)⟩,⟨Z1498,Z4927,Z1498,Z1498⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5726 u114 114),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z6636,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4306 u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1703 65),Z5245,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z5996,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3427,(R Z6839 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3675,(R Z7132 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R Z4539 u117 117),Z1076,Z1076⟩,⟨(R Z1921 u117 117),(R Z5425 u114 114),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6256 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z335 7),Z3866,Z7559,(R u7 Z335 7)⟩,⟨(R u121 Z1280 121),(R (R Z4787 u76 76) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u56 Z2044 56),(R Z5592 u114 114),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2949 121),Z6498,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4095,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R u63 Z1569 63),(R Z4975 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u108 Z2285 108),(R (R Z5775 u114 114) u117 117),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3228 63),Z6712,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z4340,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R Z1759 u114 114),Z5287,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u57 Z2516 57),Z6036,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3456,Z6864,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,Z6894,(R u65 Z19 65)⟩,⟨(R u20 Z866 20),Z4390,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1824,(R (R Z5334 u90 90) u114 114),Z1824,Z1824⟩,⟨Z2640,Z6108,Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3756,(R Z7250 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,Z4642,Z1118,Z1118⟩,⟨Z1956,(R Z5467 u114 114),Z1956,Z1956⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6376,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z3931,Z7659,(R u1 Z398 1)⟩,⟨Z1388,(R (R Z4832 u76 76) u114 114),Z1388,Z1388⟩,⟨(R u121 Z2115 121),(R Z5641 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6548 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z651,Z4246,Z651,Z651⟩,⟨(R u80 Z1638 80),Z5040,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2346,Z5878,Z2346,Z2346⟩,⟨Z3331,Z6759,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R Z6972 u28 28),Z35⟩,⟨(R (R Z964 u84 84) u87 87),Z4427,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u108 Z1853 108),(R (R Z5359 u90 90) u117 117),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2661,Z6160,Z2661,Z2661⟩⟩,⟨⟨Z292,Z3786,Z7365,Z292⟩,⟨(R u7 Z1146 7),(R Z4687 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1977,Z5511,Z1977,Z1977⟩,⟨(R u63 Z2842 63),Z6418,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z452,(R Z4007 u76 76),(R Z7741 u28 28),Z452⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z4876 u76 76),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2171,(R Z5689 u117 117),Z2171,Z2171⟩,⟨(R (R Z3092 u44 44) u64 64),Z6600,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u80 Z691 80),(R Z4283 u90 90),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u1 Z1672 1),(R Z5216 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2415 63),Z5964,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3382,Z6809,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3653,Z7093,(R u65 Z68 65)⟩,⟨Z1027,(R Z4498 u117 117),Z1027,Z1027⟩,⟨Z1885,(R Z5395 u90 90),Z1885,Z1885⟩,⟨Z2680,Z6212,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z317 7),Z3832,Z7513,(R u7 Z317 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z4745 u76 76) u114 114),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u71 Z2018 71),(R Z5547 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6454 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z499,Z4055,Z7801,Z499⟩,⟨(R u126 Z1536 126),(R Z4940 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u107 Z2232 107),(R Z5734 u117 117),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3199 126),Z6652,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4316,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1720,Z5260,Z1720,Z1720⟩,⟨(R u80 Z2489 80),Z6004,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3437,(R Z6843 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z159,Z3691,Z7145,Z159⟩,⟨Z1083,Z4560,Z1083,Z1083⟩,⟨Z1925,Z5432,Z1925,Z1925⟩,⟨Z2729,Z6269,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z341 7),Z3875,Z7581,(R u7 Z341 7)⟩,⟨(R Z1312 u28 28),(R (R (R Z4793 u76 76) u90 90) u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2057,Z5601,Z2057,Z2057⟩,⟨(R u121 Z2953 121),Z6506,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z609,Z4115,Z609,Z609⟩,⟨Z1585,(R Z4987 u117 117),Z1585,Z1585⟩,⟨Z2308,(R Z5817 u114 114),Z2308,Z2308⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6726,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z811,(R Z4346 u114 114),Z811,Z811⟩,⟨(R Z1763 u114 114),(R Z5294 u117 117),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2556 u114 114) u117 117),Z6048,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3505,Z6869,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,Z6899,(R u65 Z23 65)⟩,⟨Z882,(R Z4397 u114 114),Z882,Z882⟩,⟨Z1831,(R Z5342 u90 90),Z1831,Z1831⟩,⟨Z2645,Z6124,Z2645,Z2645⟩⟩,⟨⟨Z259,Z3760,Z7264,Z259⟩,⟨Z1124,Z4654,Z1124,Z1124⟩,⟨Z1961,(R Z5482 u114 114),Z1961,Z1961⟩,⟨(R u126 Z2818 126),Z6392,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3983 u76 76),(R Z7692 u28 28),(R u65 Z418 65)⟩,⟨Z1392,(R Z4839 u76 76),Z1392,Z1392⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5657 u114 114),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3020 57),(R Z6560 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z4256 u90 90),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨(R u80 Z1642 80),(R Z5193 u90 90),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u126 Z2382 126),Z5906,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3339,Z6772,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,Z7016,(R u1 Z39 1)⟩,⟨(R u20 Z971 20),(R Z4455 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u108 Z1858 108),(R Z5366 u90 90),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2665,Z6168,Z2665,Z2665⟩⟩,⟨⟨Z296,Z3803,Z7387,Z296⟩,⟨(R u20 Z1183 20),Z4702,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u7 Z1987 7),Z5521,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6428,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z461,(R Z4012 u76 76),(R Z7746 u28 28),Z461⟩,⟨Z1475,(R (R Z4883 u76 76) u114 114),Z1475,Z1475⟩,⟨Z2187,(R Z5698 u117 117),Z2187,Z2187⟩,⟨(R u108 Z3107 108),Z6610,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z705,(R (R Z4291 u90 90) u114 114),Z705,Z705⟩,⟨(R u1 Z1678 1),Z5224,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u107 Z2432 107),Z5978,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3388,Z6817,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z88,Z3663,Z7102,Z88⟩,⟨Z1047,Z4515,Z1047,Z1047⟩,⟨Z1895,(R (R (R Z5404 u90 90) u114 114) u117 117),Z1895,Z1895⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6226,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u71 Z322 71),Z3854,Z7521,(R u71 Z322 71)⟩,⟨(R u57 Z1245 57),(R Z4771 u76 76),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2023 71),(R Z5562 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2936 57),Z6468,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z518 u43 43),Z4064,Z7810,(R Z518 u43 43)⟩,⟨Z1553,(R Z4950 u90 90),Z1553,Z1553⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5745,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 Z3203 126),Z6672,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4324,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,Z5266,Z1729,Z1729⟩,⟨(R u80 Z2495 80),Z6012,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3445,Z6849,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3710,Z7153,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1100 u30 30),Z4571,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1936,Z5441,Z1936,Z1936⟩,⟨Z2738,Z6288,Z2738,Z2738⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3879,(R Z7589 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1358,(R Z4805 u76 76),Z1358,Z1358⟩,⟨Z2071,Z5609,Z2071,Z2071⟩,⟨(R u121 Z2957 121),Z6514,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z623,Z4196,Z623,Z623⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z4998 u117 117),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5828 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 Z3302 126),Z6737,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z828 1),(R Z4355 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1788,(R Z5308 u117 117),Z1788,Z1788⟩,⟨Z2582,Z6058,Z2582,Z2582⟩,⟨Z3521,Z6877,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3531,Z6887,(R u1 Z12 1)⟩,⟨(R u65 Z847 65),Z4374,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1805 107),(R Z5322 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2619,Z6080,Z2619,Z2619⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3735,Z7203,(R (R Z193 u76 76) u84 84)⟩,⟨Z1106,Z4623,Z1106,Z1106⟩,⟨(R Z1948 u46 46),Z5456,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2772,Z6356,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z367 71),Z3884,(R Z7595 u28 28),(R u71 Z367 71)⟩,⟨Z1372,(R Z4816 u76 76),Z1372,Z1372⟩,⟨(R Z2081 u120 120),(R Z5626 u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2962 121),Z6530,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z632,Z4216,Z632,Z632⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5015 u114 114),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2332,Z5845,Z2332,Z2332⟩,⟨Z3320,Z6743,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,Z6920,(R u65 Z28 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4406 u117 117),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u108 Z1846 108),(R Z5350 u90 90),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2652,Z6134,Z2652,Z2652⟩⟩,⟨⟨Z269,Z3775,(R Z7333 u28 28),Z269⟩,⟨(R u7 Z1132 7),Z4666,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1969,(R Z5490 u117 117),Z1969,Z1969⟩,⟨(R u56 Z2828 56),Z6404,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3994 u76 76),Z7717,(R u65 Z428 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z4851 u76 76),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2145,(R Z5668 u117 117),Z2145,Z2145⟩,⟨(R u121 Z3046 121),Z6572,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4266 u90 90),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1650,(R Z5201 u90 90),Z1650,Z1650⟩,⟨(R u126 Z2391 126),Z5942,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3355,(R Z6796 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R Z7058 u28 28),(R u1 Z44 1)⟩,⟨(R u20 Z980 20),Z4476,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1863,(R Z5375 u90 90),Z1863,Z1863⟩,⟨(R u56 Z2671 56),Z6188,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z306 7),Z3823,(R Z7491 u28 28),(R u7 Z306 7)⟩,⟨(R u20 Z1199 20),(R Z4734 u76 76),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u7 Z1996 7),Z5532,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u56 Z2882 56),Z6442,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4023 u76 76),(R Z7753 u28 28),(R Z488 u76 76)⟩,⟨Z1495,(R Z4921 u90 90),Z1495,Z1495⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5713 u117 117),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3119,Z6628,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4298 u90 90) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),Z5239,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5988,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3422,Z6834,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3671,(R Z7129 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1073 u87 87) u117 117),Z4528,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R Z1918 u117 117),Z5420,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6248,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),Z3862,(R Z7529 u28 28),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R Z4782 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u56 Z2038 56),(R Z5575 u114 114),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z2946 57),Z6492,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z548,Z4082,Z7835,Z548⟩,⟨(R u63 Z1563 63),Z4969,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u108 Z2279 108),Z5766,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3208 126),Z6702,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u80 Z799 80),Z4332,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1749,Z5275,Z1749,Z1749⟩,⟨(R u57 Z2509 57),Z6028,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3452,Z6858,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R Z6891 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),Z4382,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,(R Z5330 u90 90),Z1819,Z1819⟩,⟨Z2630,Z6100,Z2630,Z2630⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3741,(R Z7238 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,Z4631,Z1114,Z1114⟩,⟨Z1952,(R Z5460 u117 117),Z1952,Z1952⟩,⟨(R u62 Z2781 62),(R Z6364 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z387,Z3914,Z7625,Z387⟩,⟨Z1381,(R Z4824 u76 76),Z1381,Z1381⟩,⟨(R u57 Z2100 57),(R Z5634 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6538 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z647,(R Z4237 u117 117),Z647,Z647⟩,⟨Z1634,(R Z5030 u114 114),Z1634,Z1634⟩,⟨Z2342,(R (R Z5858 u114 114) u117 117),Z2342,Z2342⟩,⟨Z3324,(R Z6754 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3610,Z6931,(R u65 Z32 65)⟩,⟨(R u20 Z926 20),Z4415,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1850,(R Z5356 u90 90),Z1850,Z1850⟩,⟨Z2658,Z6150,Z2658,Z2658⟩⟩,⟨⟨Z289,Z3782,(R Z7355 u28 28),Z289⟩,⟨(R u7 Z1141 7),(R Z4675 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1974,(R Z5499 u117 117),Z1974,Z1974⟩,⟨(R u63 Z2836 63),(R Z6412 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z440,(R Z3999 u76 76),(R Z7734 u28 28),Z440⟩,⟨Z1459,(R (R Z4862 u76 76) u114 114),Z1459,Z1459⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5683 u117 117),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u121 Z3059 121),Z6584,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z683,(R Z4274 u90 90),Z683,Z683⟩,⟨Z1659,Z5209,Z1659,Z1659⟩,⟨(R u63 Z2404 63),Z5957,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3375,Z6805,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,Z7086,(R u65 Z65 65)⟩,⟨(R u20 Z989 20),(R Z4491 u114 114),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1873,(R Z5390 u90 90),Z1873,Z1873⟩,⟨(R u56 Z2677 56),(R Z6196 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z314 7),Z3829,Z7499,(R u7 Z314 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z4740 u76 76),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u71 Z2012 71),Z5540,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u56 Z2897 56),Z6448,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4031 u76 76),(R Z7762 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨Z1499,Z4935,Z1499,Z1499⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z5728 u117 117),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3195 126),Z6644,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4307 u90 90),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1704 65),Z5251,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z5998,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3428,(R Z6840 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z141,Z3677,(R Z7135 u28 28),Z141⟩,⟨Z1077,Z4546,Z1077,Z1077⟩,⟨(R Z1922 u117 117),Z5426,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6260,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),Z3868,Z7566,(R u7 Z337 7)⟩,⟨(R Z1282 u90 90),(R (R Z4788 u76 76) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u56 Z2047 56),(R Z5594 u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2950 121),Z6500,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z599,(R Z4099 u114 114),Z599,Z599⟩,⟨Z1574,Z4977,Z1574,Z1574⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5777 u114 114),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨(R u63 Z3229 63),Z6713,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z4342,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1760,(R Z5288 u117 117),Z1760,Z1760⟩,⟨(R u57 Z2518 57),Z6037,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3458,Z6866,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,Z6895,(R u65 Z20 65)⟩,⟨(R u20 Z875 20),Z4391,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1825,(R (R Z5336 u90 90) u117 117),Z1825,Z1825⟩,⟨Z2642,Z6116,Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3757,(R Z7252 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,Z4643,Z1119,Z1119⟩,⟨Z1957,(R Z5469 u117 117),Z1957,Z1957⟩,⟨(R u62 Z2789 62),Z6380,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z404 1),Z3947,Z7665,(R u1 Z404 1)⟩,⟨Z1389,(R (R Z4834 u76 76) u117 117),Z1389,Z1389⟩,⟨(R u121 Z2117 121),(R Z5648 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6550 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z652,Z4247,Z652,Z652⟩,⟨Z1639,(R (R Z5043 u114 114) u117 117),Z1639,Z1639⟩,⟨Z2347,Z5890,Z2347,Z2347⟩,⟨Z3333,Z6762,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,Z6976,(R u1 Z36 1)⟩,⟨(R (R Z966 u84 84) u87 87),Z4442,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1854,(R Z5361 u90 90),Z1854,Z1854⟩,⟨Z2662,Z6162,Z2662,Z2662⟩⟩,⟨⟨Z293,Z3787,Z7372,Z293⟩,⟨(R u7 Z1148 7),(R Z4688 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1981 7),Z5513,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6422,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z453,(R Z4008 u76 76),(R Z7742 u28 28),Z453⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z4877 u76 76) u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2173 108),Z5691,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6602,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u80 Z692 80),(R Z4286 u90 90),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u1 Z1674 1),(R Z5218 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2423 u43 43),Z5968,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3384,Z6811,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,Z7096,(R u65 Z69 65)⟩,⟨Z1032,(R Z4499 u117 117),Z1032,Z1032⟩,⟨Z1888,(R (R Z5397 u90 90) u114 114),Z1888,Z1888⟩,⟨(R u20 Z2681 20),Z6214,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z318 71),Z3833,Z7515,(R u71 Z318 71)⟩,⟨Z1235,(R (R Z4747 u76 76) u117 117),Z1235,Z1235⟩,⟨(R u71 Z2019 71),Z5549,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6456 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z514,(R Z4058 u90 90),Z7803,Z514⟩,⟨(R u126 Z1541 126),(R Z4944 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2233 107),Z5736,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3200 126),Z6656,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4318,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1723,Z5261,Z1723,Z1723⟩,⟨(R u80 Z2490 80),Z6006,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3439,(R Z6845 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3696,Z7147,(R u20 Z160 20)⟩,⟨Z1088,Z4562,Z1088,Z1088⟩,⟨Z1927,Z5435,Z1927,Z1927⟩,⟨Z2731,Z6272,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z344 7),Z3876,Z7583,(R u7 Z344 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z4795 u76 76) u90 90) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2058,(R Z5602 u114 114),Z2058,Z2058⟩,⟨(R u121 Z2954 121),Z6508,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z615,Z4116,Z615,Z615⟩,⟨Z1591,Z4989,Z1591,Z1591⟩,⟨Z2310,Z5821,Z2310,Z2310⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6731,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4348 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1764 u114 114),Z5296,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2576,Z6050,Z2576,Z2576⟩,⟨Z3506,Z6872,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,Z6900,(R u65 Z24 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4400 u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1834,(R Z5344 u90 90),Z1834,Z1834⟩,⟨Z2646,Z6126,Z2646,Z2646⟩⟩,⟨⟨Z261,Z3761,Z7285,Z261⟩,⟨Z1125,Z4655,Z1125,Z1125⟩,⟨Z1962,Z5483,Z1962,Z1962⟩,⟨(R (R (R Z2821 u114 114) u117 117) u120 120),Z6394,(R (R (R Z2821 u114 114) u117 117) u120 120),(R (R (R Z2821 u114 114) u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3984 u76 76),(R Z7695 u28 28),(R u65 Z421 65)⟩,⟨Z1393,(R Z4842 u76 76),Z1393,Z1393⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5659 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3022 57),(R Z6562 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4258 u90 90),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1643,(R Z5195 u90 90),Z1643,Z1643⟩,⟨(R u126 Z2384 126),Z5918,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3341,Z6774,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,Z7024,(R u1 Z40 1)⟩,⟨(R u20 Z973 20),Z4470,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u108 Z1859 108),(R (R Z5367 u90 90) u114 114),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2666,Z6172,Z2666,Z2666⟩⟩,⟨⟨Z297,Z3805,Z7390,Z297⟩,⟨(R u20 Z1193 20),Z4703,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u7 Z1990 7),Z5524,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6430,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z462,(R Z4018 u76 76),(R Z7748 u28 28),Z462⟩,⟨Z1484,(R (R Z4885 u76 76) u117 117),Z1484,Z1484⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5700,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u108 Z3114 108),Z6612,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4292 u90 90) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),Z5227,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2438 107),Z5980,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3390,Z6822,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3665,Z7104,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,Z4516,Z1049,Z1049⟩,⟨Z1897,(R (R Z5406 u90 90) u114 114),Z1897,Z1897⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6232,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u71 Z324 71),Z3858,(R Z7522 u28 28),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),(R Z4774 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2024,Z5564,Z2024,Z2024⟩,⟨(R u57 Z2939 57),Z6472,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4067,Z7815,(R Z519 u43 43)⟩,⟨Z1554,Z4953,Z1554,Z1554⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5748 u117 117),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3204 126),Z6680,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 Z787 80),Z4327,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1732,Z5269,Z1732,Z1732⟩,⟨(R u108 (R u80 Z2498 80) 108),Z6020,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,⟨Z3446,Z6851,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3712,Z7155,(R Z189 u76 76)⟩,⟨(R Z1101 u30 30),(R Z4575 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1937,Z5447,Z1937,Z1937⟩,⟨(R Z2740 u61 61),Z6289,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z3880,(R Z7590 u28 28),(R u71 Z363 71)⟩,⟨Z1361,(R (R Z4809 u76 76) u117 117),Z1361,Z1361⟩,⟨(R Z2077 u120 120),(R Z5611 u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2958 121),Z6516,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z625,Z4197,Z625,Z625⟩,⟨(R (R Z1604 u87 87) u127 127),Z5000,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5830,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u126 Z3303 126),(R Z6738 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z830 1),(R Z4356 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1790 u43 43),(R Z5315 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2584,Z6060,Z2584,Z2584⟩,⟨Z3522,Z6881,Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3534,Z6888,(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z4376,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1808 107),(R (R Z5323 u90 90) u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2620,Z6084,Z2620,Z2620⟩⟩,⟨⟨Z194,Z3737,(R Z7205 u28 28),Z194⟩,⟨Z1108,Z4624,Z1108,Z1108⟩,⟨(R Z1949 u46 46),Z5457,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6358,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3885,(R Z7596 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1373,(R Z4818 u76 76),Z1373,Z1373⟩,⟨(R Z2082 u120 120),(R Z5628 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2963 121),Z6532,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z635,Z4224,Z635,Z635⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5017 u117 117),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2334,(R Z5848 u117 117),Z2334,Z2334⟩,⟨Z3321,Z6745,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,Z6923,(R u65 Z29 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4407 u117 117),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1847,(R Z5352 u90 90),Z1847,Z1847⟩,⟨Z2655,Z6136,Z2655,Z2655⟩⟩,⟨⟨Z270,Z3776,Z7338,Z270⟩,⟨(R u7 Z1135 7),Z4667,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1971,Z5492,Z1971,Z1971⟩,⟨(R u56 Z2829 56),Z6406,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3995 u76 76),Z7725,(R u65 Z430 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z4852 u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5670,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6576,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u80 Z680 80),(R Z4267 u90 90),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1651 80),(R (R Z5202 u90 90) u114 114),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u126 Z2393 126),Z5950,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3359,Z6797,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,Z7082,(R u65 Z62 65)⟩,⟨(R u20 Z982 20),Z4483,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u108 Z1864 108),(R (R Z5376 u90 90) u114 114),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u56 Z2672 56),Z6190,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z309 7),Z3826,Z7492,(R u7 Z309 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z4737 u76 76),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u7 Z1997 7),Z5534,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u56 Z2884 56),Z6444,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4026 u76 76) u114 114),(R Z7757 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨Z1496,Z4923,Z1496,Z1496⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5715,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6632,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4299 u90 90) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),(R Z5241 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R Z5990 u28 28),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3424,Z6837,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3672,(R Z7130 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1074 u117 117),(R Z4532 u114 114),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1919,Z5423,Z1919,Z1919⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6252,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z3863,Z7541,(R (R u71 Z333 71) u87 87)⟩,⟨(R u121 Z1277 121),(R (R Z4785 u76 76) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2041,(R Z5577 u117 117),Z2041,Z2041⟩,⟨(R u57 Z2947 57),(R Z6494 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),Z4083,Z7846,(R (R Z567 u16 16) u28 28)⟩,⟨(R u63 Z1566 63),Z4971,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u108 Z2280 108),(R Z5768 u114 114),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3209 126),Z6708,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u80 Z800 80),Z4338,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1751,Z5285,Z1751,Z1751⟩,⟨(R u57 Z2512 57),Z6030,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3454,Z6860,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3568,Z6892,(R u1 Z17 1)⟩,⟨(R u65 Z856 65),Z4383,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,(R Z5332 u90 90),Z1821,Z1821⟩,⟨Z2632,Z6102,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3752,(R Z7248 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,(R Z4635 u117 117),Z1115,Z1115⟩,⟨Z1953,Z5462,Z1953,Z1953⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6368,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z3915,(R Z7646 u28 28),(R u1 Z389 1)⟩,⟨Z1384,(R Z4828 u76 76),Z1384,Z1384⟩,⟨(R u57 Z2102 57),Z5636,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6542 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z649,(R Z4239 u117 117),Z649,Z649⟩,⟨(R u80 Z1635 80),Z5034,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2344,(R Z5864 u117 117),Z2344,Z2344⟩,⟨Z3326,Z6756,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3611,(R Z6961 u28 28),(R u65 Z33 65)⟩,⟨Z943,Z4416,Z943,Z943⟩,⟨Z1851,(R (R Z5357 u90 90) u114 114),Z1851,Z1851⟩,⟨Z2659,Z6152,Z2659,Z2659⟩⟩,⟨⟨Z290,Z3783,(R Z7357 u28 28),Z290⟩,⟨(R u7 Z1143 7),(R (R Z4679 u114 114) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1975,(R Z5504 u117 117),Z1975,Z1975⟩,⟨Z2838,Z6414,Z2838,Z2838⟩⟩,⟨⟨Z446,(R Z4002 u76 76),(R Z7736 u28 28),Z446⟩,⟨Z1461,(R (R Z4864 u76 76) u117 117),Z1461,Z1461⟩,⟨(R u108 Z2164 108),Z5685,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6592,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u80 Z689 80),(R Z4275 u90 90),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1663 1),Z5214,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2409 63),Z5958,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3376,Z6807,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,Z7089,(R u65 Z66 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z4494,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1876,(R (R Z5391 u90 90) u114 114),Z1876,Z1876⟩,⟨(R u56 Z2678 56),Z6200,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 Z315 7),Z3830,Z7503,(R u7 Z315 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z4743 u76 76),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u71 Z2013 71),Z5543,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u56 Z2899 56) u64 64),Z6450,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4035 u76 76) u117 117),(R Z7768 u28 28),Z493⟩,⟨(R u126 Z1530 126),(R Z4938 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2226 107),Z5730,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3197 126),Z6646,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4308 u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1706,(R Z5252 u114 114),Z1706,Z1706⟩,⟨(R u108 Z2485 108),Z6000,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3430,(R Z6841 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3689,(R Z7136 u28 28),(R u20 Z155 20)⟩,⟨Z1079,Z4558,Z1079,Z1079⟩,⟨(R Z1923 u117 117),(R Z5427 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2722,Z6264,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z338 7),Z3873,(R Z7568 u28 28),(R u7 Z338 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z4789 u76 76) u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2048,Z5596,Z2048,Z2048⟩,⟨(R u121 Z2951 121),Z6502,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z602,Z4103,Z602,Z602⟩,⟨Z1580,Z4981,Z1580,Z1580⟩,⟨Z2295,Z5781,Z2295,Z2295⟩,⟨(R u63 Z3230 63),(R Z6721 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z4343,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R Z1761 u114 114),Z5290,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u121 Z2547 121),Z6040,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3501,Z6867,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,Z6896,(R u65 Z21 65)⟩,⟨(R u20 Z877 20),Z4392,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1828,(R Z5338 u90 90),Z1828,Z1828⟩,⟨Z2643,Z6118,Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3758,(R Z7255 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,Z4644,Z1121,Z1121⟩,⟨Z1959,Z5471,Z1959,Z1959⟩,⟨(R u62 Z2790 62),Z6382,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z3974 u76 76),(R Z7688 u28 28),(R u1 Z405 1)⟩,⟨Z1390,(R Z4836 u76 76),Z1390,Z1390⟩,⟨(R u121 Z2119 121),Z5653,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,(R Z6552 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z657,Z4248,Z657,Z657⟩,⟨(R u80 Z1640 80),(R Z5045 u114 114),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u126 Z2377 126),Z5898,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3335,(R Z6769 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R Z6995 u28 28),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),Z4443,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z1855 108),(R Z5363 u90 90),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2663,Z6164,Z2663,Z2663⟩⟩,⟨⟨Z294,Z3789,Z7375,Z294⟩,⟨(R u7 Z1149 7),(R Z4695 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1984 7),(R Z5517 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6424,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z456,(R Z4010 u76 76),(R Z7743 u28 28),Z456⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z4879 u76 76) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2175 108),(R (R Z5694 u114 114) u117 117),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6604,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u80 Z693 80),(R Z4287 u90 90),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u1 Z1675 1),Z5220,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u107 Z2428 107),Z5974,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3385,Z6813,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R Z7097 u28 28),(R u65 Z70 65)⟩,⟨Z1044,Z4506,Z1044,Z1044⟩,⟨Z1893,(R (R Z5399 u90 90) u117 117),Z1893,Z1893⟩,⟨(R u20 Z2682 20),Z6216,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z319 71),Z3835,Z7517,(R u71 Z319 71)⟩,⟨(R u57 Z1239 57),(R Z4749 u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2021 71),(R Z5560 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2933 57),Z6460,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4059 u90 90),Z7806,(R Z515 u43 43)⟩,⟨(R u126 Z1542 126),(R (R Z4946 u90 90) u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u107 Z2241 107),(R (R Z5739 u114 114) u117 117),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3201 126),Z6664,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4319,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1724,(R Z5262 u114 114),Z1724,Z1724⟩,⟨(R u108 Z2491 108),Z6008,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3441,(R Z6846 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3707,Z7149,(R u20 Z161 20)⟩,⟨Z1095,(R Z4567 u114 114),Z1095,Z1095⟩,⟨Z1928,Z5436,Z1928,Z1928⟩,⟨Z2732,Z6276,Z2732,Z2732⟩⟩,⟨⟨(R Z360 u16 16),Z3877,Z7586,(R Z360 u16 16)⟩,⟨Z1341,(R (R Z4797 u76 76) u90 90),Z1341,Z1341⟩,⟨Z2067,(R Z5604 u117 117),Z2067,Z2067⟩,⟨(R u121 Z2955 121),Z6510,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z620,(R Z4191 u90 90),Z620,Z620⟩,⟨(R Z1600 u87 87),Z4992,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2313,(R (R Z5824 u114 114) u117 117),Z2313,Z2313⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6734,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4350,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R (R Z5299 u114 114) u117 117),Z1765,Z1765⟩,⟨Z2579,Z6052,Z2579,Z2579⟩,⟨Z3512,Z6875,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R Z6907 u28 28),(R u65 Z25 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4402,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1837,(R Z5345 u90 90),Z1837,Z1837⟩,⟨Z2647,Z6128,Z2647,Z2647⟩⟩,⟨⟨Z264,Z3762,Z7308,Z264⟩,⟨Z1126,(R Z4658 u117 117),Z1126,Z1126⟩,⟨Z1963,(R Z5484 u117 117),Z1963,Z1963⟩,⟨Z2825,Z6398,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3986 u76 76) u90 90),(R Z7696 u28 28),(R u65 Z422 65)⟩,⟨Z1427,(R (R Z4843 u76 76) u114 114),Z1427,Z1427⟩,⟨(R u121 Z2126 121),Z5661,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6564 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4259 u90 90),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u80 Z1644 80),(R Z5196 u90 90),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u126 Z2386 126),Z5926,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3351,Z6777,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,Z7026,(R u1 Z41 1)⟩,⟨(R u20 Z974 20),Z4472,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1860,(R (R Z5369 u90 90) u117 117),Z1860,Z1860⟩,⟨(R u56 Z2667 56),Z6180,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z298,Z3806,Z7391,Z298⟩,⟨(R u20 Z1194 20),Z4704,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u7 Z1992 7),(R Z5526 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6432,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z473,(R Z4019 u76 76),(R Z7749 u28 28),Z473⟩,⟨Z1485,(R (R (R Z4890 u76 76) u114 114) u117 117),Z1485,Z1485⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5703 u117 117),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3115,Z6620,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z719 7),(R Z4294 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R Z5231 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2440 107),Z5982,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3395,Z6827,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3666,Z7105,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,Z4523,Z1054,Z1054⟩,⟨Z1899,(R Z5410 u90 90),Z1899,Z1899⟩,⟨(R u20 Z2686 20),Z6240,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z326 71),Z3859,(R Z7523 u28 28),(R u71 Z326 71)⟩,⟨(R u57 Z1253 57),(R Z4776 u76 76),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2030,(R Z5566 u114 114),Z2030,Z2030⟩,⟨(R u57 Z2940 57),Z6476,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u107 Z535 107),Z4071,Z7817,(R u107 Z535 107)⟩,⟨(R u63 Z1557 63),Z4958,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5761,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3205 126),Z6682,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 Z788 80),Z4328,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1734,Z5270,Z1734,Z1734⟩,⟨(R u108 (R u80 Z2499 80) 108),Z6022,(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,⟨Z3447,Z6854,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3713,Z7156,(R Z190 u84 84)⟩,⟨(R Z1102 u30 30),Z4582,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1945 u46 46),(R Z5448 u114 114),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2741 u61 61),Z6292,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z3881,(R Z7591 u28 28),(R u71 Z364 71)⟩,⟨(R Z1363 u28 28),(R Z4811 u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2078,(R Z5613 u117 117),Z2078,Z2078⟩,⟨(R u121 Z2959 121),Z6524,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z628,Z4199,Z628,Z628⟩,⟨(R (R Z1605 u87 87) u127 127),Z5002,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5833 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u126 Z3306 126),Z6739,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4362,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1791 u43 43),(R Z5319 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2585,(R Z6064 u28 28),Z2585,Z2585⟩,⟨Z3524,Z6883,Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38704 ok38704)
