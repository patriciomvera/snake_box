import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s38841 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506485) (lf 1130534361105285182) (lf 90117)) (node (lf 88859811120685952352403462) (lf 102260219002891) (lf 882806693175001126) (lf 88859811120685952352403462)) (node (lf 128107132035269) (lf 126457528238156) (lf 128107132035269) (lf 128107132035269)) (node (lf 8121032807) (lf 9150566955237920948296) (lf 8121032807) (lf 8121032807))) (node (node (lf 900799099506311300) (lf 3473761) (lf 7969759126551875895304) (lf 900799099506311300)) (node (lf 11879702695) (lf 1144037459110920203) (lf 8560226107782356140102) (lf 11879702695)) (node (lf 8707854107422429315212) (lf 8265123224305089069100) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944145) (lf 9372063002007264231514) (lf 7449944145) (lf 7449944145))) (node (node (lf 1812111379) (lf 9328558104) (lf 7969885229540465754124) (lf 1812111379)) (node (lf 9224227824150619963546) (lf 1144024264971190296) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288921) (lf 1053965465221333044) (lf 6510288921) (lf 6510288921)) (node (lf 9445854497302812360920) (lf 1103492968776024076) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1279038238836817932) (lf 15436144742) (lf 6494019608349008805910) (lf 1279038238836817932)) (node (lf 42336097181701) (lf 11543412780) (lf 42336097181701) (lf 42336097181701)) (node (lf 17248821465) (lf 1144040757645852726) (lf 17248821465) (lf 17248821465)) (node (lf 3260681) (lf 1103478676869480486) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3522881) (lf 1130534361642156102) (lf 1335431)) (node (lf 129204227498147) (lf 105562445086784) (lf 855785096081817648) (lf 129204227498147)) (node (lf 50032947060803) (lf 139652607492186) (lf 50032947060803) (lf 50032947060803)) (node (lf 1925227) (lf 1008918473160163404) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 3441003) (lf 7674737322161552801800) (lf 81000834017446539126980612)) (node (lf 106114751766673) (lf 1035913683047514136) (lf 106114751766673) (lf 106114751766673)) (node (lf 1695943) (lf 5637586996) (lf 1695943) (lf 1695943)) (node (lf 679987) (lf 137999850315814) (lf 679987) (lf 679987))) (node (node (lf 29139004497941) (lf 125353654517784) (lf 6494001592850987663380) (lf 29139004497941)) (node (lf 96111964126363120197550110) (lf 1035947767908483096) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16644833497) (lf 981886979388424246) (lf 16644833497) (lf 16644833497)) (node (lf 2105565) (lf 1103496267847827476) (lf 2105565) (lf 2105565))) (node (node (lf 2080595991) (lf 981879282806915083) (lf 7453367393773962166294) (lf 2080595991)) (node (lf 8412634141899923931268) (lf 15301640244) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 8634058113476532584506) (lf 1876069) (lf 1876069)) (node (lf 3227925) (lf 1130534359494672422) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 5460866824533992112136) (lf 4630618117)) (node (lf 1351106279510458380) (lf 1026932871938015243) (lf 1044939579503476798) (lf 1351106279510458380)) (node (lf 8043708269824413548682) (lf 94561624293420) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224444023324234498218) (lf 9371999943915899535436) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 647199) (lf 3424633) (lf 7305577262904345001996) (lf 647199)) (node (lf 12550824083) (lf 17046683672) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 1116998268757737524) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 1130500272620437512) (lf 1728691) (lf 1728691))) (node (node (lf 3691192343) (lf 981870486713761803) (lf 909828289731313684) (lf 3691192343)) (node (lf 12953575609) (lf 125354795368476) (lf 12953575609) (lf 12953575609)) (node (lf 120410684874907) (lf 1008916274136809526) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249067255) (lf 1130534358420930582) (lf 17249067255) (lf 17249067255))) (node (node (lf 3422904355) (lf 5637570571) (lf 7305649328194964455450) (lf 3422904355)) (node (lf 44535120453701) (lf 17046683702) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029942616163) (lf 1116998268757901376) (lf 61029942616163) (lf 61029942616163)) (node (lf 3440925) (lf 1103489672657010736) (lf 3440925) (lf 3440925)))) (node (node (node (lf 319495) (lf 3539285) (lf 828744803935240200) (lf 319495)) (node (lf 8707655931444491223180) (lf 139646433132555) (lf 1071971072872398928) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 864785692092792876) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 1053968763756265556) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957261) (lf 3408255) (lf 6272586616372495335436) (lf 5435957261)) (node (lf 1531963) (lf 139646432870424) (lf 1531963) (lf 1531963)) (node (lf 48933972254741) (lf 1144026463994478644) (lf 48933972254741) (lf 48933972254741)) (node (lf 974951) (lf 1103512759717183496) (lf 974951) (lf 974951))) (node (node (lf 50031738740763) (lf 12886007872) (lf 7969930269934786052116) (lf 50031738740763)) (node (lf 6644359235) (lf 1116978477548355612) (lf 6644359235) (lf 6644359235)) (node (lf 17047486670) (lf 136347495596086) (lf 17047486670) (lf 17047486670)) (node (lf 3162371) (lf 1130500274499485732) (lf 3162371) (lf 3162371))) (node (node (lf 55528894275589) (lf 112155286749195) (lf 828753601907441700) (lf 55528894275589)) (node (lf 57730333810761) (lf 125357211287616) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407277777063) (lf 918844280784126024) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244331) (lf 134703731900490) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286731) (lf 3359035) (lf 1103500669115629636) (lf 286731)) (node (lf 126455045701766) (lf 981886982677020730) (lf 972878685722574886) (lf 126455045701766)) (node (lf 128106595131529) (lf 14630469716) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121032777) (lf 8634085142770878251080) (lf 8121032777) (lf 8121032777))) (node (node (lf 106507) (lf 3375461) (lf 891813890416492552) (lf 106507)) (node (lf 12819226795) (lf 1053967666459263076) (lf 8560262142076933308496) (lf 12819226795)) (node (lf 5436465223) (lf 9371927868729675431980) (lf 5436465223) (lf 5436465223)) (node (lf 202317522337872) (lf 9372063005305799114848) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 10403094675) (lf 102263909990424) (lf 6272568606372032331796) (lf 10403094675)) (node (lf 12685107357) (lf 1035940071326973976) (lf 12685107357) (lf 12685107357)) (node (lf 53332287332425) (lf 1117018059967332404) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445854496202495295672) (lf 1103509461450686476) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 156132597465100) (lf 15704612970) (lf 7305703369191469744150) (lf 156132597465100)) (node (lf 97926090784102505085681668) (lf 126455380754476) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778806339) (lf 8043645209526441345082) (lf 6778806339) (lf 6778806339)) (node (lf 3195149) (lf 138001058676774) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3227973) (lf 1130522267282505802) (lf 1597579)) (node (lf 129205167022243) (lf 1026926274868150283) (lf 972878686393663536) (lf 129205167022243)) (node (lf 99740291179273090748661770) (lf 136354475212896) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098538) (lf 1144026463994544204) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 95118293049477) (lf 3309935) (lf 7969930263337716285448) (lf 95118293049477)) (node (lf 864788446912544912) (lf 442392) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436465225) (lf 126450682740788) (lf 5436465225) (lf 5436465225)) (node (lf 2007267) (lf 1103458883646619656) (lf 2007267) (lf 2007267))) (node (node (lf 83417800140907063963435012) (lf 10469212171) (lf 6494019607249497178132) (lf 83417800140907063963435012)) (node (lf 140200551866543) (lf 1053965465221333016) (lf 140200551866543) (lf 140200551866543)) (node (lf 1794139) (lf 1144016568389681206) (lf 1794139) (lf 1794139)) (node (lf 2007229) (lf 1103512760522489876) (lf 2007229) (lf 2007229))) (node (node (lf 15100780689) (lf 1053936877918584843) (lf 7453376400973216923670) (lf 15100780689)) (node (lf 1630279) (lf 17046683700) (lf 1630279) (lf 1630279)) (node (lf 13134604253569890156580) (lf 9371999934020294885434) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3211543) (lf 138001058709546) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 7231754255613330292744) (lf 10000343173)) (node (lf 97318390292621) (lf 1117004867103031372) (lf 936856486981271620) (lf 97318390292621)) (node (lf 8634058124478159274122) (lf 981879282806980652) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726117) (lf 1035947767908483156) (lf 15906726117) (lf 15906726117))) (node (node (lf 1187975) (lf 3539321) (lf 8559955859918876213260) (lf 1187975)) (node (lf 1387172460461703188) (lf 981879282806915096) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 941365585509941392) (lf 981894675969933364) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958549) (lf 1103489669972656136) (lf 958549) (lf 958549))) (node (node (lf 10134634630) (lf 1053928081825431563) (lf 1071957876316946452) (lf 10134634630)) (node (lf 106115557171377) (lf 774704901304713244) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832853149) (lf 1144024264971190326) (lf 14832853149) (lf 14832853149)) (node (lf 17249067199) (lf 1130507970409906202) (lf 17249067199) (lf 17249067199))) (node (node (lf 12013838499) (lf 119856096297012) (lf 7305676349792728727578) (lf 12013838499)) (node (lf 48933703852103) (lf 119859250413626) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029808365639) (lf 8486484164185122619456) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178789) (lf 1103492971191943216) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1368199) (lf 3490135) (lf 7969669054559328321544) (lf 1368199)) (node (lf 1433647) (lf 1035947770391609434) (lf 7674737351848366751806) (lf 1433647)) (node (lf 121509793849485) (lf 8265042159511796252716) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203773485287) (lf 1144050653250650196) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 9731940489) (lf 3539327) (lf 828753600296828940) (lf 9731940489)) (node (lf 1414164371814629418) (lf 123151745204248) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12544308436063486509076) (lf 126450682986548) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16712130791) (lf 1130485979237498892) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590957989897410068490) (lf 13422911560) (lf 7453178242589612261398) (lf 85232590957989897410068490)) (node (lf 15235326147) (lf 9150503880653881835548) (lf 15235326147) (lf 15235326147)) (node (lf 23623114840) (lf 1035947767908483126) (lf 23623114840) (lf 23623114840)) (node (lf 3252619) (lf 1103490771363348516) (lf 3252619) (lf 3252619))) (node (node (lf 125905692565637) (lf 119852807667723) (lf 7969786163542802956324) (lf 125905692565637)) (node (lf 99135754527527676485877828) (lf 139650862661696) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 135805726941383) (lf 8633995070778330677320) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440941) (lf 118759604789336) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 1130534361507938372) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 1053944574500093959) (lf 7969885243834116915238) (lf 58827831877675)) (node (lf 128107668906121) (lf 15704342612) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835915977) (lf 8634103157169387765832) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1155211) (lf 3506533) (lf 1071957875511640072) (lf 1155211)) (node (lf 16040583343) (lf 1144040758518464614) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 9371981911925203976236) (lf 7449731143) (lf 7449731143)) (node (lf 974965) (lf 9371999957110039068772) (lf 974965) (lf 974965))) (node (node (lf 12013723795) (lf 112155286503435) (lf 6125012668180596998164) (lf 12013723795)) (node (lf 1564735) (lf 123151745450008) (lf 1564735) (lf 1564735)) (node (lf 48933972287513) (lf 1144040757645852724) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056379) (lf 1130494775867523092) (lf 2056379) (lf 2056379))) (node (node (lf 86322065875085) (lf 17046757502) (lf 882806692101259286) (lf 86322065875085)) (node (lf 125907571876035) (lf 442420) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789635) (lf 918836584202731578) (lf 15369789635) (lf 15369789635)) (node (lf 3162383) (lf 1130512369261789222) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 1103509466014089296) (lf 7158066364012550996100)) (node (lf 8633913990596238000266) (lf 109960223162440) (lf 7674737344151785357360) (lf 8633913990596238000266)) (node (lf 129206509478091) (lf 136354743648356) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407546245323) (lf 9371927886321861476428) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 6346382602072256233604) (lf 3482023) (lf 5682263784414951669772) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 13690830872) (lf 3691421747) (lf 3691421747)) (node (lf 6510223437) (lf 981886979388424244) (lf 6510223437) (lf 6510223437)) (node (lf 2023651) (lf 1130485978969063432) (lf 2023651) (lf 2023651))) (node (node (lf 85771907383428) (lf 85771235524636) (lf 7010555462912068419604) (lf 85771907383428)) (node (lf 139650863194286) (lf 1144040757645852696) (lf 139650863194286) (lf 139650863194286)) (node (lf 190221619118106) (lf 1008911876090232886) (lf 190221619118106) (lf 190221619118106)) (node (lf 9445858999802391134396) (lf 134702523662358) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 15033663632) (lf 9328574516) (lf 8781541974282720559126) (lf 15033663632)) (node (lf 127007083520195) (lf 13690830902) (lf 127007083520195) (lf 127007083520195)) (node (lf 130307766132933) (lf 918839882737614912) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408153) (lf 1130514568553513002) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074117765) (lf 3211601) (lf 7969624018563054534664) (lf 11074117765)) (node (lf 103915728511141) (lf 123154362794068) (lf 936857586492899398) (lf 103915728511141)) (node (lf 42336231399437) (lf 1116987273641361452) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 1026943867054456916) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695883) (lf 3391869) (lf 6493929530858903093260) (lf 1695883)) (node (lf 11437512784544503578662) (lf 109955995041816) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728595) (lf 1117002666804314164) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1103492968507588616) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346069) (lf 11543863340) (lf 8560145015501272629268) (lf 48929945346069)) (node (lf 141300197695665) (lf 900805692213329948) (lf 141300197695665) (lf 141300197695665)) (node (lf 1008927827197264028) (lf 1035940071326974006) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 9445881521099734106302) (lf 1130514567479771162) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15235080355) (lf 136347495333895) (lf 7305703371390492999706) (lf 15235080355)) (node (lf 48933166964745) (lf 128655343566906) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029808136231) (lf 9150593972437638709312) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162407) (lf 1103500667773452336) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133852274697) (lf 3440987) (lf 6272631650169745866760) (lf 40133852274697)) (node (lf 7449485359) (lf 1144034160575987723) (lf 7674737355146901635140) (lf 7449485359)) (node (lf 114912724033677) (lf 8633995055385167888428) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773485231) (lf 9150593986731289870426) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1187977) (lf 85771235328024) (lf 7305703363693911605260) (lf 1187977)) (node (lf 105016045559963) (lf 1035930175722176536) (lf 105016045559963) (lf 105016045559963)) (node (lf 12618104419557378146326) (lf 1008926169741606964) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 13872496543863466164312) (lf 1130494775330652172) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 120409073868947) (lf 688139) (lf 828752501456273430) (lf 120409073868947)) (node (lf 14161633475) (lf 1116978477548601372) (lf 14161633475) (lf 14161633475)) (node (lf 1843421) (lf 1035951066443415606) (lf 1843421) (lf 1843421)) (node (lf 3350935) (lf 1103496268921569316) (lf 3350935) (lf 3350935))) (node (node (lf 125355399856260) (lf 123154631229494) (lf 1044936279626416164) (lf 125355399856260)) (node (lf 110514274869385) (lf 125357748158536) (lf 110514274869385) (lf 110514274869385)) (node (lf 8781695141208057757862) (lf 1008916274136907848) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178801) (lf 138004682702958) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 1130517868967493702) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 1144016568389681163) (lf 8560262118987189125158) (lf 90068884532267569981440010)) (node (lf 8560262138234951729288) (lf 125358956118106) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108541542600) (lf 9371981927318366765128) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1155085) (lf 3309929) (lf 7453367386077380771848) (lf 1155085)) (node (lf 4362477613) (lf 85765531074584) (lf 4362477613) (lf 4362477613)) (node (lf 16040730831) (lf 102258474139700) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 9372063008604333998182) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 119852807421963) (lf 828752501322055700) (lf 7748434236364146507923)) (node (lf 69823350956063) (lf 136347495596056) (lf 69823350956063) (lf 69823350956063)) (node (lf 66526963769369) (lf 864793387331960886) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056413) (lf 138001058529300) (lf 2056413) (lf 2056413))) (node (node (lf 12684861589) (lf 864785690750451723) (lf 1044936278686892054) (lf 12684861589)) (node (lf 125907571875973) (lf 13690830900) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007331) (lf 9371864826031473524794) (lf 15504007331) (lf 15504007331)) (node (lf 3293455) (lf 1130517866820010022) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483101701) (lf 3408201) (lf 1103512765085892696) (lf 2483101701)) (node (lf 26941055131661) (lf 1117002667811340360) (lf 8781623053369664536624) (lf 26941055131661)) (node (lf 120410416439491) (lf 139653412798566) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411962027) (lf 8634112166567665778764) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7527046286980775231620) (lf 3424627) (lf 6493920523659648335884) (lf 7527046286980775231620)) (node (lf 3959873587) (lf 15301640216) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573325) (lf 105558753935412) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056403) (lf 1103473177297993736) (lf 2056403) (lf 2056403))) (node (node (lf 10470203524) (lf 918820090991050763) (lf 8560081965106489327636) (lf 10470203524)) (node (lf 21475369022) (lf 112160655638556) (lf 21475369022) (lf 21475369022)) (node (lf 14832853195) (lf 1144019866924613686) (lf 14832853195) (lf 14832853195)) (node (lf 1720444884563640382) (lf 1130514567211335702) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1335331) (lf 109955995041803) (lf 8560226081394077073430) (lf 1335331)) (node (lf 1035937878814244998) (lf 15301640246) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9003056068993060733092) (lf 981890277923520576) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195163) (lf 1130534359763107882) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 7305577260705321746440) (lf 13221798021)) (node (lf 103915460010125) (lf 128649974677515) (lf 936859785516154954) (lf 103915460010125)) (node (lf 1495237412451287052) (lf 1008900880973873196) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7449960551) (lf 1144037459110920276) (lf 7449960551) (lf 7449960551))) (node (node (lf 927837190414745734) (lf 3506557) (lf 7453160222693544607756) (lf 927837190414745734)) (node (lf 16644571321) (lf 125351036878872) (lf 16644571321) (lf 16644571321)) (node (lf 14698569923) (lf 1008918473160097844) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 1103500665089097736) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261056275853262856) (lf 1105974) (lf 7674737328758622568468) (lf 1261056275853262856)) (node (lf 1597507) (lf 1116978477548339228) (lf 1597507) (lf 1597507)) (node (lf 17114554575) (lf 119852807913526) (lf 17114554575) (lf 17114554575)) (node (lf 17249018081) (lf 1130494776941264932) (lf 17249018081) (lf 17249018081))) (node (node (lf 1351717) (lf 102258474139659) (lf 7674701303260138422298) (lf 1351717)) (node (lf 44535120437257) (lf 112163071557696) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608643271) (lf 9371981922920320254016) (lf 128108608643271) (lf 128108608643271)) (node (lf 3309863) (lf 1130534360165761072) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205143286557491204) (lf 3318163) (lf 828753600028393480) (lf 9740205143286557491204)) (node (lf 4228243495) (lf 1053965465221333003) (lf 8560226106682844512324) (lf 4228243495)) (node (lf 8707854109071898132676) (lf 1008900880974118956) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1076488969238724782) (lf 9150621008329054142554) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1712273) (lf 1138712) (lf 972878683977744396) (lf 1712273)) (node (lf 105015911211163) (lf 981894675969933336) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901717) (lf 1117012562409111604) (lf 8120901717) (lf 8120901717)) (node (lf 141303956300009) (lf 134702523580428) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8043618171440365453450) (lf 15033491552) (lf 828753600967917590) (lf 8043618171440365453450)) (node (lf 55530505150531) (lf 11543167020) (lf 55530505150531) (lf 55530505150531)) (node (lf 1843409) (lf 1035953265466703926) (lf 1843409) (lf 1843409)) (node (lf 3383707) (lf 1103512761596231716) (lf 3383707) (lf 3383707))) (node (node (lf 10846928735012479320070) (lf 864793387331960843) (lf 828755801064947750) (lf 10846928735012479320070)) (node (lf 128107668906183) (lf 13690896460) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 1117002666804412488) (lf 1908841) (lf 1908841)) (node (lf 3375413) (lf 1130517868430622782) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 1103490773510832196) (lf 155653)) (node (lf 127005338427555) (lf 102263910203450) (lf 891813892429758502) (lf 127005338427555)) (node (lf 114912455598217) (lf 128656551526476) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274569) (lf 9371927884122838220872) (lf 7047274569) (lf 7047274569))) (node (node (lf 109960357789828) (lf 3490145) (lf 828759097586614280) (lf 109960357789828)) (node (lf 12819243183) (lf 1144037459983581280) (lf 8781587036667273412678) (lf 12819243183)) (node (lf 8707854109071898083468) (lf 8486484153190006341676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449944113) (lf 9150612004428334268512) (lf 7449944113) (lf 7449944113))) (node (node (lf 3422724115) (lf 9060139032) (lf 8560181039900245147660) (lf 3422724115)) (node (lf 9224218816401005428890) (lf 112155823800344) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8120901705) (lf 1117015860944044084) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302812360888) (lf 1130514566540247052) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 156132597514260) (lf 15435874315) (lf 7305676347593705472022) (lf 156132597514260)) (node (lf 55531042054213) (lf 119858310889516) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 1117021358502264886) (lf 1859683) (lf 1859683)) (node (lf 3293449) (lf 1130500274633703462) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3547567) (lf 936859781019861066) (lf 1597575)) (node (lf 129205167038635) (lf 981890277923356683) (lf 882806693846089776) (lf 129205167038635)) (node (lf 58829979623499) (lf 125359358771296) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076801099) (lf 1035940071327039564) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 95118293082253) (lf 3457387) (lf 7969885227341442498568) (lf 95118293082253)) (node (lf 864788446912544912) (lf 1116978477548142616) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714439) (lf 119852807667764) (lf 16040714439) (lf 16040714439)) (node (lf 13651122103079349665842) (lf 138000118751274) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 46731190542357) (lf 136348502523928) (lf 828753600833699860) (lf 46731190542357)) (node (lf 106115691405487) (lf 1053962166686400536) (lf 106115691405487) (lf 106115691405487)) (node (lf 16644776136) (lf 1035930175722176566) (lf 16644776136) (lf 16644776136)) (node (lf 2105533) (lf 1130517865612050452) (lf 2105533) (lf 2105533))) (node (node (lf 4228112411) (lf 1008900880973791243) (lf 7674728322658879438870) (lf 4228112411)) (node (lf 1026930679425286276) (lf 15435874356) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731139018789) (lf 9371927876426256826426) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277077) (lf 1103478677137915946) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3293515) (lf 6051162634893771505672) (lf 4630683653)) (node (lf 1351104630041640972) (lf 1026932874555457612) (lf 1071961177267748926) (lf 1351104630041640972)) (node (lf 8634004080183119200394) (lf 837764092583641132) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234301610) (lf 9372062994310682837068) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 647215) (lf 3449251) (lf 7453151215494289850380) (lf 647215)) (node (lf 102266595197074) (lf 94561490010136) (lf 102266595197074) (lf 102266595197074)) (node (lf 123709085524113) (lf 1144019866924613684) (lf 123709085524113) (lf 123709085524113)) (node (lf 9224480056518695862450) (lf 134702523547656) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3691175955) (lf 1008892084880637963) (lf 936849887495585812) (lf 3691175955)) (node (lf 12953575601) (lf 126454307012636) (lf 12953575601) (lf 12953575601)) (node (lf 9224362949183415074970) (lf 1026930672914726966) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141304358953151) (lf 1130494776270176282) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 6644129827) (lf 9328820276) (lf 6272640667264605274138) (lf 6644129827)) (node (lf 48933166964805) (lf 105565599039546) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029942616135) (lf 1144019866924777536) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473693) (lf 1103490772168654896) (lf 3473693) (lf 3473693)))) (node (node (node (lf 581639) (lf 3359063) (lf 7231799291609604079624) (lf 581639)) (node (lf 8707709976289488486540) (lf 1008926169741606923) (lf 1044953873154637912) (lf 8707709976289488486540)) (node (lf 121509793849541) (lf 9150449846254446313516) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826438324327) (lf 1144040757645852756) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473609) (lf 3441023) (lf 7305604284502109274124) (lf 3288473609)) (node (lf 34638576115739) (lf 105557411676184) (lf 34638576115739) (lf 34638576115739)) (node (lf 12544308436063486623812) (lf 119852807913524) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986798647) (lf 1130534357481406472) (lf 7986798647) (lf 7986798647))) (node (node (lf 85231410240267290920763402) (lf 12885426187) (lf 8560262109091584475156) (lf 85231410240267290920763402)) (node (lf 13356277955) (lf 9150422815860589019164) (lf 13356277955) (lf 13356277955)) (node (lf 17047437518) (lf 139646433132598) (lf 17047437518) (lf 17047437518)) (node (lf 3187075) (lf 134702523777060) (lf 3187075) (lf 3187075))) (node (node (lf 10773132750418740527108) (lf 5637586955) (lf 7305676355290286866468) (lf 10773132750418740527108)) (node (lf 48933703852041) (lf 126456722931776) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805324288199) (lf 8265060189303468556360) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309867) (lf 138002266783818) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286739) (lf 3391803) (lf 1130522266879852612) (lf 286739)) (node (lf 126455515504774) (lf 1008908580441292858) (lf 1044936279760633894) (lf 126455515504774)) (node (lf 128107668971721) (lf 15033172052) (lf 128107668971721) (lf 128107668971721)) (node (lf 13282196222757368004680) (lf 9150593976835685220424) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 221195) (lf 3391845) (lf 936849886690279432) (lf 221195)) (node (lf 16040452267) (lf 1144039658134208523) (lf 8781623070961850581072) (lf 16040452267)) (node (lf 7449747535) (lf 8634085127377715462188) (lf 7449747535) (lf 7449747535)) (node (lf 202317522337840) (lf 9150621013826612281444) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 12013707411) (lf 105557411430411) (lf 6493929535256949604372) (lf 12013707411)) (node (lf 12953559213) (lf 1117004865827602456) (lf 12953559213) (lf 12953559213)) (node (lf 66526963769429) (lf 1144039658134208564) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089211) (lf 1103512759985618956) (lf 2089211) (lf 2089211))) (node (node (lf 10537361557) (lf 16644104312) (lf 7674638250666331865110) (lf 10537361557)) (node (lf 97926681079912863791333380) (lf 128654404042796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 8633941019886220738618) (lf 7181492323) (lf 7181492323)) (node (lf 3244301) (lf 1130507971215212582) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3260741) (lf 1103509465611436106) (lf 1335443)) (node (lf 6862972516324592599178) (lf 1026926277485690944) (lf 1044936280431722544) (lf 6862972516324592599178)) (node (lf 99740291233317385855918090) (lf 139653010145376) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1630363545428901930) (lf 8412697194487219961932) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112710479093893) (lf 3375473) (lf 8560226073697495678984) (lf 112710479093893)) (node (lf 105564995960976) (lf 12482723864) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510223439) (lf 128649974431796) (lf 6510223439) (lf 6510223439)) (node (lf 2007251) (lf 1130480481410842632) (lf 2007251) (lf 2007251))) (node (node (lf 83418980732527781374738436) (lf 10470121500) (lf 828755799856988180) (lf 83418980732527781374738436)) (node (lf 105565935583406) (lf 1117015860944044056) (lf 105565935583406) (lf 105565935583406)) (node (lf 50033349713947) (lf 918839882200645686) (lf 50033349713947) (lf 50033349713947)) (node (lf 1941725) (lf 1130534358286712852) (lf 1941725) (lf 1941725))) (node (node (lf 15101075613) (lf 1116987274916986924) (lf 7674737329858134196246) (lf 15101075613)) (node (lf 6912811079) (lf 12482723894) (lf 6912811079) (lf 6912811079)) (node (lf 13134604255219358924836) (lf 9372062984415078187066) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3227927) (lf 1130507971483648042) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 7305541231908302716936) (lf 11074084997)) (node (lf 95119232770189) (lf 1144026463994478603) (lf 972885284000301124) (lf 95119232770189)) (node (lf 1679437) (lf 1008900880973856812) (lf 1679437) (lf 1679437)) (node (lf 15906726093) (lf 1053962166686400596) (lf 15906726093) (lf 15906726093))) (node (node (lf 1433745) (lf 3187075) (lf 8781316788803793485836) (lf 1433745)) (node (lf 11363716796102272647188) (lf 1116987273641295896) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1008921229322190992) (lf 1008916274136809524) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958517) (lf 1130511267736879112) (lf 958517) (lf 958517))) (node (node (lf 1237126) (lf 1116978478823964700) (lf 7305766418486741418004) (lf 1237126)) (node (lf 12953559225) (lf 774704903452196892) (lf 12953559225) (lf 12953559225)) (node (lf 15101305037) (lf 112155823800374) (lf 15101305037) (lf 15101305037)) (node (lf 17114783983) (lf 1130511268944838682) (lf 17114783983) (lf 17114783983))) (node (node (lf 15235063971) (lf 123154362794036) (lf 7453250302382673575962) (lf 15235063971)) (node (lf 57729796874311) (lf 123157785346106) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029808365607) (lf 8634058116775067467840) (lf 61029808365607) (lf 61029808365607)) (node (lf 3195173) (lf 1130514568956166192) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1630343) (lf 3277145) (lf 8559964864919107715080) (lf 1630343)) (node (lf 3288719403) (lf 1053962166686400523) (lf 7969885257028256448574) (lf 3288719403)) (node (lf 130305886871693) (lf 8633977040986658373676) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407411994831) (lf 8412724223781565628506) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1187981) (lf 1105931) (lf 7453232280287582666764) (lf 1187981)) (node (lf 1414164371814629402) (lf 126450682740760) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 5973270551) (lf 128649974677556) (lf 5973270551) (lf 5973270551)) (node (lf 17114783975) (lf 1130488178260787212) (lf 17114783975) (lf 17114783975))) (node (node (lf 102814874558611) (lf 13690830859) (lf 7969687076654419230742) (lf 102814874558611)) (node (lf 13624729795) (lf 981870486714220572) (lf 13624729795) (lf 13624729795)) (node (lf 23623114832) (lf 1053962166686400566) (lf 23623114832) (lf 23623114832)) (node (lf 3260675) (lf 1130512369127571492) (lf 3260675) (lf 3260675))) (node (node (lf 94569074278532) (lf 119856096297014) (lf 882806693040783396) (lf 94569074278532)) (node (lf 114912455614661) (lf 112163608428616) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143297191) (lf 9150503904843137646664) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457325) (lf 134704671424600) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 1103492972668338246) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 1053944574500093963) (lf 8560181054193896308774) (lf 90067113590792198824411146)) (node (lf 8560262142083443769540) (lf 16643981396) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835899593) (lf 9150611991234194735176) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1269899) (lf 3539301) (lf 7305766411889671651336) (lf 1269899)) (node (lf 8781505959783715651750) (lf 1117021359777448042) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448523) (lf 9150638997438796218412) (lf 14027448523) (lf 14027448523)) (node (lf 958563) (lf 9372063007504822370404) (lf 958563) (lf 958563))) (node (node (lf 14161207443) (lf 9060384792) (lf 828747003763834900) (lf 14161207443)) (node (lf 35738356244535) (lf 125351037141016) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526426865689) (lf 1117021358502264884) (lf 66526426865689) (lf 66526426865689)) (node (lf 3113076) (lf 1130496974890811412) (lf 3113076) (lf 3113076))) (node (node (lf 103914386186381) (lf 94561490010123) (lf 891813891356016662) (lf 103914386186381)) (node (lf 125907840311491) (lf 12482723892) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 8486421110491804434490) (lf 15369789603) (lf 15369789603)) (node (lf 3211535) (lf 1103492970520854566) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3227975) (lf 1103512764549021776) (lf 1089541)) (node (lf 8633913991695749628042) (lf 1008916276754251848) (lf 7969885249331675054128) (lf 8633913991695749628042)) (node (lf 120410282221763) (lf 139653278580836) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407546245291) (lf 9150593979034708475980) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 7526974222789667537028) (lf 3539313) (lf 6051198665889813790732) (lf 7526974222789667537028)) (node (lf 3959857203) (lf 688152) (lf 3959857203) (lf 3959857203)) (node (lf 6510223433) (lf 1116994970222805044) (lf 6510223433) (lf 6510223433)) (node (lf 2023635) (lf 1130488177992351752) (lf 2023635) (lf 2023635))) (node (node (lf 10470203538) (lf 85765531074571) (lf 7305703368091958116372) (lf 10470203538)) (node (lf 139650796044462) (lf 94568469331996) (lf 139650796044462) (lf 139650796044462)) (node (lf 1558295504352788506) (lf 1035933474257109046) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2089087) (lf 1130507970141470742) (lf 2089087) (lf 2089087))) (node (node (lf 15033958556) (lf 102258474123275) (lf 7674755344256643710998) (lf 15033958556)) (node (lf 127007486189767) (lf 688182) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108474179749) (lf 8486421113790339317824) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490073) (lf 1130517867088445482) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221601413) (lf 3244369) (lf 6493920521460625080328) (lf 13221601413)) (node (lf 97318390243469) (lf 123151745449995) (lf 972886383511928902) (lf 97318390243469)) (node (lf 44535388872717) (lf 1144008871808237612) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 1035951066443415636) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433735) (lf 3416479) (lf 828744804203675660) (lf 1433735)) (node (lf 11437512784544503578646) (lf 5637570584) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 696403) (lf 1144024264971190324) (lf 696403) (lf 696403)) (node (lf 8523817079) (lf 1130514566271811592) (lf 8523817079) (lf 8523817079))) (node (node (lf 48929945346057) (lf 1105972) (lf 7453367392674450538516) (lf 48929945346057)) (node (lf 17248559289) (lf 981870486713958428) (lf 17248559289) (lf 17248559289)) (node (lf 15101288655) (lf 1053954470104891446) (lf 15101288655) (lf 15101288655)) (node (lf 17249067257) (lf 1130517866014703642) (lf 17249067257) (lf 17249067257))) (node (node (lf 12013887651) (lf 136347495333899) (lf 7674638252865355120666) (lf 12013887651)) (node (lf 57729259986953) (lf 136351925076026) (lf 57729259986953) (lf 57729259986953)) (node (lf 65427854647335) (lf 9371954901322555981888) (lf 65427854647335) (lf 65427854647335)) (node (lf 3211559) (lf 1103509463866605616) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9739988966106397196292) (lf 3473755) (lf 6493992579054663139336) (lf 9739988966106397196292)) (node (lf 3154468903) (lf 1026943867054456843) (lf 7969885260326791331908) (lf 3154468903)) (node (lf 130306155323533) (lf 9150503889449974857772) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773452463) (lf 9371954915616207143002) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11879456905) (lf 196615) (lf 882806691430170636) (lf 11879456905)) (node (lf 103916399583387) (lf 918839882200645656) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 1026940568519524404) (lf 1777753) (lf 1777753)) (node (lf 1693419988264583272) (lf 1130496974353940492) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 837755303000948874) (lf 1138772) (lf 7305649325995941199894) (lf 837755303000948874)) (node (lf 15235375299) (lf 9150593952646429409308) (lf 15235375299) (lf 15235375299)) (node (lf 15101272273) (lf 1053965465221333046) (lf 15101272273) (lf 15101272273)) (node (lf 3449251) (lf 1130517866685792292) (lf 3449251) (lf 3449251))) (node (node (lf 1026915284114751620) (lf 128649974431755) (lf 7305766427282834440228) (lf 1026915284114751620)) (node (lf 119311039013063) (lf 126457259802696) (lf 119311039013063) (lf 119311039013063)) (node (lf 9076843046387410583718) (lf 1026930672914825288) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211569) (lf 1130511271360757822) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1103500669249847366) (lf 1597573)) (node (lf 102816082665643) (lf 918839882200645643) (lf 7305703380186586021930) (lf 102816082665643)) (node (lf 8560262142083443769480) (lf 126458467762266) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117020816129425608) (lf 9150639012831959007304) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 42334217805837) (lf 3342697) (lf 7674728314962298044424) (lf 42334217805837)) (node (lf 4362477585) (lf 900805692213133336) (lf 4362477585) (lf 4362477585)) (node (lf 13893198023) (lf 105557411676212) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 9372063010803357253738) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 119856096296984) (lf 7674584206371291693076) (lf 1220629)) (node (lf 34638576148527) (lf 139646433132568) (lf 34638576148527) (lf 34638576148527)) (node (lf 103972048137830297449857048) (lf 900822184887795766) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2056381) (lf 1130507970007253012) (lf 2056381) (lf 2056381))) (node (node (lf 12684861581) (lf 918828887084204043) (lf 1071957876451164182) (lf 12684861581)) (node (lf 125907840311429) (lf 688180) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442819) (lf 1035930175722389562) (lf 15772442819) (lf 15772442819)) (node (lf 3326223) (lf 1103500667102363686) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 1130534362850115672) (lf 4630585349)) (node (lf 24741897609229) (lf 1144024265575612488) (lf 882809992917844030) (lf 24741897609229)) (node (lf 129206509461699) (lf 136355146301546) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411765419) (lf 9150621000632472748108) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 253969) (lf 3252619) (lf 828743704692031500) (lf 253969)) (node (lf 3691405347) (lf 15435874328) (lf 3691405347) (lf 3691405347)) (node (lf 123709085573321) (lf 981890277923356724) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056371) (lf 1130494775062216712) (lf 2056371) (lf 2056371))) (node (node (lf 1237015) (lf 85770967351324) (lf 855785094202769428) (lf 1237015)) (node (lf 21475369008) (lf 10469670940) (lf 21475369008) (lf 21475369008)) (node (lf 14698569931) (lf 918844280247222326) (lf 14698569931) (lf 14698569931)) (node (lf 210015244697662) (lf 1130517865746268182) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 2617548835) (lf 112155286732811) (lf 8560262110191096102934) (lf 2617548835)) (node (lf 1035941177416278150) (lf 15435874358) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9003074083391570215076) (lf 1008911876090396736) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244315) (lf 101166881873968) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1105927) (lf 3424597) (lf 7674512142180183867400) (lf 1105927)) (node (lf 130303739076749) (lf 136347495596039) (lf 1071967774337515594) (lf 130303739076749)) (node (lf 1495239061920055308) (lf 1116987273641377836) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8523735147) (lf 1053967664244621396) (lf 8523735147) (lf 8523735147))) (node (node (lf 1187857) (lf 3539325) (lf 7674521151578461880332) (lf 1187857)) (node (lf 2031801) (lf 126450682724376) (lf 2031801) (lf 2031801)) (node (lf 14698569875) (lf 1035940071326974004) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 1130522262853320712) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 442379) (lf 7969885233938512265236) (lf 1269787)) (node (lf 4765294659) (lf 837755296490635292) (lf 4765294659) (lf 4765294659)) (node (lf 15034171598) (lf 123151745450038) (lf 15034171598) (lf 15034171598)) (node (lf 17249018049) (lf 1103475378200330276) (lf 17249018049) (lf 17249018049))) (node (node (lf 29140078338083) (lf 102263909990454) (lf 7674755346455666966554) (lf 29140078338083)) (node (lf 57730333745221) (lf 12885590080) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608643239) (lf 9150639008433912496192) (lf 128108608643239) (lf 128108608643239)) (node (lf 3326247) (lf 134703329247300) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205143287027277830) (lf 3375457) (lf 7305658325498614562824) (lf 9740205143287027277830)) (node (lf 7449468967) (lf 1117015860944044043) (lf 8560262135479863541828) (lf 7449468967)) (node (lf 8117504253868195217548) (lf 1053936877918912556) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144045712696787118) (lf 9371981937213971415130) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14027202705) (lf 94560952975371) (lf 1044936278015803404) (lf 14027202705)) (node (lf 102816351084699) (lf 1008916274136809496) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385241) (lf 1144034160575987764) (lf 5973385241) (lf 5973385241)) (node (lf 141303956185305) (lf 1130507969470382092) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 981886983751221386) (lf 15033171979) (lf 7305658333195195957270) (lf 981886983751221386)) (node (lf 55531042021443) (lf 105564659515436) (lf 55531042021443) (lf 55531042021443)) (node (lf 2105569) (lf 1117018059967332406) (lf 2105569) (lf 2105569)) (node (lf 3178761) (lf 1130534359360454692) (lf 3178761) (lf 3178761))) (node (node (lf 10847144907794593103878) (lf 900822184887795723) (lf 828759099599880230) (lf 10847144907794593103878)) (node (lf 119310502125705) (lf 119860458373196) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274597) (lf 1144024264971288648) (lf 7047274597) (lf 7047274597)) (node (lf 3391797) (lf 1103509464806129726) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 1130512371275055172) (lf 286725)) (node (lf 95668720124038) (lf 981886982408585274) (lf 909828290939273254) (lf 95668720124038)) (node (lf 128107668906181) (lf 136353133035596) (lf 128107668906181) (lf 128107668906181)) (node (lf 8121032805) (lf 8412724213885960978504) (lf 8121032805) (lf 8121032805))) (node (node (lf 109960827576454) (lf 3514795) (lf 855785093397463048) (lf 109960827576454)) (node (lf 16040468655) (lf 1035953267949748324) (lf 8560262136579375169606) (lf 16040468655)) (node (lf 1695823) (lf 8634058105779951190060) (lf 1695823) (lf 1695823)) (node (lf 7449747505) (lf 9371981940512506298464) (lf 7449747505) (lf 7449747505))) (node (node (lf 1812127763) (lf 9328574488) (lf 8781559983183671934988) (lf 1812127763)) (node (lf 12953559227) (lf 981896874993221656) (lf 12953559227) (lf 12953559227)) (node (lf 5973286937) (lf 1144037459110920244) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302812229816) (lf 1103496267310956556) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 156132597514252) (lf 15436177510) (lf 7969759134248457289750) (lf 156132597514252)) (node (lf 55531042086981) (lf 123156845821996) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 1144042956669141046) (lf 6913040483) (lf 6913040483)) (node (lf 3326217) (lf 101166210785318) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3178821) (lf 1103496271471706186) (lf 1204363)) (node (lf 102816082649251) (lf 1008911878707740736) (lf 909828291610361904) (lf 102816082649251)) (node (lf 58829979607107) (lf 126458870415456) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076604459) (lf 1053954470104957004) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112710479126669) (lf 3539307) (lf 8560181037701221892104) (lf 112710479126669)) (node (lf 105564995961004) (lf 11543085080) (lf 105564995961004) (lf 105564995961004)) (node (lf 1958095) (lf 123151745204276) (lf 1958095) (lf 1958095)) (node (lf 2023669) (lf 138001997799494) (lf 2023669) (lf 2023669))) (node (node (lf 46732801155093) (lf 139647037456408) (lf 7674593213570546450452) (lf 46732801155093)) (node (lf 140200686117051) (lf 1117012562409111576) (lf 140200686117051) (lf 140200686117051)) (node (lf 136354476007624) (lf 1053944574500094006) (lf 136354476007624) (lf 136354476007624)) (node (lf 2007277) (lf 1103509461987557396) (lf 2007277) (lf 2007277))) (node (node (lf 4228112407) (lf 1026915279751708683) (lf 7969876227838769135638) (lf 4228112407)) (node (lf 1026932878448541828) (lf 15704342580) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13134604255219359170628) (lf 8634112156672061128762) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3326229) (lf 1130500274902138922) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 6272523563778688778248) (lf 4630814725)) (node (lf 1351106279510409228) (lf 1035940073810214988) (lf 891820490707484740) (lf 1351106279510409228)) (node (lf 8634058124478226456714) (lf 900814488306352172) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9224435015574619766954) (lf 1008926169741606996) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 81605370723245044590002182) (lf 3473785) (lf 7674512144379207122956) (lf 81605370723245044590002182)) (node (lf 1387137825643986964) (lf 900814488306286616) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008921229322191048) (lf 918844280247222324) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 991349) (lf 138001058430984) (lf 991349) (lf 991349))) (node (node (lf 84022336846697872777953286) (lf 1026906483658555403) (lf 972878684514615316) (lf 84022336846697872777953286)) (node (lf 141300197744817) (lf 136349911810076) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101305051) (lf 1035937872303685686) (lf 15101305051) (lf 15101305051)) (node (lf 17249067247) (lf 1130496975293464602) (lf 17249067247) (lf 17249067247))) (node (node (lf 11208532131) (lf 119852807651335) (lf 828753601236353050) (lf 11208532131)) (node (lf 57729259987013) (lf 109963645616186) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616103) (lf 8265123235300205346880) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490077) (lf 1130512369932877872) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122439) (lf 3408215) (lf 7305586267904576503816) (lf 1122439)) (node (lf 8707709974640019669132) (lf 1026940568519524363) (lf 1071975470918910040) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 7527172396562072010796) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438291535) (lf 1117021358502264916) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5435957257) (lf 3473791) (lf 7453178237092054122508) (lf 5435957257)) (node (lf 34638576050203) (lf 5637586968) (lf 34638576050203) (lf 34638576050203)) (node (lf 12544308436063486623764) (lf 123151745450036) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974903) (lf 1103463281961631756) (lf 974903) (lf 974903))) (node (node (lf 85232590831888008332066826) (lf 12886040640) (lf 8781695095570539806740) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 9150449837458353291292) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 1008926169741606966) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 1130507971080994852) (lf 3195139) (lf 3195139))) (node (node (lf 10773348923200854310916) (lf 9328820278) (lf 828759099465662500) (lf 10773348923200854310916)) (node (lf 57729796874249) (lf 128655746220096) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608413863) (lf 8412634141893413404744) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375405) (lf 114361558278224) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548883) (lf 3440955) (lf 1103509465208782916) (lf 548883)) (node (lf 1035923583015338118) (lf 1026922976333217803) (lf 1071957877524906022) (lf 1035923583015338118)) (node (lf 119311039013001) (lf 15301640276) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835916005) (lf 9371954905720602493000) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 352267) (lf 3424613) (lf 972878683709308936) (lf 352267)) (node (lf 12819226791) (lf 1144039659006836836) (lf 8781695128555888640080) (lf 12819226791)) (node (lf 5302214727) (lf 9150593961442522431532) (lf 5302214727) (lf 5302214727)) (node (lf 202317522141232) (lf 9371981942711529554020) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 14161191059) (lf 105562444922904) (lf 828744804740546580) (lf 14161191059)) (node (lf 12953559197) (lf 1144026463994478616) (lf 12953559197) (lf 12953559197)) (node (lf 53332287332377) (lf 1053968763756265524) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056427) (lf 1130534357749841932) (lf 2056427) (lf 2056427))) (node (node (lf 10537361549) (lf 16643981323) (lf 7969786155846221561878) (lf 10537361549)) (node (lf 97926681115941660810297348) (lf 136350985551916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504023779) (lf 9150449853951027707962) (lf 15504023779) (lf 15504023779)) (node (lf 3293453) (lf 1103489671985922086) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3342661) (lf 1103512764146368586) (lf 1597587)) (node (lf 8633859947400709554314) (lf 1053947873035026443) (lf 1071957878195994672) (lf 8633859947400709554314)) (node (lf 99740291233317385788735498) (lf 126459138850916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630361895557480490) (lf 8634058123372137234508) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112711552835717) (lf 3408241) (lf 8560262102494514708488) (lf 112711552835717)) (node (lf 105564995944592) (lf 12885426200) (lf 105564995944592) (lf 105564995944592)) (node (lf 53331750395977) (lf 136347495350324) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007219) (lf 1103463281693196296) (lf 2007219) (lf 2007219))) (node (node (lf 83418980840614172431630340) (lf 85770967089180) (lf 7969759133148945661972) (lf 83418980840614172431630340)) (node (lf 139650863194298) (lf 1144037459110920216) (lf 139650863194298) (lf 139650863194298)) (node (lf 190221619183690) (lf 105558753935414) (lf 190221619183690) (lf 190221619183690)) (node (lf 1941693) (lf 1130488178931875862) (lf 1941693) (lf 1941693))) (node (node (lf 15101075601) (lf 1144008871808172043) (lf 7969885235038023893014) (lf 15101075601)) (node (lf 98531217785703672605851654) (lf 12885426230) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474425541) (lf 7527172407557188288576) (lf 128108474425541) (lf 128108474425541)) (node (lf 3277079) (lf 1130511270018580522) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221568645) (lf 3490125) (lf 7453115184498247565320) (lf 13221568645)) (node (lf 103915460059277) (lf 1144026464867303500) (lf 1044942878038360132) (lf 103915460059277)) (node (lf 44535388921925) (lf 1026915279751774252) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726061) (lf 1117012562409111636) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695889) (lf 3219847) (lf 6051207673089068548108) (lf 1695889)) (node (lf 1387172460461588500) (lf 1144008871808172056) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1008921229322158224) (lf 1026930672914726964) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2040053) (lf 1103490769484300296) (lf 2040053) (lf 2040053))) (node (node (lf 10134634630) (lf 11543830572) (lf 7453340371076686266388) (lf 10134634630)) (node (lf 12953559217) (lf 9150359765465805717532) (lf 12953559217) (lf 12953559217)) (node (lf 15101304989) (lf 981896874993221686) (lf 15101304989) (lf 15101304989)) (node (lf 140204310388927) (lf 1130512368456482842) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11476983971) (lf 125351036878859) (lf 7674611231267590848538) (lf 11476983971)) (node (lf 44535120453641) (lf 125356808634426) (lf 44535120453641) (lf 44535120453641)) (node (lf 65428391780423) (lf 9150566950839874437184) (lf 65428391780423) (lf 65428391780423)) (node (lf 3227941) (lf 1103496269726875696) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3359067) (lf 7305604282303086018568) (lf 1122313)) (node (lf 3288719399) (lf 1053962168901124186) (lf 8560181067388035842110) (lf 3288719399)) (node (lf 121510062301381) (lf 9371846803936382615596) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407411994799) (lf 8486511200076538052698) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879456909) (lf 85770966892568) (lf 7453250294686092181516) (lf 11879456909)) (node (lf 1414164371814563866) (lf 136347495350296) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1540295949653000262) (lf 136347495596084) (lf 1540295949653000262) (lf 1540295949653000262)) (node (lf 139654621749478) (lf 1103472078054785036) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 120407060603027) (lf 13691347020) (lf 6272631657866327261206) (lf 120407060603027)) (node (lf 14161600707) (lf 1026906483659014172) (lf 14161600707) (lf 14161600707)) (node (lf 193520556769360) (lf 1117012562409111606) (lf 193520556769360) (lf 193520556769360)) (node (lf 3318163) (lf 1103492970386636836) (lf 3318163) (lf 3318163))) (node (node (lf 125355869642914) (lf 123154362794038) (lf 891813892295540772) (lf 125355869642914)) (node (lf 119310502125765) (lf 13422461000) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076870068535266394310) (lf 9371864833728054919240) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506477) (lf 134705745166440) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1138821) (lf 3309887) (lf 1130514570432561222) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 1053944576715079738) (lf 8560226090190170095654) (lf 90068884478223274941366282)) (node (lf 7969930299079227113608) (lf 17046683732) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117020816129425608) (lf 8634112164368642523208) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1400971) (lf 3359079) (lf 7969849198544423469064) (lf 1400971)) (node (lf 1450033) (lf 10469212184) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 9371999926323713490988) (lf 14027448519) (lf 14027448519)) (node (lf 958547) (lf 9150639029324633423974) (lf 958547) (lf 958547))) (node (node (lf 12013756563) (lf 5637341195) (lf 6272631656766815633428) (lf 12013756563)) (node (lf 69823350956091) (lf 126450682986520) (lf 69823350956091) (lf 69823350956091)) (node (lf 66526963769417) (lf 1144042956669141044) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105595) (lf 1103478675661520916) (lf 2105595) (lf 2105595))) (node (node (lf 121506572230797) (lf 94561624227851) (lf 936849887629803542) (lf 121506572230797)) (node (lf 125907840344261) (lf 12885426228) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772475619) (lf 8633995063081749282874) (lf 15772475619) (lf 15772475619)) (node (lf 3244303) (lf 1130514568285077542) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3293511) (lf 1130534362313244752) (lf 872488965)) (node (lf 1417261) (lf 1026930675263766600) (lf 8560181059691454447664) (lf 1417261)) (node (lf 129206375243971) (lf 128658296356966) (lf 129206375243971) (lf 129206375243971)) (node (lf 130307900137643) (lf 9371954907919625748556) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 7527046280383705464964) (lf 3359091) (lf 6124985642184786214924) (lf 7527046280383705464964)) (node (lf 3557187619) (lf 14630469656) (lf 3557187619) (lf 3557187619)) (node (lf 101553310987325458780586000) (lf 900825483422728244) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023603) (lf 1103472077786349576) (lf 2023603) (lf 2023603))) (node (node (lf 10000416900) (lf 837755296490422283) (lf 7453277320681902964756) (lf 10000416900)) (node (lf 1581121) (lf 10469408796) (lf 1581121) (lf 1581121)) (node (lf 1558295504352788506) (lf 1053947873035026486) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 69826975227967) (lf 1103489670912180246) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 123158188490896) (lf 105557411659787) (lf 7969903249436533407766) (lf 123158188490896)) (node (lf 927851487757353094) (lf 14630469686) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9003074085041039229124) (lf 9150503900445091135552) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522841) (lf 1103509463463952426) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074183301) (lf 3342673) (lf 828743704423596040) (lf 11074183301)) (node (lf 130304007577765) (lf 123154631229524) (lf 1044943977549987910) (lf 130304007577765)) (node (lf 1495239061920104516) (lf 94563637575724) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1067481769849749676) (lf 1053965465221333076) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1695879) (lf 3441021) (lf 7231799293808627335180) (lf 1695879)) (node (lf 1573049) (lf 119852807651352) (lf 1573049) (lf 1573049)) (node (lf 6107603027) (lf 112155823800372) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 1103496267042521096) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945329673) (lf 425995) (lf 7674728321559367811092) (lf 48929945329673)) (node (lf 17248559281) (lf 1026906483658752028) (lf 17248559281) (lf 17248559281)) (node (lf 17114603739) (lf 1117004865827602486) (lf 17114603739) (lf 17114603739)) (node (lf 17249067233) (lf 1130534358689366042) (lf 17249067233) (lf 17249067233))) (node (node (lf 15235113123) (lf 139646432870407) (lf 936849887898239002) (lf 15235113123)) (node (lf 48933703852101) (lf 139650460008506) (lf 48933703852101) (lf 48933703852101)) (node (lf 108203214782563847118798886) (lf 8634112159970596012096) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227943) (lf 1071953476190060592) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760533807327459983364) (lf 3490139) (lf 828752500516749320) (lf 79791760533807327459983364)) (node (lf 4228243499) (lf 1026943869671735392) (lf 8560181070686570725444) (lf 4228243499)) (node (lf 121509793800333) (lf 9371864818334892130348) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144045712696983758) (lf 8634103167064992415834) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14026940553) (lf 1105944) (lf 909828289194442764) (lf 14026940553)) (node (lf 105015911276715) (lf 918844280247222296) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 1035947767908483124) (lf 6510288981) (lf 6510288981)) (node (lf 1693419988264583256) (lf 1103478675124649996) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 981870491076804746) (lf 14630469643) (lf 7674584207470803320854) (lf 981870491076804746)) (node (lf 1613893) (lf 8634112140179386712092) (lf 1613893) (lf 1613893)) (node (lf 1843417) (lf 1117015860944044086) (lf 1843417) (lf 1843417)) (node (lf 3482023) (lf 1103500666968145956) (lf 3482023) (lf 3482023))) (node (node (lf 125355869642884) (lf 136348770959414) (lf 7674737337554715590692) (lf 125355869642884)) (node (lf 128107132035271) (lf 128656283091016) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 1035937872303784008) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244337) (lf 1130512370872401982) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 1103509465343000646) (lf 1138823)) (node (lf 129204361732267) (lf 918839886428602432) (lf 7453277332776530870314) (lf 129204361732267)) (node (lf 8560262142083443753096) (lf 128657491050586) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136355080093896) (lf 9371999941716876279880) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 80999653353768227677749252) (lf 3359083) (lf 7969876220142187741192) (lf 80999653353768227677749252)) (node (lf 11215908654132681342992) (lf 981870486713761816) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1695947) (lf 109955995058228) (lf 1695947) (lf 1695947)) (node (lf 811091) (lf 137998105485324) (lf 811091) (lf 811091))) (node (node (lf 29139004465171) (lf 123154362794008) (lf 7969732111551181389844) (lf 29139004465171)) (node (lf 69823216705591) (lf 1008926169741606936) (lf 69823216705591) (lf 69823216705591)) (node (lf 136904298930377) (lf 918836583665713206) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105589) (lf 1103490770289606676) (lf 2105589) (lf 2105589))) (node (node (lf 14832345229) (lf 94563637493771) (lf 7305766419586253045782) (lf 14832345229)) (node (lf 1026932878649893058) (lf 14630469684) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15772442787) (lf 1116994970223018042) (lf 15772442787) (lf 15772442787)) (node (lf 3178773) (lf 1103509463195516966) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3162443) (lf 1103512766159634536) (lf 1409392645)) (node (lf 26941055082509) (lf 981896874993221643) (lf 891817192172601406) (lf 26941055082509)) (node (lf 129207314800843) (lf 139653681234026) (lf 129207314800843) (lf 129207314800843)) (node (lf 129207851638955) (lf 9371981929517390020684) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647185) (lf 3375481) (lf 7010429357724455305228) (lf 647185)) (node (lf 3691405331) (lf 15704342552) (lf 3691405331) (lf 3691405331)) (node (lf 123709085556937) (lf 1008911876090232884) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859795) (lf 1130496974085505032) (lf 1859795) (lf 1859795))) (node (node (lf 30238650343447) (lf 85767544340491) (lf 882806691967041556) (lf 30238650343447)) (node (lf 12953575613) (lf 119857237147676) (lf 12953575613) (lf 12953575613)) (node (lf 14698569883) (lf 109956800512054) (lf 14698569883) (lf 14698569883)) (node (lf 210015244632126) (lf 1103500666028621846) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 2885984291) (lf 112159514787892) (lf 8781623039076013375510) (lf 2885984291)) (node (lf 1035941177349128326) (lf 15704342582) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9003074085041038983332) (lf 1035933474257272896) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277083) (lf 134702523875376) (lf 3277083) (lf 3277083)))) (node (node (node (lf 73735) (lf 3473749) (lf 7969660047360073564168) (lf 73735)) (node (lf 6936768500368374268044) (lf 136347495596043) (lf 972891881070067792) (lf 6936768500368374268044)) (node (lf 114912724082885) (lf 1144008871808253996) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960527) (lf 1117018059967332436) (lf 7449960527) (lf 7449960527))) (node (node (lf 1140957193) (lf 3359103) (lf 7969669056758351577100) (lf 1140957193)) (node (lf 16644571321) (lf 128649974415384) (lf 16644571321) (lf 16644571321)) (node (lf 119860928987282) (lf 1053954470104891444) (lf 119860928987282) (lf 119860928987282)) (node (lf 1040503) (lf 1103509461182251016) (lf 1040503) (lf 1040503))) (node (node (lf 50029725442067) (lf 12482723851) (lf 7674755343157132083220) (lf 50029725442067)) (node (lf 5033730115) (lf 85767544553500) (lf 5033730115) (lf 5033730115)) (node (lf 17047486682) (lf 126450682986550) (lf 17047486682) (lf 17047486682)) (node (lf 17248821441) (lf 1130496975964553252) (lf 17248821441) (lf 17248821441))) (node (node (lf 55528894275619) (lf 105557411676171) (lf 8560226083593100328986) (lf 55528894275619)) (node (lf 48933166948361) (lf 119859653066816) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805726957799) (lf 9371999937318829768768) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162411) (lf 134703463465030) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79174032212100) (lf 3408225) (lf 6494019600652427411464) (lf 79174032212100)) (node (lf 7449600047) (lf 1117015862219309152) (lf 8781560015069509140550) (lf 7449600047)) (node (lf 8707800064226900869260) (lf 1116987273641623596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144045712428351662) (lf 9150639022727563657306) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1204243) (lf 94567328481304) (lf 7453376395475658784780) (lf 1204243)) (node (lf 9224227824150620029098) (lf 1053952271081603096) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288969) (lf 1026943867054456884) (lf 6510288969) (lf 6510288969)) (node (lf 141303956185273) (lf 1103490769752735756) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1286173) (lf 15301927012) (lf 7674593214670058078230) (lf 1286173)) (node (lf 46734412161093) (lf 109962706092076) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305049) (lf 1144039658134208566) (lf 15101305049) (lf 15101305049)) (node (lf 3211529) (lf 1103475378334548006) (lf 3211529) (lf 3211529))) (node (node (lf 10847144912192639614982) (lf 918836583665713163) (lf 7305703377987562766374) (lf 10847144912192639614982)) (node (lf 128106595147913) (lf 123158993305676) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500755045) (lf 8265123239698251857992) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424565) (lf 1130531062570352702) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 1103496271069052996) (lf 548869)) (node (lf 1035923583015338118) (lf 981886979388424203) (lf 936849888703545382) (lf 1035923583015338118)) (node (lf 119310502109321) (lf 139651667968076) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047258185) (lf 8486511190180933402696) (lf 7047258185) (lf 7047258185))) (node (node (lf 1138699) (lf 3539297) (lf 882806691161735176) (lf 1138699)) (node (lf 11745452199) (lf 1053967664244621323) (lf 8781695125257353756746) (lf 11745452199)) (node (lf 5436465227) (lf 9150566939844758159404) (lf 5436465227) (lf 5436465227)) (node (lf 7047094321) (lf 9150639026026098540640) (lf 7047094321) (lf 7047094321))) (node (node (lf 10134659219) (lf 102258473893899) (lf 5682272796012252938260) (lf 10134659219)) (node (lf 12685107373) (lf 1008918473160097816) (lf 12685107373) (lf 12685107373)) (node (lf 8120901657) (lf 1053967664244621364) (lf 8120901657) (lf 8120901657)) (node (lf 9187586568371679461560) (lf 1130517865075179532) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1279038238836817932) (lf 15704580202) (lf 828759098526138390) (lf 1279038238836817932)) (node (lf 55531042021381) (lf 125355869110316) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181475939) (lf 1144050653250650166) (lf 7181475939) (lf 7181475939)) (node (lf 3178765) (lf 134702523793446) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3195205) (lf 1130517869235929162) (lf 1335435)) (node (lf 129205167055019) (lf 1008911876090232843) (lf 936849889374634032) (lf 129205167055019)) (node (lf 99739700883462732043010058) (lf 128657893703776) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545429098570) (lf 1117004865827668044) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112711552868493) (lf 3285391) (lf 7674755336560062316552) (lf 112711552868493)) (node (lf 97318457409680) (lf 426008) (lf 97318457409680) (lf 97318457409680)) (node (lf 1712209) (lf 125351036895284) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 138002266234954) (lf 2056437) (lf 2056437))) (node (node (lf 46732801187861) (lf 139647305891864) (lf 8560036929110215540756) (lf 46732801187861)) (node (lf 140200686117039) (lf 1035951066443415576) (lf 140200686117039) (lf 140200686117039)) (node (lf 136354476007624) (lf 1116994970222805046) (lf 136354476007624) (lf 136354476007624)) (node (lf 2007261) (lf 1130531059751780372) (lf 2007261) (lf 2007261))) (node (node (lf 12953297041) (lf 1026915282369413164) (lf 8560172038198548529174) (lf 12953297041)) (node (lf 1026932878649892996) (lf 16643981364) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13134604255219359170596) (lf 9371981919621785370682) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3162391) (lf 134702523826218) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9463472261) (lf 3375437) (lf 6493884492663606050824) (lf 9463472261)) (node (lf 97318390292645) (lf 1053954470104891403) (lf 909834889216999492) (lf 97318390292645)) (node (lf 8634058123378647646346) (lf 94563637559340) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9224444022773874507946) (lf 1026940568519524436) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1187979) (lf 3506553) (lf 7969660049559096819724) (lf 1187979)) (node (lf 1387172460461703204) (lf 94563637493784) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 8265082710607389065360) (lf 109956800512052) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 958565) (lf 1130507969201946632) (lf 958565) (lf 958565))) (node (node (lf 10134634630) (lf 1026906486276390940) (lf 1044936278552674324) (lf 10134634630)) (node (lf 17248559295) (lf 139648446742556) (lf 17248559295) (lf 17248559295)) (node (lf 14832853197) (lf 1053952271081603126) (lf 14832853197) (lf 14832853197)) (node (lf 141304358887615) (lf 1130500273828397082) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11476967587) (lf 119852807651339) (lf 6494019610548032061466) (lf 11476967587)) (node (lf 40136939708425) (lf 12482936890) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273252903) (lf 8412697187890150195264) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522845) (lf 909823889604427824) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1237127) (lf 3424599) (lf 7674521149379438624776) (lf 1237127)) (node (lf 8707709976289488437388) (lf 1026940571136852058) (lf 1071984267011932264) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 900814489111822380) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361574202983892762670) (lf 1144042956669141076) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5436219409) (lf 3506559) (lf 8781343810401557757964) (lf 5436219409)) (node (lf 32439015923739) (lf 119852807667736) (lf 32439015923739) (lf 32439015923739)) (node (lf 12544308434414017740820) (lf 125351037141044) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114800375) (lf 1130484879725854732) (lf 17114800375) (lf 17114800375))) (node (node (lf 85232590957989897477251082) (lf 13422878792) (lf 7305604289999667413014) (lf 85232590957989897477251082)) (node (lf 14161584323) (lf 8412616103305648078876) (lf 14161584323) (lf 14161584323)) (node (lf 193520556769360) (lf 1026940568519524406) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227907) (lf 1103489671851704356) (lf 3227907) (lf 3227907))) (node (node (lf 125905692565667) (lf 119855827861558) (lf 7305703376888051138596) (lf 125905692565667)) (node (lf 57730333745161) (lf 136352327729216) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407143526599) (lf 8486421118188385828936) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391789) (lf 134704134553680) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548899) (lf 3473723) (lf 1103512763743715396) (lf 548899)) (node (lf 1400875) (lf 1026922978950807610) (lf 7674737338654227218470) (lf 1400875)) (node (lf 128107132035209) (lf 15435874388) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608659657) (lf 8486529204579442917448) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 614411) (lf 3457381) (lf 1044936277747367944) (lf 614411)) (node (lf 16040452263) (lf 1053968765970890854) (lf 8781695132953935151192) (lf 16040452263)) (node (lf 7449731147) (lf 9371954890327439704108) (lf 7449731147) (lf 7449731147)) (node (lf 202317119488048) (lf 9150639028225121796196) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 10403111059) (lf 109960223064088) (lf 7969669061156398088212) (lf 10403111059)) (node (lf 12684992669) (lf 119852807913496) (lf 12684992669) (lf 12684992669)) (node (lf 66526426865737) (lf 1117019159478976564) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056411) (lf 1103473178103300116) (lf 2056411) (lf 2056411))) (node (node (lf 12684861595) (lf 16644137080) (lf 855785094336987158) (lf 12684861595)) (node (lf 97926681115943860034904068) (lf 139649520484396) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15772459235) (lf 8486403096093294919738) (lf 15772459235) (lf 15772459235)) (node (lf 3326221) (lf 1103490771497566246) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597603) (lf 3162439) (lf 1130534361910591562) (lf 1597603)) (node (lf 8633913991695816810634) (lf 1144019866924613643) (lf 7305766433879904206896) (lf 8633913991695816810634)) (node (lf 120410416455883) (lf 128658162139236) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407546245347) (lf 9150566957436944203852) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 112711552966797) (lf 3457393) (lf 5534689831825006821388) (lf 112711552966797)) (node (lf 1466419) (lf 13422362648) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 139646432886836) (lf 5436448841) (lf 5436448841)) (node (lf 2056439) (lf 1130484879457419272) (lf 2056439) (lf 2056439))) (node (node (lf 85771907383428) (lf 85765396856843) (lf 828759098391920660) (lf 85771907383428)) (node (lf 1144019871287689390) (lf 1144039658134208536) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 190221619183642) (lf 981890277923356726) (lf 190221619183642) (lf 190221619183642)) (node (lf 1810621) (lf 1130496975025029142) (lf 1810621) (lf 1810621))) (node (node (lf 12886179984) (lf 3624304651) (lf 8560181045397803286550) (lf 12886179984)) (node (lf 113812943986883) (lf 13422362678) (lf 113812943986883) (lf 113812943986883)) (node (lf 125909316706469) (lf 900825484228100160) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293463) (lf 1130512369530224682) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10000375941) (lf 3178833) (lf 7674476113383164837896) (lf 10000375941)) (node (lf 130303739125901) (lf 119852807913483) (lf 1071964475802632260) (lf 130303739125901)) (node (lf 44535388921869) (lf 1053936877918650412) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676941) (lf 1144034160575987796) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433739) (lf 3375485) (lf 6272568601973985820684) (lf 1433739)) (node (lf 34638307581975) (lf 3624304664) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008921229187940496) (lf 1053952271081603124) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007269) (lf 1130512367248523272) (lf 2007269) (lf 2007269))) (node (node (lf 13745439023113) (lf 11543085067) (lf 7674701299961603538964) (lf 13745439023113)) (node (lf 12953526449) (lf 85765531271196) (lf 12953526449) (lf 12953526449)) (node (lf 14832738461) (lf 1008918473160097846) (lf 14832738461) (lf 14832738461)) (node (lf 17114718399) (lf 909811794976522266) (lf 17114718399) (lf 17114718399))) (node (node (lf 12013854883) (lf 128652189450292) (lf 8781415875692177211418) (lf 12013854883)) (node (lf 57730333745223) (lf 126456320278586) (lf 57730333745223) (lf 57730333745223)) (node (lf 65428391780391) (lf 9371927879724791709760) (lf 65428391780391) (lf 65428391780391)) (node (lf 3309861) (lf 1130517867491098672) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40133852209157) (lf 3391835) (lf 7969687068957837836296) (lf 40133852209157)) (node (lf 4228259887) (lf 1117012563684425818) (lf 8781695118660283990078) (lf 4228259887)) (node (lf 130306155323589) (lf 918828887621337132) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773485263) (lf 8634085152666482901082) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14026940557) (lf 85763786211339) (lf 828759097855049740) (lf 14026940557)) (node (lf 1414162721943142426) (lf 139646432886808) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1540295949653000214) (lf 139646433132596) (lf 1540295949653000214) (lf 1540295949653000214)) (node (lf 2039929) (lf 1130493675819008012) (lf 2039929) (lf 2039929))) (node (node (lf 120409073885339) (lf 1106004) (lf 6493992586751244533782) (lf 120409073885339)) (node (lf 15235342531) (lf 1035913683047972892) (lf 15235342531) (lf 15235342531)) (node (lf 15101305041) (lf 1144034160575987766) (lf 15101305041) (lf 15101305041)) (node (lf 3326211) (lf 1130514568150859812) (lf 3326211) (lf 3326211))) (node (node (lf 1026915284114751620) (lf 123151745204235) (lf 972878685588357156) (lf 1026915284114751620)) (node (lf 128106595147973) (lf 123158724870216) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266394278) (lf 981894675970031688) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522861) (lf 134706147819630) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1103496271203270726) (lf 1204357)) (node (lf 90068884532267570048622602) (lf 1116994971498381370) (lf 8781587019075087368230) (lf 90068884532267570048622602)) (node (lf 8560226109437932765320) (lf 123159932829786) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136355080093924) (lf 9150620998433449492552) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1663115) (lf 3457383) (lf 7305793433487435923464) (lf 1663115)) (node (lf 4362477615) (lf 774704900767711256) (lf 4362477615) (lf 4362477615)) (node (lf 1712335) (lf 9372062976718496792620) (lf 1712335) (lf 1712335)) (node (lf 974947) (lf 9371999958209550696550) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 9328820248) (lf 6493992585651732906004) (lf 14161240211)) (node (lf 69823350956087) (lf 128649974677528) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332287234073) (lf 1144050653250650164) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056429) (lf 134702523645972) (lf 2056429) (lf 2056429))) (node (node (lf 10537312397) (lf 837764092583575563) (lf 972878684648833046) (lf 10537312397)) (node (lf 112713432342661) (lf 13422362676) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007363) (lf 9150503897146556252218) (lf 15504007363) (lf 15504007363)) (node (lf 3260687) (lf 1103496269055787046) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1103509466550960216) (lf 1409359877)) (node (lf 26941055131685) (lf 1035937874518523976) (lf 8781587024572645507120) (lf 26941055131685)) (node (lf 129207314784459) (lf 136354877866086) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962059) (lf 8634103159368411021388) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7527046286980976582794) (lf 3391859) (lf 6272559594774731063308) (lf 7527046286980976582794)) (node (lf 3557187603) (lf 15033171992) (lf 3557187603) (lf 3557187603)) (node (lf 114912858317001) (lf 918839882200645684) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056419) (lf 1130493675550572552) (lf 2056419) (lf 2056419))) (node (node (lf 85771907383428) (lf 864776894657298443) (lf 7674638249566820237332) (lf 85771907383428)) (node (lf 175926223028272) (lf 109961632350236) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832853203) (lf 1116998268757737526) (lf 14832853203) (lf 14832853203)) (node (lf 210015244697710) (lf 1130512368188047382) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 15033958544) (lf 109960223064116) (lf 7969930271034297679894) (lf 15033958544)) (node (lf 8486430125394151096454) (lf 15033172022) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229092) (lf 9371864829330008408128) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162395) (lf 1130531061228175402) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 7010429355525432049672) (lf 13221666949)) (node (lf 130304007577741) (lf 125351037141003) (lf 1071965575314260038) (lf 130304007577741)) (node (lf 1495239061920104460) (lf 981879282806997036) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1957999) (lf 1117015860944044116) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 3473789) (lf 7305586270103599759372) (lf 1695919)) (node (lf 16644571321) (lf 123151745187864) (lf 16644571321) (lf 16644571321)) (node (lf 745555) (lf 981896874993221684) (lf 745555) (lf 745555)) (node (lf 991351) (lf 1130517864806744072) (lf 991351) (lf 991351))) (node (node (lf 1261056275853262868) (lf 1138740) (lf 7969876226739257507860) (lf 1261056275853262868)) (node (lf 9445602264933595545776) (lf 1035913683047710748) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17114603727) (lf 1144026463994478646) (lf 17114603727) (lf 17114603727)) (node (lf 17249067201) (lf 1103473179177041956) (lf 17249067201) (lf 17249067201))) (node (node (lf 8338730055520019054755) (lf 139646432870411) (lf 972878684917268506) (lf 8338730055520019054755)) (node (lf 57729796874309) (lf 109964048269376) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407277777123) (lf 9150620994035402981440) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260711) (lf 1103512762401538096) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205138888510980100) (lf 3539291) (lf 7305649318299359805448) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 1035951068658057312) (lf 7969930296323065118788) (lf 7449468971)) (node (lf 130305886822541) (lf 981879282807242796) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983726) (lf 8634112174264247173210) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1450129) (lf 196619) (lf 936849886958714892) (lf 1450129)) (node (lf 105015911276699) (lf 109956800512024) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973385289) (lf 1053962166686400564) (lf 5973385289) (lf 5973385289)) (node (lf 1693419988130267224) (lf 1130500272888872972) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 981886983818403978) (lf 14630871130) (lf 7969732112650693017622) (lf 981886983818403978)) (node (lf 42336097181763) (lf 11543150636) (lf 42336097181763) (lf 42336097181763)) (node (lf 17248821457) (lf 1144037459110920246) (lf 17248821457) (lf 17248821457)) (node (lf 3514795) (lf 1103509463061299236) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 139647305891894) (lf 7969885242734605287460) (lf 1368103)) (node (lf 114912455614601) (lf 136352864600136) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870067985174806694) (lf 1053952271081701448) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309873) (lf 1130514569895690302) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 1103512763877933126) (lf 1204359)) (node (lf 102815948431523) (lf 105558753935371) (lf 1044936280029069354) (lf 102815948431523)) (node (lf 1663051) (lf 136354072559706) (lf 1663051) (lf 1663051)) (node (lf 136355080077512) (lf 981896874993287244) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 81000833945388945089052676) (lf 3391851) (lf 8560172030501967134728) (lf 81000833945388945089052676)) (node (lf 106114751783085) (lf 1026906483658555416) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714443) (lf 112155286749236) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 137999716098084) (lf 811059) (lf 811059))) (node (node (lf 46732801122323) (lf 123151744958475) (lf 8560027921910960783380) (lf 46732801122323)) (node (lf 69823216672799) (lf 1026940568519524376) (lf 69823216672799) (lf 69823216672799)) (node (lf 15034163400) (lf 102260219002934) (lf 15034163400) (lf 15034163400)) (node (lf 2105581) (lf 1130514567077117972) (lf 2105581) (lf 2105581))) (node (node (lf 8117414155484147122316) (lf 94567328809004) (lf 7969849206241004863510) (lf 8117414155484147122316)) (node (lf 918844288368394372) (lf 15033172020) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8634112179769926238370) (lf 8486484160886587736122) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195157) (lf 1103512761730449446) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3195211) (lf 1130534363923857512) (lf 2483134469)) (node (lf 1351106279510458404) (lf 1008918473160097803) (lf 972881985465417790) (lf 1351106279510458404)) (node (lf 129207314768067) (lf 139654620758136) (lf 129207314768067) (lf 129207314768067)) (node (lf 9224444023324234498250) (lf 9150639015030982262860) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 385055) (lf 3408249) (lf 7231790286609372577804) (lf 385055)) (node (lf 12550824099) (lf 16643981336) (lf 12550824099) (lf 12550824099)) (node (lf 114912724066449) (lf 1053947873035026484) (lf 114912724066449) (lf 114912724066449)) (node (lf 1859763) (lf 1103478674856214536) (lf 1859763) (lf 1859763))) (node (node (lf 2080579607) (lf 85771235786780) (lf 891813891221798932) (lf 2080579607)) (node (lf 106115691389105) (lf 123155772080156) (lf 106115691389105) (lf 106115691389105)) (node (lf 14698504347) (lf 981894675969933366) (lf 14698504347) (lf 14698504347)) (node (lf 141304358953199) (lf 1130522263792844822) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2886000675) (lf 9060384820) (lf 8781695096670051434518) (lf 2886000675)) (node (lf 1646665) (lf 16643981366) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1053947873035190336) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 1130507971886301232) (lf 3375389) (lf 3375389)))) (node (node (node (lf 188423) (lf 3490133) (lf 8559955857719852957704) (lf 188423)) (node (lf 8707709976289488486564) (lf 136348770959444) (lf 1044949475108126800) (lf 8707709976289488486564)) (node (lf 130306155323595) (lf 7527136367765052981292) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523735143) (lf 1144039658134208596) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473613) (lf 3383707) (lf 6125012663782550487052) (lf 3288473613)) (node (lf 16644571321) (lf 136347495333912) (lf 16644571321) (lf 16644571321)) (node (lf 46734814781461) (lf 1117004865827602484) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800631) (lf 1130531058946473992) (lf 8523800631) (lf 8523800631))) (node (node (lf 50031738724379) (lf 12483387450) (lf 8781559987581718446100) (lf 50031738724379)) (node (lf 5033746499) (lf 1035913683047727132) (lf 5033746499) (lf 5033746499)) (node (lf 139653010899150) (lf 128649974677558) (lf 139653010899150) (lf 139653010899150)) (node (lf 1157564758855778496) (lf 1103478676735262756) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 55528894341157) (lf 109960223064118) (lf 8781587012478017601562) (lf 55528894341157)) (node (lf 57729259970569) (lf 123158187999296) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407277777095) (lf 9372062987713613070400) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195179) (lf 138001998348358) (lf 3195179) (lf 3195179)))) (node (node (node (lf 900799099506311300) (lf 3440993) (lf 7305676339897124077576) (lf 900799099506311300)) (node (lf 11879702699) (lf 1144037459715145824) (lf 7969930297422576746566) (lf 11879702699)) (node (lf 8707854109071898132620) (lf 1144008871808499756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9372022478413690945710) (lf 9371999951612480929882) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1543675923) (lf 9060122648) (lf 7674737324360576057356) (lf 1543675923)) (node (lf 9224227824150620029082) (lf 1117002666804314136) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120967257) (lf 1035951066443415604) (lf 8120967257) (lf 8120967257)) (node (lf 136904835801273) (lf 1130512367516958732) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15944730714125) (lf 15301959780) (lf 8560036930209727168534) (lf 15944730714125)) (node (lf 55530505183301) (lf 112161729380396) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101272273) (lf 1053968763756265526) (lf 15101272273) (lf 15101272273)) (node (lf 3227913) (lf 1130496976098770982) (lf 3227913) (lf 3227913))) (node (node (lf 10847144912193109417990) (lf 918836587893719098) (lf 855785095410728998) (lf 10847144912193109417990)) (node (lf 119311039013061) (lf 125358016593996) (lf 119311039013061) (lf 119311039013061)) (node (lf 57731273498697) (lf 8634058121173113978952) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473717) (lf 1103512763341062206) (lf 3473717) (lf 3473717)))))))
set_option maxRecDepth 524288 in
private def p38841 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4052a1fc8cd0f1150f6387870d1e863d442e893331e994ade3518713256e22d2a1dc7790e7550e69518888a86f50ac80c54358b4e4ec635193b1111150ce077943180a202c2a17c8cd0fbd4fe69fc87d4a85b0184a09542b89425042a14c0c5013e509e3c888cb0f0d509604880470161369e388870d0e16369c32d8da4a8471c6c38c882f808e01240cf4763806a1db403b81fb0ef6003c3b1882f07594eb624993aca7e3123c24890148ee320dc06287710f351db63e887d90ec61db43bd883527e150863ca80c4a83f03143c887950ec61da43bd883327e34fc403b541d917620caa0dc24b045d50663ec88791069505e03080631f21505613886850e1e1c2c7cc9019282612443ec876d106a0eb41af93c9204d504e0df81faa75b0244387870d27595046387870b0ac5503e0158232a81b0a24119540b8e1e1c3424784911f964ccc7e2539981264e62a04c07300060512a03c04b25e1501604e829d0f12500e46687f2a803025c9ffc49301b14ff645d87aaa7f71eac9fcc8bb0f294fde3d68144a7eb1a1476b47f78eda1fda9f9c6851ea54fc600383aca7df022c0468f44a7db039c0718ed6a72302440cb93908f4f232c3d3539580e603149ca877aa7d70a349f4c06904091ef645387bca7cf197c61e53e58e221c2c1088bd50cc62f3a9f1c28d277d4f86388870b067e0cb29efc28906654f7613680610e221c2c9cb833506594f6e1468332a76f4edc3e853d9834205129ebc18d27814f5646587d0a7a74f0c9e753d1919a1ee29e7c71b0e2e1c44386826304ce025414493caa79b099c9e5c1c704654f2624e8562a78f232c41753c58f7223343c953c38e221c2c1418343065d4f06388870f02ef024c0bb53bf8e224ef63858332a777041c0a353b9828a01cc3d393b791961dea9dac8cd0f3d4ece2258426a763237c45a53af8e221c347f8c0951fe14eb62308444a757025c98a53a98eda1f629d3c04700f94e9647093a391a6227a9d0c7d9018a1db43cc53998e221c3c9cc4ff1851208ba0fad3a11fe107b60f6801903e94e86388870b273f0d04196539d81264e629cdc1bf03f14e66087817aa72f0a7406287f1272b232c3c853938e1e1c34073829d0fe21d8c3c880c5090e12249c75391809e02c29c7d021266640ba9c6c7110e16034c199538b81960cca9c4c1c5040922be34587758eea22ba45ec8bd0de14e1e035836307714e1600d802f03d54b3602692cca7071b6c46ec7390ef323743bc88cf919e1c4a9c0c0f100f94dfe388870f26fb024c0bd53638942158a0e8d3631011073e0e781d10d850b1608d81d905894dee0528482a6f3057c0c147fb91a61fea9bbc295066d4dd637083ab09d94dce06b8560a6cf1c4c2b5936711a14dc60e58030a6df15a436484d310fe216c272536d8dbe1cea169c2d31032201646f8804a6d7159c9b4c85926cf234c43e536591ba4d8e46f87f8a6370b243fec71326361ff237ac6c50de94d86269934ea6bf050416948b991721a8a9aec7c110b7230c42d47b38e161b9c3a847778eee1eca9adc875110a2042436c857100f237c43647738ee6201c169535990ae218e46f8862a6af1c4417f8301057e08b29aac7c126a7230c3fe535183aa0a2c116534f8dca14040a084eea5831adc35492c0a69b0c34398534b851208aa9a4c28704594d1e39b868911ba237c45544cf8ace2304461887e898b131406684cea68b1d4c38153438d9213dc26984e2a683005c016839ea67f07240e3932ea67b0bfc9978095038e0a24116533b8942156a99cc32505fd4cde03280f300f9020e032841101054cd6085812e8aef0dac2bb5333812e126c1b58448a6634cc485483cb21451c263ac8708a6634c9485583cf21410c0e388830706054cbe3888302a65b03342ad532b8e161d5c994c30b0e614c9e06681b0a64b0f841e490a4a64701ac1da407f80ca03c403f47ad914e1eb2990c0d101aa00c298fc6c70b564c76389888d2637230c46a41cb8392072c361531980d6126c1da5317812e1c3498ac49d08914c4e373855ca6231bfc293530f80ca03e4206807ea61b129406c530b821a1372984c54b08fd4c1e24b855aa60b1d6c38453038dd21c1a980c02d026d4bfe07881b0a5fb03c497dc06500f94be607892f780ca101c03f52f5820e04c2979c54b09054bc6032840f01014bbe28e8708a5db1b3438452eb8d9a1b9c38252e98af24b9e24b84cca5cb1c2c38687111b514b8e03280f301014b8603292df8812020296ec0f725b70d3c15552d9850a19f22bbc097093611022b7c5770ade1cc296bc1af03621d742b88730a597025c1b292caa5ab125403583eb06c60eda969c57925a3125c2af52cf80ca12541fb83b6a59b019407a840300fd4b2e22e849308814b2624a83f707694b1e389833711a2234c40d52c58db2146437a52c38a9e0c3c39852c1861a4afe2a78730a57b108c95dc52d25731c4c43692b791be233a319c633256b0a2c11752b3839a08aa958c4230c554abe36286f30b4e4ab645f888b91a6222a955c23f25531c4c3f588b111ad4a9e2118532a54b17ac10644bb8976130c06c48bd917a4a8e46f88dca543045c0ba529f851e081294ec6c50db21bd294dc2990d1d4a6615c831305d108360e6828704194a5e26b852ca52b0a6411f46f18d8a1bc2949c4af096638ca948c3ab07d1) (ReplayFast.packedGroup 6 0xd40aec15d0139555e13e808b034601740628795117620cc387870b1f623dfcaab9559a6c63ebaaabc70f0e161744a9892d31f65506eaa6941b292f50ac9f8541b9f720254a4b831129da068c045805d0e1e1c2c062879111961dec81d9363204140ee387870b28360f441e6903b206a125c2b9855ea837025402e870f0e161c343888077006a00e42b18f0d1ef6035ca0d55558f2a22ec3ea8fb9012a525c7d0831129da0174386871129be09fc0dd823303f2008401582cf2aa7051c7a05551859e4ee2aa7c26f04f23e0aa88cfb12a2e5442aa6c70f0e1612942b1554b8ba24e82aa4d4fd2a65551e2fb94cb8ba23692311c27f2995173e31192b68b97173c2e592b6aa8b1b9495b4421aa7a0274210815d82ba0042a81c2392a05550e385870d0cb24adc3648e66aa834f0c7fc5503aa0654f27efcff5065e0cfc7ef5529812e1c3c386849301f654a4224500183ea4002a7fc05d2042404401d94feaa7f1a147d2420b80d2082aa9ec0350141507e2e8941eaa57038ca95553b819a0aaaa9cc6851f9554de3bf87e0aa5f0174385870d2a5d54d6071848d29e554c6243805d06be54c2a99c05d2a630f341d64ef781c6037477b550faa1e0312a97d483274154b61998ff6aa574f0c7e5551f8e1a1c4404a823300421c6c38b870d0e220254117823301b2071ca8f540980ba06e400781bf075a50247ca546b893251aaa94c02301b1549e11b9446aa4b0a441995523893e19eaa90c2910cf5547e0778266aa3b1c4404a870d051608cc017870f093e1122a8dc5bf2741544602e870d0e223ec48138095292e0a2c0729510aa3309a433d551789325456385870d2a270a2c33d551184660f347ca81c704f23dbc06280392a1f1e543bf8076aa1b15fc266550b9e1a4eb481a55099e82400408282e502d11e6e3cd80c4aa0f22ec3b35505a9ae54129c7c70f0e1a4e3aa82cfab04ee4002a81c44b088954061e6814f00e953fe1e38076a9fb16fc10554fb8032081aa7cd47728ea3d52a7bc6250859535e13a94d6a9eb1dfc42954db8e161c34a6d442584ea0b94006800f02d2109410c54f387a6507e02e941ea7e34fc4810848d205d53c63c880c4a9df53741378faaa7df4fbc7a281bf274153b6a76827b04fa3e2aa76cfa104f24002a75c70b0cf54e869d081fa916f18947d547d991a622dc351478d8f1a1f62a74c3151755539e0df82e5046a084aa6ac70f0e161c44a6a8313062e368a6c4c70f0e161c446978dcf063a3622a72c363073d538602e94e0a9c71dfc3fa407b80ba01eaa70c03900e5537e7dc94bb1ef5537613a826b1f7d536e2f5867ea9b3017401d83df00e9535e13e8fb8a81316fc10353b980ba502443c87d903f2002c00293b8a81301743c187af28114fe69fc81fea9ab1c3c38587111ade0c5469053cb846a0a8a3f1c8790fc53d8638687111ec23e9404a93caa9a7534c7aa54bb838e52eaa69c2e51f7153461a082de905322ec41454cf838e098a41bc817106d533619f82aaa99702443868711049208baa64c1070269531e142867aa5eb065c97a5427a84e0312a62c0510496530e0e381eaa9831e4c06253c585ca03149e28162a97f3e941728fbea97b0254a4b5499a9320ceaa5dc70d0e2202541238230a973017406e809d00ea52de3bf878aa96b0b9410954b389ae14baa46c069291952c60468212a95f0a0c12f54ad8e361c5c386871104ce0994a55c27f0465525e3868711292d202e47088d3101552a607b82aaa94f215440b878ea94b01ac24a83630769528e02a8134a9431f8c3c6c8790f19527e07b949d85020aaaa18c09101da094ca18549ba7863d1aa4cc8c11039525e0e68287046552562b2855ca9270a0410254918de6523e38988bf11a623429ddc067277552361409388a9172384437c8d310dd230646188c08f331e6406254899e924e6479954778e1a1c445e8870b187a51dc18e8bbca90f21a444288e6a8ef1c343888bd10e1630f436e873b11c2234c405947690b3234c42c52e58d960acc1644d35866a1c343888d35290e4b9269ac70b0e1a34d4189831d1bb934d6385870d1b0a0c5469a5487862e3492a42d413290716fc33a54818dba1ceaa3fc2b3058d51f67fb848f200151ee049870d0e2208c40c8c02b26fd05e6049870f0e2200d401b8efb1e3604240c88178a8f30ae418e82eaa72303ac9c8547785d60acc5d2479f8f3e23343be54759e8a18947a85473894a19eaa38c49901b151be252855ea8db0a44a35c70b0e1a19eaa23d447277f0a449df54578e220cca9fbc067028d19969fb80610f2e1f5c06286650401511ea2381f50e1a515a3eec8cb0fb9511e3858b8e9ebb3d74a238ef2a8d303a403e54678d0a409a041c04b01054f9e06b8332a7bb1c3c3868fb126663eba3b4c06104e203143ca87690faa1c34385941327ba16fc9f293e6a8cb174461a865b1871518e04a82890e221c34117823527b951860df85d10401517e45d87d4a8bb3cbc7898ebd28b7053c0a2545981c6037c75554578cb62e2a7aec23d04723d723bfc8bb0efd5156387870d1da64ccc767544380c2510aa29c6851f3151463128f94a89f039c062480991be2022a26c0f90afe06daa25c0e301be4fb49d68eaaa8931c3c38680972666111477f84612031511e11b8eeea88b012403f5443806e01caa20cf950ba2)) (q (ReplayFast.packedGroup 6 0x14c05954e79f5e188c1178eff046a0282802c279019a0344045844b089a113c8028eff0c46014c7d794e70169550602e800700ed54e6a7b844f2a5b3dfc3118ef0aa3317dca85c5d11cf6196c73b54659df6188c7d5543781aa052a2e5c1a302ba022c006835f02d20b94a88415d8b96057407180e51fc64f0caa35415a8da40020aec70f0e1605742b14fe38e1e1c2c7f1538d8e161c34a8c4fe3a5a63fe27efc0ed2ab13ea6387870b25a655026ccc70f0e1a173604b844885cf4e3406c41618e161c343888d9882bb172c25084a520020574a6d81610d0a3f120b0c70b01ae1c442e584a11fbe05762e584a52002128424b86b70d5e1c2c386815d1ff24f8c7cc85f728c905762e584a520020b9c0ae93e30d0a3efa0aec4a5092e0b9c2e5900102ba09dc1e6849d09421214045805d0d6e1abc385870d0e2217dc2e686250b9203140b08d999b4e197c6d445cd80ba3f2ca2094148b931e5445d88331b3254c2173c5cb093a0b9c7fb93e11fc50b9e17385cb094a40040ae8277019a035c045870b0e1a1c443128da90b92197c6d245c98b7e54c441882a7119a08d43ef821685cf127406b85cb0e161c44a9684850116172c252900102ba09dc02e8161018a1e5445d883305ce14aca9885c90b9a197caa1415d8b960574a5e93e31f550576252849702ba172c800849d0942121435b86af0bee3dac21081611b4e36662e886851f0510866ca84212a713656138827b1f0505762e5815d297a36620aec5cb094a400424e84a1092e1adc35785f702ba3a846c98d950c4636669e18faa9b2b172c9e18efa9b271c6438b8099089e11fc385870d0e2236546cc86631b2505762e5848501ae022c385871102c2057ca1b900b02ba188c7d5832f067e3ea20aec5cb094a400424e84851de6057477854378b961294800849d090a3ec47ca815d84f60572805c035089e027c3c488cd10a252522e5c70f0e16172c072900b25a650daa7dc2cf0c4a3492a6dc49709424062805c5cb01ba0394aa5809101c6551ca9f82e501b601b438786b70d5e1c2c3868711075253ec2af95590ba6536ca8585f7275a11147cc84670aea174480584151b1d5566034828101b153ee24e94faaa971c3c38592d31e0d536e387870b0ba64b4c81390350c4a536aaa3c70f0e164b4c7e7553f8e1e1c2c969951b9e0e188c7d954fd9f72188c78654fb8b96039406e80e3092e525c8138fcf1e0e188c7d982e50c4a1c343888bd083831ee43ef883f0381536e1d486b70d5e1c3438895471f31402e1e883c72015172e387870b2792172aa63c3d90969502604b870f0e1a11241b28023088a1c5c140952901b203b497945cb8e1e1c2c2e59029890a158a752c28f29b5174e385870d298d172e2e582750346022c02e870f0e1603143c988cd0f721f7c41f85d32052070475250298ba61c3c3858e9d0ac53c46385870d1e213a7e02e951a9d3b128425290208ba71c3c38585d30ac5227e1e883cd205215cc81345d38b9609d404581a300ba03143c988cd0f721f7c41f85d30382227c0348795117620cc17280d7092e409c1e69409042608d4a9c81c3819a035c15341c185ca09d40d1808b0e161c34388852b084a18942148219142a085c6d4844b001606f40e181c1046a1cd40b1817d01364adc74e8e9f00a202e244fc5d30cae0ea42e582750116068c02e80c50f2623343ef82e50d6e1abc2fb889f1d4351046d3489f8cae1abc1d486b70bee0b9413a808b0e1a1c442958625043236940df81c30382173475092b68ba71c2c38685d3113e40bc2528f11851e19ea44fc70f0e163c44a7d45d38b9609d404581a300ba03143ca88bb0faa1e4c46687df05ca1c2c388953f1f2a06fc10c94130b16189c2e9889f11a6238439b8bd4a9f701a42e582750116068c02e80c50f2a22ec4198793119a1f7c3c888cb109e0b94387870b0e1a1c44a7e9531292a16fc2258423089e53ec50a82170ac608d406684a5016a3c32a9fc5cb04ea022c0d1805d018a1e4c46687df0f22232c42782e529fa1c3c3859495084608642b181bf094a3e82a7ec70f0e16158ca4bc497094a40d2a4ac70f0e160f34a4a84b48b97172c387941b8e164f222e5d54d292e506c13e81a301160174387870b018a1e5445d88330b9652f47d895591ddf52f4a0884971dde3daea9f8fb29ddf0a04a5e8069092e3ecca7e95308b97506c387870b2aae3bbc2e58ea5a6c640522e5c1a301161f2429585ca8f931c3c38593631f21172e13e805d018a1c3c3858f11012a1c3c385870d0e2208bc11982350372071c9b1879511761f543c888cb0f9209f402e8ea51ed600e40f181fb03f20ac42e54eef812a09f404581a300ba03143ca88bb0faa1c3438883a908423e54a2081fb03fe06e416782331e72034c0a5442181160174062870f0e160d7c2108eef1e23035c2b14eef812a1e4c46687650116017438687110466006401581b9038e3d6401c8011020204d47884421812a0174387870b0e1a1c442e8856301ae08cc0dc93a082bb0254045805d018a1c34388827f2976188c1178233046a06e40ae942b202a1e4c46687650f22232c3c3808b00ba3dac77f803908410576045805d018a1e4c46687650f22232c3c38eef00723dbc7ca8ef106be05727b7c05d2a953bbe3c988cd0eca1e444658787011601747b78eef06be) (q (ReplayFast.packedGroup 6 0x5a407e87110e1e28143858da300ba504c32f81472a111f262e584211eb2022c02e85c929da03143c888cb0ef610940ae870f0e1a1f247fc8ff52a823e2c7d5806b2666547c7fb80cb0fe24b547f9803b1f211fc60628793119a20fc35b86af0b7e17bc9d083f51f591f262e587c90b9610847ac808b00ba1724a768f6f02ba1c3c3858ef1012a3a7c3f880d301ae16fc7b0865f18413d867b7808b00ba03143c888cb0ef64e3c8108f611f2301dc1df83ba9de3172c2e48fb927ba107caab47f1812a03143c888cb0fe21c3438893a103725354118823505393a7e04a8f6f0e1a1c4481d4d9581de02c22e5d41102ba10842e484970d5e1adc1d485f70e1e1c2c3868f992a1640d22e4c4211eb21094045870b0e1a172c80885c929ba3a7c7788d951f153bc6045805d018a1e4c46687df0f7210848088f6f02ba1c3c38882e5141205a40b3800b02fa084c11a8239046e54bc7784e9f88423d6404584250b9253742e590110e161c346ca8f988b9310847ac85cb20221724a8a8faa8b933e442108f590b9640447b7826f2a2a4f747bf85c9077e022c02e80c50f26233441f842120220574385870d0cf619d40658e9f1f5b132400793b29eb3068c7f145cb8b963eb421294dd1ede0574045805d0e1e1c440628793119a1ee43ef938d1f160b94504816902ce002c0be8213046a08e411b8ef19de250cc7ac538d8f2a22ec3ea849900ba1c2c38694849f5b10840ae870f0e223bbc7fc45cb82ba022c02e870f0e161c347c884992a2e4e347d581a3018a17243c983bf078e23347d687b9107e4b2c2e5867b2a22032c213844b09913e467b784210e1a1c447cc8fb31ff209e404a828b045e068c7c85483892a520c7b58fa4a9070a24a8f5409a7c63e0ca738fd89edf1094aa384218842122424584872a9a4e3a7b5c6251839108621094109ec3022c02e80c50f26233441f87b902ba00cc0038003006a109c0b28f6f1e1a112c0be8235017110867b0954d084212847b5503b845e3e4611a8f6f811601740ae94d5272d3dae34290209ec31094210942b1f893a862528f109b2b06fc74f867488431084a0845c981161c2c3868f7f2906552a210c42502ba1084a5e84a527c636542e481a31ec117260ae8425084252f425293e31b2a54141e6808b00ba03143c88793119623343bd87b90b923a841728f618d0a4002750c15d011601740b4800300ed3656387870b0e1a1c44a5f95191fb117267d286851f71108621284a50842068c80086851f223efa210c0d70e161c441998425094a3654210820f0116017406283a90d5e1adc2fb83cd1ec23e2c7d0849d05ca17247504f61811601740628793119a1ee43c888cb0ef605740ad954b00ee1744001900129a605a26cad4ed1b2a07d2210c7170e36109438680d701a21c4425384a51ed608bc11981c704ce00bc045805d018a1e44465877b1ec23dbc210903a9edf0ea4387870d088e119c34294fe9ed73dac7dc4f619f063d847ec81bb1edd3e4638580d728ad3bbe1728bc8884b3e442128eef2a923bbc2428281075212347d495290ba64fc27d4c70f0e16409ca04855e9ddf1214387870b0912122c243938f0abe3a94a049014884b109477781a31f513bbe77784252a93536ca0855419ff212547fa50118932128c80c4eef9f220a043858711066650442128f91297a022c02e84a52a0a031477784971ff13bbe3c988cd107e10942528f9102ba022c7778497093a525c4199026884b50447c882810e161c44199842490670d7ca7b4425906610940d19010884b20cc212901189423fd2212cf91297a1294a82808b00ba0314419815d0e1e1c2c3868711084a404417295199b42196c6d1501189423eba419cf911066068c0d095191e6520ce7c894bd094a54140ae808b00ba03143c988cd107e20cc800849d1fee0d7c80848339f2252f42529505011601740628795117620cc3c988cd0f720a04034815d1dde0b940b4800d2a913bbe24e8795117620cca5e95551dde3ec2a9cc057026154660349493005605329fcd3f901894e6e139939a9f234f0c7c84a6d8e1e1c2c96948b78e1e1c3404a88b714d9539e38786b70d5e1c2c38683a92a315256387870b25a640627c8cf912822057438786b70d5e1c2c386849709421294a4b94db2a323e627c8cf91090a50427c8cf911f161c3c385856302ba022c25084a5093a3fd48008ff70ba20d7ca9890111062507e466883e9f233e4424284890916121c2e9938e9f231c3c3858f910ac5401604a827f01b1111604b84449f23068c0ae808b00ba1284252849d29da03143c8879311962334427883f200a3e447ca8fa106be54e4a4a50058116068c02e80c50f26233441f87df0f22232c3c3849d0942035c068815d0e1a1c44a0f83cd1d3a4054802842b084e189400394e6a83f022c0d1805d018a1e4c466883f0fbe1e44465877b0d5e129435b84a10bee127406a815d283e40548029541084d507e04581a300ba03143c988cd0f7205743878711283e0b940b48d9f01fa04142e89552a83f022c0d1805d018a507caaa554b80ba03143c888cb0ef601dc00293a0aa8703dc0d85011a9ee109c7d5844f0c463bea212c793119a1f7c3dc81a301164e3caaa84250f26233441f87b90346121406680d102ba022c9c79555084e0b94225844d089e059c8088f0d02fa) (ReplayFast.packedGroup 6 0x1c44049817b003e00aca3b81671f1652f47d58625253e40020b3c08f028e0b9ca448f490e1e1c44049817b02123c6c0a793c102fa059c74e817928861df446687891fc64f5c77d844f013d199624f8f1085cf1c3ca0d82e6876b1c343879333028e0174385849f2a3a3664016836526fe3d2c7a38f4d1e863d1401d83c701c601dc3bd88cb0fa25212173c14728ee553417394bd0f2a4e646ca954d05ce52f43ca870f0e22024c0bd8109005a00ac0b38e9d2732535c332805d0e161d8c80a8f391e3e3ec401b814f011a1dc4034805d0f22232c3bd83b48ec7553417394bd0f2a1c3c388809302f60424016802b02ce3a749cc94d70cca0174385808f0ec61dc681480c48ec7051ca3b94bd0fe201a402e879111961dec3b186251f5e3c4c01b814f076b01d41df820501ae0ed23b1c79111961dec02e8f2b006e1d8a173c6650e1e1c2c3d5939905ce06949b18f368ec7053c0394665aa9a059c0a394770cca52f43ca93991d3a36543ca870f0e22024c0bd81092732535c1d493f100ba1c2c3b88fb11e723c7c0468037029e03143c888cb0ef601d41e6889f0ec6157a3b8c70f0e16158ca6b805d011e03143c888cb0ef6051ca3b93990e1e1c44049817b02124f040be84970ec61dc4805862514091fc63f88f409d3f3f2c7d286251fb11996aa681671d3e5044332876285cf059caa694ed1d3e1c3c388809302f6042407e802b27323a7438585630e1a1c4406b823305cd3a7e0a3870f0e163d547a392d327e53a769eb8ef688571c3c388809302f604249cc8f131e5e10ac7bf4da3a9ba53bc7d247718ee201747898f2f1f6600dca80442b829e510a0b3c14728ee1c3c3868711116610ac7a49001012605ec01681670c4a367e98a8ff682cf10ac0b3827f1f5536269eb8ef28f57051ca158f4c885710aca084795828e53e2215c42b0ec7035c068814728ee1c3c3868711092e525c24e8f53204e05ec312802b04663eca215c76301ae03440a394771d3a50ac24e842b0c4a4052173c485028e51dc02e82e7011a03143ca88bb0f56367c3128f951e72362478f4d9f80ba3d047958d891f410b9e24280d701a2017403682e71efe3cbc04782cf018a4feca2e476391661d8c33280d50e1e1c4406885d28ccb1c4406b870d01a21c3c0bd802b0466042407e9399028e51dc24e86651b2b06947a08f390fe318947974665a9ae0394242814728ee017433288b7011a03143ca88bb0f561fc402e85d11e823cac6c4c2cf28b519961d486af0d6e17dc072848501ae034402e870b02ba40bc7ca82e71e723c7c0df808d0cc928169eb8f0c8ccb0b3c0a786651b0122de7dc85d11efd1d8e0a394771eaa1d8ca5e88b68ec7051c7aa827d079a039424294771e8617443b188b7893a51d23b1c14700ba188c3b18eea91671c34385828528e520fe07b80d88ee3051c06e80e51e0e4f5c7a945d382f600aca4945cba78e1dea2e4c4990ba5059e0a3870f0e1a1c447a48fab0126059a215c1470e1e1c343888f4d02ce3eba173c1470e1e1c343888f511f62059ea07817a82bb017404787712a61051e387870d02ba051c06d80e301ca059c2158ef71f9e02449d6952b05ce07d4a0494831f890b9e148849905cd10ae9e181678b9205740a380e301ba03940b3842b0e1e1c342e58efb20024eb47b58ff68fab3e2c800870f0d6e1abc38685f71fea174473b47c99166208c410833a8b971c44387815d1dde17260a380e301ca551c0a380dd01ca54fa215c70f0d6e1abc385870d0e223f3c7fc90352a360b946d08da30c4a198c8138d9f266612747d485f682cf10ac24c85d3028e038c388870f02ba03940b38eef1f7d10ae0a380e501ba038c0ae870f0e223f3c7fc8eef2a351086a6a8d88828f5534536814708421c3c38690350922123ca4a9333204d1096a058fd882cf3f3c7d2828b2a3d051e0ae814702ce07d4387870b0e1a308432d8c1c82cf1c2c0a3829128ad051e7b78421084a0574045805d0e1e1c347ac8147297a53bc0628793119a1ee43ef883f0b92172c50281671ff240047fa93331fee22dc31294f708560034007844b02ca08540be823504723bec07780b682cf536ca778f5901161c3c386871105ca3684504816902ce1f24005810102fa084c11a8239046e51243ea862528564052502c5cb0b9210847ac808b00ba3dbc2128147297a53bc0628793119a20fc3c888cb0f0e0574387870d140a3fe480088331fee025c9d684932a063bea502c5cb0b9210840ae870f0e160b9496987c88fab3cac7868f7b00aa36523e4c70b0e221c3c6d1870d1b42196c81a467f80d20fd42f283ba8b97051ca5e842114da3eca2e4c4211eb2022c02e8f6f084a051ca5e94ef018a1e4c46687df0f721c2c386828f0b92172c7fc84990cfe3a942df85e11fea53cc7fe45cb851e10840ae808b0e1e1c441728a0902d2059c005810102fa084c11a8239046e51ac7918f071ee63c4402a80cd0161172614794bd0e161c347d984990cfe3a942df85e11f5e53cc7db414788423d647b7815d01160174387870d0b9253b406287930f2a233445d87b90fbe20fc3ea85cb0f92051c7fc8ff51f1640049998ff7282653dc2df835d25aa3fca0a3c15d0842536ca768f5901161c3c386871105ca36840b4800b042608e4a2481470fe351447d0414788423d64045815d05ca)))) (q (q (ReplayFast.packedGroup 6 0x52f4034871b0e2e03dc3d1948d0f564e9c13247ab81ee0a0415347a381ee0a042e782aa8f2b00bc1d245cf817e0d3c7624213838a07c20b3c0cd0ac50316062954d29f202fc3d58eb2829b025495a40c5829a03147df954d20021a147f1416180ca012c04040c5829a1c3c385954d25a603147e59467205d03160a6954d0e1e1c2c96980c502ce05820e0d2d3052505e63858179062a355a0b0c14d2a9a05840e0870f0e164b4c062829301e2019417140c5aa9e068c0458fd91f4240d4030848701ce03143c988cd0f721f7c10980bf0f563b8a109c0bf1dc603c40d1808b1f72534c0df8213046a08e47869425272205f42e78f2a82c31c3c38592d32a9e068c045879502c2059e3d1829300ca059c17380f100ca025438d87170e1a1c443f841618116068caa787950e1e1c2c969816128a61c3c38592d305260b9c032848f066a068c045816700c21a1478387d51ee50a4e05f93f482c30a4c05f86b70d5e1c343888ec11d3e52fc03280f1142a03640b08797894217da3cac3350e1e1c2c96980bf1dc63f647d0903501e20b9c24380e71ef61f443cb8f0d046a08dca128fb903561e542af47ab81e2019404a870d0e220b9c3d5807c8fe3099c118801900f91f5611e80df272d1f467bd80df047a1e5a3d1c095017e1c343888ec101e20b9c3d187ab8032011ca5682308f4702fc97d8ec08f2f3e8403093968f2b018404a870d0e22035ca4b822f046a4e4a212c0950e361c5c3868711279a08ba0e0d54f0e1e1c2c38687111d3e3e0c7d294bf084a3f645088da91b42362c18b81c1119a1f4ca1594611f891e4602392fc8ee31e5c0624623890e513a2e7c10102c50b9e02592fc82f31c3c38687111a4a34842118d1c829b50ac0bc80950e221c3413f8233004202fc1738eb301e603642e78f551e863d447a486230e321adc35787170bee3d342e8814d1e5a0b3c3b8849708fd0b9e2e7871102f21c3404a827f0466008405f82e71d8e400407980d90f2a0ea43c895410d023ff23cac179041e0b9ca3294bb1eca00fc7c580610b9e51f47fb808b29da1c44386809504fe08cc0dc8ff506be05347998105034200443b288cd0f2603140708fe285cf50ac173479181e6008400c83fd010114ae07d849501b10b9e2e7871102f21c3404a827f0466008431187190e1e1adc35787170bee05343b1847f05ce3a9c7ca8f39205e51041678d691afe3544215c4d725790b9e38b87190c4611fc04a94bb04fe1c34388822f046a08cc010808b034610ac35786b70bee505c0dc820f0a561e443ca82e71f111e5638b871908fe1c2c1678f3b1dd23cdc2278d930ba20c7471e47918c46083c385870d0ee21e54a9687911f311dc6387870d0ee235a23cac70b0e1a174480c8eff0f23113c6a986631aad1dc66bf84231aa114ae0458f41206a53f4a6f9021020a14aa3b4c4d3256d10ae9f89417017e3b4c215876381f61cd624b80d8829b1c440bc870d012a09fc0a682328b9f05e4252870d04fe53aa295c35f007e113c07080a108930044a83878a829b00ac010814c885702fc75d8ed71d6e3aac13c803f089e03841dad427014105e6a15817885cf03cc1a782e385ce06ba0bcc2e3116653e435780bf0d6e1c3438885f702f23b1c7fb8f8b1fea400403280f30ba218943ea8da502be2dd4173d42300f905e635788b30d6e17dc17194f902f21c4417282e71f2a3ce48179441059e348a173c2e3116653e40bc9411092e0b94173870f0e2210ac1da8d2088571abc35b85f70e1a1c442158fa10c4a34d47c4834f1b1510ae3868711059e3cdc7a087f129950ed606680d50d5e1adc2fb87190e2e1c343888d251a4618942118fa1204234742e3847f08f240fc02392de85cf02fc38687111d763ac4a7d8ee285c722cca7c81790e1e1c2c7d58fb11efe3cbc16793631f723a8c38786b70d5e1c2c38687111f5e17dc45b8d231ad236046bf82e30a561cd42e741f580ce052400b938082f350dca084167808e51a20a3c285055502fe385871102ce4f6c0b3870f0e161c3438882e7012e02fc0bd802d27ce112205fc167028e1c2c38880bf27be3d1205fc179028e3d0c386870f05ce4ccc7a6841f076a030405d80bf02ce51dc02e86b70d5e10ac0fa85f7287a4f945c49413279e1db49d683cd1ea510ae0b3870b0e1a0a44a9142e782ce1c3c386871105ce024c0bd802b281a1c3c38882e7012605ec00b802b02f2059c0a3947708563a7c9eb93cf288e07ac7ae465d914e1e8a215d3bf02cd0b9e0b3870b0e224f7c0b3870b0e220b9a1dac16708564f8c1da442b8cba059a1dac42b012e1c3c3868711076a05ec016844901ae1dc21dac42b02f21c34387933302ce051c02e86b70d5e3d0c7a68f4704da0ed40fa85f7092217449f7898328c510ae0b3870b0e224f6c0b3842b0cbb19749e18e9c8cbb038c0b38147293510ae0b3870b0e2210ac1348332885710ac0b3814728ee1d8c32e81f48ec710ac242946d02cd10ae0b38771051210ac046808f1f6110ae0a3947702f2059c3b1877105120a4474f81f500ba03143c888cb0ef610ac31287691f291dc638893bd02cd1d8e0bc81670622051c7a38f511e861d8c242848f28291d8e0a38f51011e059c385871128c60b9ea92879482f34f0c0b3c1470e1e1c3438882e71e92024c0bd802d1b3e051c1738f490e1e) (q (ReplayFast.packedGroup 6 0x3ccc3f04fb986b60eb27dbc0d706553ece24b83bc84c3128c06c425d84c21cb412e4fb180a203ac12c819b01613ebe32587309f5b1d3c7d5c29106613ea61ca864f258216d27d2c88510353e8601581369f331dfc0394f9586c60e8a7c8c64d04c53e2e04e94a104293e0e1a082d49eff54dc03b4f7b8e260da6410833886cf0da41b386c29ee7014412d847701693dbe37e82d69ed70a443a383309ecb1d4c9754f618af61cc23bcc7790e6d3d76078804925f53d4e46a8f4b9106159a7a4c26d1e8f037c01f823d1e453d0607c84c69e77115479cc84d11a93cde26a837d09c53ccea2f8f069e5f1bfc30e4b75899a2dd42644f2da8320eb2795c01b26013c8e0449404876b02241da4f1f80c24e8278dc06127f13c4e047953482bb12340ae476d80c61db2788c08d2969237e07294c69067023c41948db80c6518246cc0892971235e2fc933091a71c4499e48d181ee06d2295c06b0a552336244953291970224a9e48c380aa07aa45dc3e3264922e6388933891631c3c98b48a98d9a4bba03bc05d00ed01ce02e807280f3017403c407580ba01d22d4c6c70b51058e045816283f301840fc40a18112028210ac08d04290596045816482d3022c0b443ad80c60eb204ec089013910a6047842883fb01840fe420180c208020fdc06103f507fe03081fe828b017c0a24427811e109a04fc089013d229e258845485971b2c16542c98d960b22166c6cb059913a636484e889cf1b2427344e58d921392163c6cb058d08660468218885b023c21646f38d8a1bca37bc6c50ded138e36484e2842f023410b45ab8d8e16aa2d2c6c70b49169e36385a680fb019c03e48a3918622e2433c8c310cd2236461888c910b234c468484991a621223f3c8d30fcd1d9e45d87668f9b22ec3e647a191761e8241ec8cb29e11d8646587609047232c41e482190462082409c8231025200e41188028fdf208c3f747c790461f1a3dac8230f69220e442888290eb221443a4869910a21a242fc88510bd2136442884c8f8b22143e2489d9162228a44bc8b1112d212e458884a907722c441d488f9162223a351c8df0d45226e46f889c912b237c44a4817902e226a42ac81710a920b640b882c90f321e4454489990f222623e7c8790f9d21ae453886a8ecb23343b24827919a209a3e5c8cd0f951c4e46d871291ab236438948d191a21c4a45ac8d70e251dbe46a87128d4722d435140118ede00423b5c76b00211d9e3b380108ecb1d9400847618ec20042786c2e5034609d41904f0780c24e6a77fc10500be4f6233fc4950cfd3bee03494929def1b2ca3f4ef1812a4d42777c09526913bae04a934a9dd31b349a24ee38aea4cea384c6cd0e113b7e36693029db7015499a4ed78d9a4c12769c06b25913b3e07c92e88883025c22040b9812202e205ac091016916de36785b69d9701a49524443812e110a223c097088d19063868640841301a4104420780d2081a119c095046508ae04a822a845b0254116422f812a08ba763c095256508c604a82308ea31c2c3a842ff8e220bfa380c6cd0e01191638686448a871c3c2a14633812a18ca1dbc06b076d021603280848167024405940b1812202c205bc091016d16d636785b48b7b1b3c2de45b98d9e16e22ddc6cf0b75190e38686428c8f1c34323463f8e1a18fa040c06501011c0e36687028e0f1b3438347058d9a1c12180c71106010bf638882fc9d8b024c9504175812605d20b9c09302e50ee603583b8877701ac1dd4ec1883e1e4a3d1c0950f4502fe05f94549d7b0dac98c4ebb80964b8a75bc0f5280d3ace02692f8841b01a41064eb1817e3b8a757c0bf1db53aae05f8ed69d4f02fc7694ea5817e3b3a751c0bf1d953a8605f8ec09d3f02fc75e4e9d817e3aea6d4c0bf1d6d369605f8eb09b4302fc7574d9f817e3aaa6cac0bf1d65364e05f8ec69b1702fc76f4d818eaa1cc269ac64f0e6134962cd80309a4711c426447eb91621faa68ec0e328852dd6239856e8297019c0a54a118ca6097a3efd4030fbd28162bc9306916f065c0278138916715d40d8489f8aea06ca1dec06b077921162ba8560902b4c9c2b047f190f220523eac7210e5e0d5a3dbc1a527711e4e9e180c48f13205c422462380964cda03ec04900f9174e3c3817b91961eda0bcc08901be08f401f809c818b05e40628093017e1c3c388817b003e005c9c08ed31d8e023c9e0818b02fa4f5c9cc80bf0e1e1c2c7608eb128b23aac757826f00be069401e85d3013a1e2446687930c464b4c76b45d3817e08d411c947b1d790816034802b040905e60bc8069018a024c38787110ba51f4613280ed05551ee601683a482f30314049870f0e2205ec01581790f471c3438894aa82f31c3c38880c5012605ec00b801f01ee02fc0bc807d1d8d05e63878711012605ec00b801f01ee4f5c0ad9477273205e403e84208d4f0a149864421817e3b120bcc0f7069e01f421080bf0e321c5c75d8ed31d623af416784230c4a05e477185c908fd05e60bc8d2a85c701a49c440c5818a01a43dc86a701e20b8a353c7b901e203143d180690e361c541ab808500fa00643e880690d4e1adc357871505b60824308870107f617b20a4c06902911f463dc80c500d203c403e8019253d1ee63d180c51d421ee23d5c1c50f551ee605f8ec10e1e1c2c0e08ee28f570a3c9f447a3818a) (ReplayFast.packedGroup 6 0x57c0a0910692370ae440286e526bd0bae15c80931202246c164815f0ff2441c8888809059e0baaad5c097012656ac2a184d12b4e23e2ad6c80110be536aad5c0c70a8a06c2ad4c4d309f61392ad3c6e5028213ec09184ef26b21392ad2c4230c59568e27295a18592567e4018860ab3b005401381eaab3700949fb5599910615aa2ebc5d70d85565e45a87750d1156569df8264915f22bc45a5593916a223c2d25591913a18a29e6c48d2799563e00a802703e15636a198628ab1722d43ba868c8ee71dcc4715589918e4a72ac3c4cd08fd5616159931aab0700d403a94b71195560645188e2aaff033c06382a6aafb1dd445a545ba8b61dbaabdd48909c550563629414aaf3014c05a5577981a2fe41bf8beca707198c9c155758422233c40482e8aae7074c0ea86c28e2b1c8c38e8715057e1b0c0ea932eaae302341358798aadf0714103556da92e0c3c059556b81f6132a99ac363266955a60dd81e2aacf03b412480b4aacb0be40b955638db61ce2232c54b08ca1cc2ab0d24b07b24972aafc4a30775557613f82a6aab71254264555784fe091caaac1c70455554e141834306554a3e87d803d228d486694792190ba24a12aa7c4d50a5d55362c385a8aa93542c06c8093265d551e227844d217d5506362953fa91e4a72a9ec299258d54de3458775118954d68638153215d522ea45852eaa67191c3258440aa5f053c0aa918caa5b0b54382552b81f203ac86251b1a35e46c42e2917aaa5300d4227809eaa3f0f8c1ec91a4aa3717ac1035519834204140b1551789aa4af2a8ad4b70139544644188d4a607037401a92ef0af2131c0be93029fef010c7fb550b812a0a2406c479f87ba138403a879f025554262b8819d0369541e08a937caa0b0d8c0298477016a19441d2550380b216cc0f847df84d60a743ef94b0aa0316ec3278651017153fe13581bd046e0852a7ec4910b860eb2a7dc10f27ed52b624d94aca9f30be4144832aa9ef0be477554f38c520c4410782fca9e321d44738873113a196c31386970e6d095e12b82ad81da02d2152c2ad01960a92a77cba70c0a2e82a75c85725461cdaa73c65f268f12cc9a354df89624d1aa6ec5850b4d536e26984f509c9225644a8888a9a7134ca6954358b0a50d2a6bc56929ab220c47354d389ea5204272885b11c5532e3ad8730826704e400b8132a98f196c39c54bf85120cc2a5dc6c9116952e6252867ca96b03bc26554ad86d60edaa55c7c7030d0e9e36588b4873b0e7400d83a6a94322d43ba868ea93722943f79294a92f03bc05a549580a6119c1b2839ea9270ac440182c6a913217c46a548590b2222c2d2869d09c5520e18a82eca8ff02240469440a8fb233c44d862aa8ef216c2715475916a2274316480d901a4d4c972547384460c0aa36c65b0c5551ae2c7863ea8d3226c423546790fa159aa32c5930061518e3408736a8c3217c46386f4a8bb022c04793f309aa21c4a2dc85b09c9516636986f4a8af0e54241545585120cbaa29c82710a151462c985910061513e35885baa8930c1c398544383520362a20c299048150f60938186a86f13e4a025433913a22d2a15c8090f7d50961118640a8371f1c3895419919e0acc40482eea82b523c378541384460bf2a07c84b10e5503615982eea817071c1165409811e0224a015407811e02349fa5405a91e1bd2a01c4b108ad4fee045808903094fe6a59887111821bd29fac5870c594fce26a8532a7e3212c3e153ef812203ac06c53e5802e07aa9f1c5470a854f7e1b183ed26454f7602980b2a7b711142e6836525e54bbe07c92eea7b350fc41853cd86be0f4c9e2c3ad2787172c03b473581f21cd29dfc6cf03e14ef601d80e307be01da9dcc5950c7d441601d83c7075a172c03a50fda20a174487e53b3808e02ca9d6c65309014e9e29e8ec4a743165433d52e181e60134970539b834a0b3c0a2539981c2010422980a0a56719249594f3384e606fc17282cf1e654e4e20680849e5f102c797539181f60a9a9c7c03900ed34962ce8d24a71b14a42ad5389892e15822f4c5e70bd21b0a1b7c7330ac50db61b7836d0d854e06046827527894d8e9db81faa6a315fc262434d86aa0d34398534b892a0eda799cf3304314d2626a852ca68b03dc0d7533d837653849db81f8a6730fec040533781f60aaa99ac3ef076d4cc601a8072918701547d088c286930d243985325806a0f64229931980ea4c5ea5b809ea62b192c322530d8b1e16d2983c285054d4c1603380d8a607112c04f52f986860a0ca5452f181ee1322977c5790369002e172827502f61f74975800b04314bae17281a302c51d8e1418762a5d319f433d92df8b2a1912950c4a525414b2625083bca5830a4498652b589420eea959c58f0c894a962509322a5431d3c7fc529f82f605927c5c03501ba3e2a81dc2b305d140d677b81d105d140be229809ea053032c195502781ea4bc2810c3a30c9e4c2280cc0f9202b15e40db5011892a4c8a5bac2c70ff6206c19b425b81d62dd212cc25b04b21cc2805c809119d40061b193229ffb00bc1d0481783f61f4c3ed8827102e0e3427c860a9ff30a4433e4ff789c204aa7fad33f03d51dae32e876a9fe70d8c1de4fe3837e1f7410c82e106553f660a081f89f9f16fc1de41cb839607ca7e5c77f00ed3f162518363076d3efe35187f89e67))) (q (ReplayFast.packedGroup 6 0x149437f9633214258fc48e506380ce019483183c120cd5a3e1e5968ead7308f4050568b8b1a16d21a8d68b125a0d261a88348ad6f16cc0f756b58dfe0efc29156b3803e4df41848174ad63200c16656af81aa0324a8656adad5a42241ee9244ad5b0f441e19086ad571d741a58730ad3301acb4c96a9ad520f441e6925cad53494c1f19250ad4f5a9c93983e724e95a9e1ee83df25095a961e883cd07a64a22b51c1bf1e3d5a860ef82cd13b616aaa16c2732859597606a80c92cb95a7e14c8960ad3b0694aa8569b8046004c2a5839ead3301ac0329089211a0f2484556918dce1c02a08c0d5282159ae01180130d9e0e8ab2ec46f0991549e02082390769429ea938e9e9d4f3b04753504fa14e11448274953acba254a8fbc02300260e8c327839ea3eb01ac03492112cd6483a8acd1f707c647d282cd05907c60f949425059a4fe0f9c940495392a625e4b48806b00ca4164b4a915907c615d48ad56978046004c1cf56958af20efcb19569192a625e4b4883d1079a15e42ba9160ad27035406484c8ad23598403285750af241741e4905aad1f0f1484d568d8b1a16dab45c0d30192187c32882a6ad13507c3e945f584f255422f8c5f50d6217c2b1cc5b32c713e667cc878aad0f1b4c39b5685886e18fab41c653015e120ab40c35f084d59fe0ef85aaacfb03240db567b801e00149e2506b80d6019c032906b07964192b3cc4b312f13ba63738ee8acef00ec03a838b2ceb209c3be537589a64dd29ecd3d9013d59ce328932aac7f59cc032806b00ce58fc832567380d6019c1f29641235d59c63288730923b12cc48e566f89a6138ab36c61108352dd61588b74a20b0d6c882566b80d601a403283c907c641eab34cfbf058d599ea6e966593b60b1ab31c0d50ac128ce06a80c92cc5243e48785010a0a28ca487c91d09fa243ab31c613099959864a98978acbf209c1c4565d803e004c09a565b819259660db830d0361595e36f9652a7430354069806b00d21ba42f993a10be9595632f8736aca71cdc7a5cf4b11cd594618b936d2c9f0cdcb26c82111d1592e3fd82c8ac6b58d49a756498a9e06c2b23c7310a9e0e7a496c0d301920aaa151c247054523b649688ecac8b15243985643ab3e4b92b20c8f52c7f05044ac563d80d601a4b1dc58d0be558e6009802103e158de26993750ace58d6431887aac67035406484cc92a7256447a895312de4d66269963126b24d3ab18c12529b556563949594ac5f1044042562d84da3c7a3b6c76d03f558ae18382feac5306ecb13c27b03f558961d680c303f53f2e25a8fcb10a5581e0239606ac47121c2268427071258864148840ac3f4c841db561d89460edab0dc5950c8d5866233961786ca1102b0ac53d26f9073e0e793e8ac2702c405a92bf86124afab08c34106960bf2b07c3730d85583629f8576840309cc100560b80ae0e92b04c11327ed581e074808096db01542dd4b55893e18dc1b98442962722d444e8626953f2274439493b91361fe2489c91312762a7c0928b6c927704840938b1292272b645aa812319cd23b64768913024e23fa496d607125a049449d5607824604844df560580d2081c01380d8a36b141c0a090dd236e113c8da56038e220c1439853298eba4ca27d9c4191f661072b00c69f059557fe1c195fd8b0e1692ad1c6990d36568aafcd5f90d3a1a6431395fba74a1cdaafcd4f10a5916a634e84df0b5157de21b8480ab9b1634ae655f5909a2242af9c58f043a1902af8c8b51096116aaf7c7210e3e10c423f48a79e72229aaf6c6590b16189aaf5c30f0ca602bc13155e987220e6401847b9802e1ee2af3c3170671579602980b8a5bf025c04a92deabc70d5c14a868aabc31b2c49855dfa0f248041e39202abbb47e490286252419576e37495d98eb61c0aaebc76f26a60b1a9b1d36300ed57568c391fb059e4882ae9c0d10ac1574642b886309dd569e26995a6a043025c0488029002a408423d55cf824656a2ae6c60f0b69572e371858b256d57261888750ab8f1b24a8855c58b0a1b1c95b50d5ab8a436c22690d4ab8b113c22891a2ab874c1c1ab547786ea51daae0c02727d156fe36495bd89623d4aaddc4f32a2156e606886e70ac15446a888568ab6f1354adac8cf2b67201c29755b1a5461ce2ad7c3850b4956ae42f84e2ab3702440128015012604d40cf54ab8a9e11fa9afc885117e13fc94e51118a1644263628885117e441e36b86f49417142ca024a0381220254131825d0ca2563a4f5c5a713b7223c3ff49c38562048416449b185620b224b9c11b033d24fea55871292631ff477b49098b0e169a400c5f90b6d0bae175830d035620044ab830d0356242248dc4230c4d24260488025002a024c09a819f0a9225dc158891b1212280c50581250592567c48b491b92364b944b9812511f1246e36587fc922f1434480c4d509c920060488025002a024c4ed8905136227c415989010592200442f813513ca067c286854909ca13544f54901824a2792175c8f105d6276c48289b113ca0acc164880110be56a2478c8f11236240409389169237048c09089c291e323c44988125127d0bae1758025002a04bcacd80950126245c50189c30572246a175c92b12be009400a812f019e009c9f4959b2b560bac15c80950126444448dc2c90ff2246c0a0910905ca441a888c0931392) (q (ReplayFast.packedGroup 6 0x114c02080e109f614041c49453096911b627d85010a0e395a1a9c1b1265206ba1a8c0f32c5d096e27c84ff14a1056615892b680e31744b13405b80ce0efc038805b02b20d441e883cd236e58cc0ac805b00e21ea41df835107a2019c1e691b7078e4694b2e969b1e7a01946d296ab07a646ec12d918d08da4374064856f2c7245dc11e81af061e25321a8c06700ca41a41e4969520cd0566033806500b61ea403883bf02b21ddc1a896af20ce4c448354351877e0354064802300261e341df80d5019213341df83c70f9a0d443b8806700ca3694831847706a61cc23e6c0c92c910d461df80d5019213341df83c70ee20f4c1e6806700ca3694064806920c645f48dc90db2c7259f40d886ff06a245d419a817d1e92462a3c6c4c7073e418a3bbc1592cb51dc6033966b1e6905662bf81588b031e2c3e681e482b3019c02d80650b02419c3d4807120d61bfc1e584f311ea262c36b86f1118e1ddc0ac4581877e01c402d906300ce1ea44a98037079a0f4c8dc86ff00ce01a48be969b2cd6008c00996390b0245d40dd904b2316038c13687710b620e8430a844b08ee16fc86d81fb0f1a5ae23b8c06700d245f40328da501921cc41a581af1e2205f43b890daa0c7019c83183c7079a468a02dc4a900b541b60c680b2a0cb13542715051837658b21a9c3532cf93ec69d481fa9edf15cc9c64d238a7e05d268ec1eb0b751ef6a5887e32ae1016e02d8953029e23d202dc07109d601940388953077e032402d909d078242a480a90932c65016e0328ed91d5e1ea41df80c90046004c02d81b1036e596c1a99647077e47da02dc3bf0f52019476c8eaf2d36016c1a9834b2c7d016e1df969b00e201944a9907b215203240d7805b23ee019476c8eaf1ec1016e0be848900ca03fc069805b0042066c0c7830f06124144837822b01c206848409381065642523d4d6952d3212a62ba966088db03540648d2284b75974b3580d501a6032499b84c9099a0a9c236932882e71174264407182e615d40358071077e05ccb57967924a105ce0b9806b00e20efc83d96a880e305cc4a983bf01aa032403580672096419403884a92a5e48cc1f183e7246248d412d8579098d096e03580651d4a096c87880dd08961ea43be94e12c72479a3d4c0dd00d6019c8c4806923fa00dc00f943f013e0284b1c817d02fe479c8e8823b0f52486c99e9565059e48ba254c071077e4194b35895302e600dc03580651d4a032401180130952053c3de8fb104b647d468e877d0f9658e48ac81bb2d2e11d423b83a30b42079411a80b103361cc41a98f6e9f6301ac0328ea5077e035406480131f62416483684c72ada15ba3dec4a901fe053c1df80d5019201ac03487bd20b2435c83f83e7242634743bd877d0f4e50fc9cd926d06824c0a83fc14f01aa03240358069242241fc68e83410efa50fc98150ff88ba0e7a86bd10307ce44023dec4a9029e038c01b83bf00d63b3c8fa8d1d0ef61df43d3943f0f9658e48ac87bd21fe0f8c88047bd8376008c00987bd047a112c0f285a107411ef60358021013e02840bf96b9046a08e48f991c129ee478a254c0e3006e01ac0328ea5077e019c0098021235a0f8c0aa83e7235601cc8d7877d287e096c86b96930896028411a823d2d6e45ca12dd66b01aa0324009825b08e255b2038c3bf20ca59ac4a98173209601ac0328ea500ce5abc93486ff2c7223d40a78071231245cca68919d0f7a435c8d484a9031a04048b347bd80ce01ac034814f22f603243b8817d11651dc61368f47066a0b62254c06700d601a48bd826d077e0194752966b2d5e46ac02d91a9031a460c8b387bd0116068c2548770a353032400981af036202c4059857d08ee4ca28c1c06700d601a48bd826d00ca3a9406a80d300b600840be818d22ce022c0d192eb02ca058c8c1852905c2586411591a9046a093c2439397066a3c42a68c6ff29a147ce035806722e647cc07f939aa4d3412cb09814f24d20d04b4ec5752cf949a6b09806b00d249a49099281246a49b413680e52d3949a6035806907ca483c918926904da038cb4e561380d6019c8d583e5235d41960b9806b077e4194b5396af20ed41960b9806b2d2a5ad4832526b85320cea849c1ab11d941fe071806b00d2019c8d6921124d609b4b4e507b81aa03242bc84cca0ef41dc1ec83df250141de93883e524e941b61df806b20b25974b535065a0ca0f8c1ee9270a0cb49cc1ec927ea0970d3c4964fb1a0b211c4b534f11819259f40d7857d0b0224760cd8730921f06942fa47a980d6007c136827904e648bcab2921a85e306ac16f417392a60194035806720ca03fc034907b21123b3475283bf0192008c00f8013121e247485096bb2146054427b83d5212e15ecb5e872d05e2424c9cd87a9276a5afc788906d2d6605cc29f83072c264c241cf4f1180ca01ac033906501fe01a483d939b0f524ed4b5f942f04f2032400996c120963ec4058824d20ee08d483f81bb1e215b0601e817f02555afe032806b00ce419407f817d033604ac01e904a85e30d2c032806b01a60bc4836832b0e5a0194035806720ca03fc7668ea50192004c17083072c26412c01e817f2a3204ac3d087ba85e3007c0c782f102e55af6b4d806b00ca3b34752963ead7715d4487563fa3ee1cc248ec579121f0194035908900ca01ac1df890f2146) (ReplayFast.packedGroup 6 0x110a2fec5fd0de551ae093946aad8b1b2ca0256c3a91213a2b60c36b0936110a1b4c36911d15afe15884d7256d5af66ac83171c9d5aee2c396b9a63a169a589c58716254d769ae94daa8931c44a2456b7869e4bec21056b5917e21bc94b56b38dd217dab55c6dd28755aa62e6849309055a9e01685ccad4b0c2ca654d098d8a1b1c684569b84fe08cab4cc02b005a08cc06b85ccad2f21bca335695805a5a4e00d8134ad23134c45144bf897e0362b47c12505915a0e0119682a9331b343ac87308deb526437a568b8dbe0c5c39c568381aa1732b3dc8e70e6d07460e8903aab0b1b2cac2567989ce59ae42f8890945328a434986950c5a2a7c2994a29919e51d44038a28accf4ae49f9565d8dd617dab2dc1d5038e16dab19cce32c6633aa704c50b0a1e3822b2ac3952b99591e37a88bf0ff62164918563f8d421392acfd59f09c958e607c84ccac6746bc67752138c0a484a37bc8bf0ded58be34e9474ac4f18342c695feac4716142fd9592ac2b1834b4556138db65952affc6e90bd9375632f8dd4abf345243429142abef4d4c16648d789c613b41e085669177235c45d486d89aa4fcc43684e2abe74a8c7a15561aac24232acac80710f555c600d81f0aadb181495755698542099aa65c6cd2995559615895caaab750340e88ef6aa671964731552f838e16eaa8ec12729b553862fb85ef0c224c8aa6ec4b31c39534627a812726d6536aa58c0d3006151fe430946b900626c2a29d46d0cb650ce44e88e50e71501e1cd81e90b754fc69a982c8a7671b143648ceca703197cab1533da6a626c2992c39b09054c4602d89b6a60709fc15552dd824e4b16274959f059928c602d8a30a5531b1c917526d8c0e57fa934c4fd1be549460e68287046548d61fa85f70c2d48ce4058738a463139435082c8a45f161ca3a493f8d92049c49f521b8da65012909d48f0ded4846284850b19a147f626995caa3ef0e0c4db51f58bf6599a7e5c0e51f9547ce0d193809e47037c791412d808604b28f3c7252b29478e1ae962282bb03940ae506b894e41aa3bbc64d0eed474608096c0a38300fcb5c51b987a65a3a8d7c65b2bf140862a59020a357151cafb51a9807255a2817c0e1205d468e07d955aa33b0a0c41f453589ae14d28c5c0e1264920ce246883291b709dc46d48d9806a2362528c48714a146262a796829eab0a1496e4f518c9a57ca7a6c5fb29b93d16147951a9e870c5c9b648cb81ba232a45cc305117122a63ac88a892d7022c386870f011e3d449998f4d011a3d14a5e8f432a3a3d5435b86af12d5460e36292c4a2fb1924a35517b8ea65a42778c6391de11ece3a987b29d8f0a1c76351758032006c11680d7088545ce2e8876c94531a7429949a981160234a0649a1894a266614580d892d717442fb89828fdb12849ef4635a6aa0b220c2c9550c6a26a40c242ef830e049c52c42418962159a0c2c241011625ac17786cb011250243f681ab030a252231ac9550d963ce44aa896b04820bbca0487ed03562554177896b0c9202240478459048250243f6864d089604cc0d680b70c6a244c1c2893d024224524b5c24105de1b2c0478089133219344b588b5109611641c28a58933b4aa4a3f49999332090417786cb011e02248b9947f134222d44258459070a26724ccc2410d9628b43268649255226620c2d41b03092666044808d1332268c5145159a8124fc49fd4a8b811e4a5c5354a53a81226a642583a6934b13d427149a383be090a31ac08f0112023485b8635218526864b589a50c9226a24b5c6510c9a2a1a3f6c2ef011e02240468a790c9a19244d18a7303be090c3f6884d08b20e14529424185de0904365808f011a18aca03946d0c5a1a744b589a1116a4af44258a652812155453949a18ca222d495e884b134250242aa89a29337183438085ef0bda0a3425093df05c616e24b5c9ad0ca22a2a315c6cb28650906365808f011a51f40478089011a4aa41208685116a212c22b42ef8d961c7c0478089011a0bbc32486510c9e291c4cd94330c5651b4af6862d0cae292c4c1869f0dd61d444b592a9048125ae1888299143655d48ac42ef92d61b2c38f8089011a2904329864b134a2a1c9548241053228a4a19808b011e0234315946d2bda18b432b8a8b13061a7c46786eb10121d441778325141925ae8ba894f0ca625aa8bac08d0112077c12191738fde1b2c3895167824a56a28acc9fd064a292a881c6dd0e6d44061928750a1e30a04105412d89c204b286dc02b002e07c286bc1c5041142562c786490b6d424ea998640a0ff038c3b6507b893e0a2c31d86788edb59ec3b64201837e080209bc055026d41be1c2954ca097181c8254e8b8c0e180c3048e8aa0d70f3483b4e159c2a386432c8e1c9c2b197c32d8e14a0b32fdc3008bf291af416446b506781e60aaa45dd059215622ec8564b67999a37cc0938b66a0b35a9482c506397e2412e3048c309c2f0e141c18bea9c2717ec30386051c2d383e70986011c1d1ea601a87a89e93045cb0a4f3d837609e40fc4f3581d24eca0f7c1c703dd3c4636183671ddf166401848bd8da622f439b4a5186ba1134213495386660cc4182932e918f177cb0e47cd839a3bba3d4c0dd2a2a01ca3c6c0f12c5d19de33b8dbb09f2374233bc4f509fe370233ac67501ae19da3bbc22304bd1dc6244835b07aa))))) (q (q (q (ReplayFast.packedGroup 6 0x193c2da85b707264cfcbd54e539bea145472953258a9e193c0559324afaf1b7c39c57d38a9e193c00d80ab07365aa2bdbd4c303d60afc17e4e619cc2399ab3ec6bf0b265cd2985cdbd0cc6370a908c30905fe0c0400e82bf2f6d3c462a7864f0d9e1c44361978705824c842e6847f01225e9c5b6c0d3066128e609a97b28e2b39c426a8e568ddb1bb466884fd1a051bb637692110a2a331a376cccb0a1e3392217d76d0a9e193c18486ed02de10bc3a482ff06021b0435f82c1012a150c38a80ab07362db40cf442f86121bb40b7854f0c9e158406880d5085e12842528a3927c60e4c1ca839b0d661af436084db00624cbc3e6965b0bee187251cc497085e11e2376d76d0a9e193c36787110dda0e4c1ca839b0aba59f4985958714725e9cbd597d30056596c788861cab0f024404b80c701a2561a51cd6832622016cba28a38afa70c24bd397ab05fa1d0cbe9567d8aba1bb4bb687572cfa0c241c9839b0a9e5e94bb697ab0e825f4a00ec093003a5ec2bead65b2f6d5f4e01584dd2f0d5f46bd382fc844b00840eb822501b15a0eb4184f509fe11b458c5683afa213e4b4157b7af6e5eaabe8ce570a0637c2be7d3230be15f3604980272e695f2e07c937a8ddb5db42a7864f0dda1d5c68e96a9014a06da3dbd197241242349149145247e09e4167814f01c61edab41c4f71c1554be06496828ddb153c32783092a5e595468e96a92f9602ac376978703d616ec35f818d2e6954be3278d1d2eda153c32783092d52024405580a52a5e5a0cbe697aaad070354b4184cd08f15f363af82bf068e0bf2a97d52f01a60894bd557cb86121af436084dd0b7605ac4694d1d805e006c2c88d1caf930c94be3c7b32f8b12942ad5783af06159c211887f10ce5f02bccccab2f32328abe1c49d08895f0656e8cab2f7f135c9a757bd8b1619643145237989233dc65d8cc919ea0a642598659246d5eee24e8560af7333c466c8d012f0a3412bdbc0d304595ed61849735033e00640d380b4af670c24bce57b185fe0c0404a97a6af5f024c04a8300af5b031c0db57ab86125e9c01897a982d65cd2bbdd77b1ce15e9e15f82c100615e960498091033d5e8e18082ff012a1ad4bc9531b8d964c6abd0c4b325355e7e467880729655e760cf80eb036d5e6e6b68d55257a360abccc4232f055aa6b548480af2f0a6419b57958ea654b2bc9c757064a4d5c18094b185161d4238ac16f06125db421987410e921c54a589356af230bf477886c2af1f233c40392a6acaf196cb2b578d8d9656f471f578b86ca110abc4c4232e555e1e3678711057e164c361577b8d9638ccbbd8e0aaf0b108c8d75783ad2e4a5abc0c6dd0cb61cdabbfc65b2d0d5c2e34c83110c5214bc107970aaefb1834383577b916a108c42584af08a95de60ad82feac9f593c39c576b8cb6108c958976b0c4e083c188869d06025dde0ad92a6aeeb5b2c2dc56ef8b6a5bbc2de57738be617bcbb8c4a326455dbe1f08454ade3356414c96bd2de159563279654aedb1b3c32792beae57233c40388b5113a14c4296815b0d3a1a64316943b041e5caaafbd6cb0b751fa6afb87e8aed7196c31386970e715da609396b0aecf0ac44b9c6cb0ede22d49a987eb0596090c04c8972aecb0a647d2576389a655eabb0c5092e215d7e28a975d8db25b12badc60329415d662848f52a9a312c4a685757a8360622baac6570d155d4614c9750a6df13d49b7575385321a32505c6d714153986b098e609e231bac78857518d963e967d2833aae9f08f416655ab8d9656aaba6c7fb10c95d2e1b28446ae93219c43857478da61b646c257458dae5b12ba1cdcb190a39d46b5974185325cfe0ef8b74a927077ca49541b8d96506ab9ec1df17095cee64396e51ad958069a99600ae73077cb92573783be2e32b9ad32f05fe0a2411653f18d8a4fc2b99c6c528095cc635a82feae5f077c5c1572d8602083ca3a572b86220c02b94c3e107b60f3c93857278d7e0bf231ac2b1024218d40c353f1ad8a1dbc34d93f093d727ac16657258d96524ab6fc317258d558e33196df274a558aa97d52f04595c8e0ef8c0cab57235443a9296912357f4ad58890ae43077c5bd537b8a9e4deab8fc6c911095ad6b5a86f0ae3b4c74afe571b9aae559471e5719870a0e0c6f45717824a1392a97c5932a5d5c561c2957aa57f1c4495f5705900e226cb8257138cc61b6c39b571189aa55eab87c38529095c362d492b698bb0494ad14acd98ba0504566570b82b60c02b84c1df2d755c1e35286a90bd95c16b6f934919e95c0e1988300ae03083c9fa56ffab4213a2b7ec4d30d455bee00c8efaab3f134cacf56f985621b8c35156f78d3e189aa32c5bd0b6e0e6ca32537786224ddab7ad6e31abd5bce4ed82ccade3593cb4548d7910621a442f86dd09a6235ab77c6bf11a55bb60ec85b6a8ff51fca6d56eb8d92134ca2d45418a821b0aabdc6c92af55ba636496e911a92a6e0928a9aadd3217c8b356e7852a4b1a67fcd050cc633fa2fec6d50bf95b960ef96e385620b1ab07c3712c1d5ac6b588712adc30c14a6556df8b16198c3135493a9261c4ab6ec05101655b6e15896caadb30c5c7bd56d793b60b2ab23c29504bd568ead19646adab0e1409396d391aa1ff4164885f2da31a8427356cf927618b2b66c311066d5b2e0ec82c6ad931ad445c56c78926) (q (ReplayFast.packedGroup 6 0x18346138bfd144a221445694a10d1612bc32c8e06918b30ac18489ed184e1b2c44288cf11c2226c32d87370e7a1a5c18888c49c6b10bc306888511c25c4c6124d2d8cb23a12594d6ef07360e4c069833124210e6e2a7864f06125bbc1ca839b2b0e4cfa512cb8505322f7a4f6c42f02b605bc4f6875b2eda2894594815b1a5a3594158931b024a2c72594c6cb11aa21d45944de1824a4c6a4f6c16f02b61b2c4f688d510ea28945948de11c6a5f7c7394de18d96221440d8d2d1b8a579c6b24d2d8d9656da594ce451c4229fe26b92a6944b1b2c46a88751caa553c73749ed82de1b2c217976d18163784442871311aa22b447087ef10ea29fc32d8b2913da3714b458d6493db196c365816f0612193c46a88750e261fbc44288e1115a5f4c0ad809327e6107c4f68d31144a1b7cbec87390b6e0c44bdb49ed8a9e5a2c4f68c592fb20a646964b298d96235443a8885115a056c59493f3083e396253fc16f2fa6153c327815b0126374c53f8c8f1ce60a64bec93f3083e34b432c86251d0a4a5430696ec94ef196c2a7830907020a64696858d14ee5f6272cc54f0c9e17e434484a7031a11fa6f0c16f02b61b2cadb8e6e9a5b193c346868b094e17e423f85b7013207641224b299902371414c860d0dfa0a9433a922c899f22b445593a325461cdc39e869729e510be21783772766133c66f8ced2b12340a267c42f06ee4ecc2678b290a1656f46f04b29a6be3282505c0cd0ac1133e1bb8ce52766319a1bbc42f03b605bc18484cf0a1e0ddc59486cb141622144708d2d1cb23cdcac48e429e6f196c36f87369cb32a0c6aa4d2d89ea5e32505ce651ac2282c7344b298d963a1c6ba8e8914171b7c376c65b0ef10dde0ed84cf085e0ddc184816f0a1e1b2c50586ed0d962a0e25893668ddb38947148d4b2efe238c460918316050dde0ed830902de133c1bb850f864a5e8a1bbc30903b605bc21783770d9659f459488850ede22fc47093532efe35dc53f8a8305621b64bae86ed0de60b1c28782bf058217e40ec8e0d2bd216e2594c6cb2e8e50142898b2886ef076c0b784cf0d960c2452a8e5506ee3cdc72c44cf8d9610bc2678d2d27e2523cac48db4a91f10bc2678d2d0d964fc4a479589896213d47a9548f8d965d9463953f18d9631f4bb28dc0a2eb0cc49ab4e01910a238439e4d2d899e1b2c64697651ba132ae24e8442899f076c2178e011a5a142c655850b22ea12c42679106a2eb5d746954d2d89fe34b2700c6d71c0213e4b624e018dae31e46dd82990dea11b45884d2d99565d746964cab8d9605bc2a4830927e21c4c08d88212fc20064b9a83390d820c442a1917506012316180820f0c51076e0ed93b31956380467c4897918a225c2ea4e0198ce338a655c1db195633b42178cdf2766135495e8d12995710bc0ed93b31c0232ac8e8948f0a1612c4a9f9798a91f142c6f051d188563352655cceb0a1654fc655476b85761dac0944f378cb6233c95196869c03319c6724917824a245a1bbd6c92f25076e21781db06ee307c3658f3709aa38048e892bd18095186158931aa3a313d47434e019e6e135436588d510be5c44272811b18761b2c46a887509aa0dd4700876f26a64744ae592bd1c7616343079774a3a31354bcd4e01855e0ac470097771aa93cde36588d510ea39947138cd188464a5a1bbc37719a2386c6044e538e3e16f2668ccd11c8931762898c5c86ef10bc66883769c371b2c5054e098b1a16e2700c3092fd133463658c678dae50da376c3092e6a0064365876f11821bcc98d85f902365f9cbed4381a706198c2c594f286ef2fe460884232b55076e21781db0dda0e046338cdf19a233b467c8d1309aa108c1bb4c6783b610bc1c086ed2766319c700953f194538069d98de11c0254fc64e4e0189aa0df41bb90650846217cac48caa9bc74dac8324de1aa7e327a633c1db0dda4ecca47929d19410e063768cd9199632946818ce5070233c20edc42f03b5145e26a84230a2b14241bbc37d095a138c22a884b10b9076e0ed83770d96145428b8e011c5e142452ec4ad1ea5145e28b968309aa1b2cb88837d257a386a28bc6cb110a21f46f585092526159a28ac6cb0a16145428b8885117e4a7428586cb1a7e23541be885f09c61a64b6245178a2a135428586cb2e225d741be92bd1a8d145628586cb11aa5d744418d3b0966159a1c0c37d0db251821bbd77b0d963cdc2878e091bc6545c6fe41dbaede1b2c46a884d0a2a35847268df91cca296c63e8a5d1c4e0ac4256842308aa115c1c0837718ce145c365871310064c6c16381db047628a4080876b23a1319e3658f528a2b378428a8d592ebe37ba28ac6cb110a22fc467889b0e26200c46a8875109a5fac28a8d3d18ce37dc15886d908460b1c37981d90bf258bc1ba85b90b1a57b4729562f8846116411d962f0a595fae36588d511065d74bf58d3c9bc3352cbaf8de0aedf1b2c7108e571ab637c47228e550db2108ca0288d5110a213445f976f0de55fae2568566afcb1424bf25461a8c2419279bc6cb11aa217cbae8d4f1a823cdc6b2576f87b65dbabf4d67d11a65cd42dd80192fcf1cacbf057e586fa5c42bf1ccd519c658ce67584232c655f860cf80eb01695dee7198e0b1d0e0df4bbd57df89aa4a9abeec019005e0e7abedd67d11a616dabecc5930b225eaa99fc3092cfa) (ReplayFast.packedGroup 6 0xddc1c085c1118a5f243ad976d13ce39047128d531c5a1b7c15884d50d960c2495b943b119e160c18888072a9e056cb988dfe93cf1d6cbb686cb0612233c951889b144a279c0ad8c03264a3cdc6a54c039806196c184967d0d96233c9518dff0da21cda601c6cb1aae38c471e82b109aa3542512c6cb0eb65db44678863100e16343748bfb16063a5caa749e78d96235443a888511c228945fd86cb11aa21d444288e109aa279cb8d4a259c52279c70f45c1885e0e043ad976d118a1b2c18485f90c2618342e0816f0a1e3254184816f0a1e300c44288ad09622894344865b2a6532563658c95110a23845fc8a25096637b4b898de6944b22144568a24992b39046f48e391aa61b7ca7345c18eb65db4309860d0bf25f243658885115a23842e08c9509621a2432d8659187132563658c03910a23844568e610962289634497591c29170660185c109661a2432d86591c7917066f68f371a750e0621783810dce28942a485c122f6147c33196611cb1198e0b785490612460a2e0c8c5085e0e043a9976d0c261b2c2e08bd909623d4c27a84fd1b5d1706462842f07021d4cbb686130c1a17e436585c1110a22b43319589110a22b4258868f05322e02512c42f07021d4cbb688c5144a31d2641c87d048131d616a8ee89607352cbdf8b0298e3014c0cf4be59abe5efc58b4a258bf2184c30686cb0b8222144568a2517ba198c2588689253619646414a258d96233c44d89ed17b2108caf68be293db233c44d8885115a198c21184b12bda4a6c5c4466396fe0a6494d868b096619646f345c18d962f9444288ad0b8212c494d8b8a8b8331c4bd08de887030c244f683810a9205bcb3e966107363c4436082c10a861274221801b06ca2894bf0438193da231421785c1070216343748d7f0cc630842c686e90cc61b2c46a8875110a206c6688db724d631d2594c37d2af5198e365888511c222b4331865b16523cdc6974b29ad16315c5948d4c96db31dc6dc865b2de1198e36588d510ea221447083091d2e32521c0c5c1118a1b2c1c08885119e22b444d8663264a2db436588851036135468e8c9124d6376268ec6cb119e226c6a882b11a393546467889b2b9634769088d568cc71b2c467889b110a23841848d1d1aa21b6c331858b0e7218a4188820f0602056c6d84d519ad237246a4c65b2d153476b9584232e2636cc7a18d5096db38c473d8c891b9e12c432c9752965312c4ba949e7ae56553c21197131c450e062e089ed118a0c2432797d31652024c1c083951a3a16d4bea86bf2fb22db417e4381afa62ca40ad80930d9637741ba8d490702380c73d8c891b9e12cc14c975a87035f4c594815b012637741ba8d49072605ac32783810d7e5e9c2db89e703b25c921c0c6cb119e226c32797d32faa0c2417e833101a651940ec9725070235a26a4c6cb110a235445688e110ea36f46e184d52e2214246a495651c31370e7318dc318fe50146fd4dbdaa9e5c4c32d8d5d2d1636f26eed7d30a9e193ca9797d90b6936c636588d510ea22144708c951b6237741588f4323fa37226eed7131ad136c67248db92d7a4e0a64ad72b2a9e108c6d88f431a9517064f688c50d9610bc2e0888510364cfc6ee926b19294cfe36588d510ea221447086e90b1a4cfc74bc15b1bff1b2c3898803061237fc38f95bb0e0137febed85b71b0b0abcb654d7f885e1ba4b1e858d0612193c2a7976d2fa659542db85b52b0e0e4cbd597b7038a3dac2f745c18d9637fc44288ad11c239846bf8ddd192a390474b8e7f1b0a0a6425886e309aa1a3c34685c102b137fe32797d31652056c049948f1bfd2ca632783091651523e1ca85b51cef5984bec4dff910a235445688e110ea3984aa78e771b9637fc64294058c064fc299fd33f2a9e372c7a18d6aa67f36fc7a18d5e9b5b3c443608a33af76150a4f6c42f146627b430686130bf223143658885115a36b45f493f1171d36b63658885115a196c34484b1096636b49f88c64a64b38a47278e632423108caf64a33885e184c184864f0a9e561c519816f2cfa598c9088ff50b760e4cbd38f10a4233b3c9924f11a65e52fc17f4a33a67e5f4c217976d0df2153c309864f2b0e0c24b3e8ff50b760e4c90894050d825e9c5198f10a80b0c249afd4bf265d4cfe46297d3085e153c309864f2b0e27b430685f90612056c99f86bf057e07ac2dd83932cc25e9a99fc6cb267e235443a935f2a9e2e0a9afc6cb110a22b49af8be927e30a6494d868b096638529afc8cf1136235443a83812a9e306a99fc6cb17022214456933f1cc6370c32c8dd4a67f233c44d8885115a0e0432d8dbd1bab0a643454a39803200ac51c49ed885e2314365860d0c2617e444288ad11c227b46bfcd7f0dbe3d0c6ea87369aff584c6bf49ed992a537494d8ddc918b10bc18488c513da309e287816f2f9127b621788c50ea65db4365830913da45ec2798c270e26200c99f854902de59f428f935f05624c6c163811b03b25f841cc85b8a6bf356cb75812515d14cfe36587532eda235443a8713100627b48bd84f306124cfc15882c703b24d7c5fe8c172e225f7c1ba815b2cfa16e29afc6cb110a206c63c926b1b754cfe6ad8d4f2a2e35928c1c6c109b65cd400c8a389cb30c24bd6816f2cfa1b3c38886c32f0e0b04af4979d144b528c2dc49ed8ea65db436585f90c26))) (q (ReplayFast.packedGroup 6 0x49a47a945178a12145c3638ceb0ede4d4c63d884d83be5bd228bc5090a2e21341bf84ad0d8e1dbc44695fd0bf245ec331c4f31ea5145e56485090a2e198c6f745178d8e145c42684ad06fe108c79d484d8d8e1dbc9a98cd51a965b9463745178a2e1b1c18488cf0ede4d4c670842314fe48bc0ad820f06020c443638f7a8a2f36bc65c86c711aa1dbc42693530a2e12b41bf84558846115228bcc5f2dca34aa284cac903b61b343a983090e22307428b8e371c220df42849711160639d228bcc1d0d9a1d4c18487110a2e2fc458186c90a12297471545178d921354667851717fd333e95e8de4983b1b343a983090e22333c66e8b031839337666e8cff8a1233d61c1976299bb1b243b79353111a33841c295fd0bf245ec2799762960715245814ccf8d923374b8c97611a8e31aca498cce99bb337426a86c90ede4d4c95e8ce198ca34ecb728cc499bb142466dc3832e213366092946090db03c4042485d88460e14832886d10ba056c44e9701265d2b261848c271591330e15891f4992b12c4a504bfb8dce5e52581c6550e612b265648b0303b61d4c18487110d9a1954398854918112b26581875303b61b9c1848711198645ec2798663183a1b2466c88d517f6217c56496e9163d2b261c28c9509d2077c0928ac899b333cc66b8cd1870a5d8a331c30902de152433188c50a865cd42ac82c108865a4cbce4cc38d9a195416a87310e0a1524205840518322fec1c284b124912c0e0ed8cc31606396c5f286c719a12c0e58184232b56339c363842a9607335458186cb19a321a446a4cc38ea61b9c16a870509e6571a65bc7112e6a4cbc0158cb6997f0db41de4cb7805e1374ab94a7f900e29fa64ac6c9263a41ba629c7b3051608b2462c01900562312627c1252b41311609292c495c32b849a78cae89cb0a3c0e7442f8b6a01640f543818e225e421bbc4d32ba1076e1bb84e519ca13940ed8377085e0e04184816f2cfa143c3a98ca119725db43728c4509e613f41548cc6988b33542588c4705323d4c2b3869510fe2204433877509da4a6c34683a90bf2170c32b95ff19d12b7627e850115ed13960ed837715ba10bc272838109e60aa427b8cca89cb076c1c0830903b61524364816f0a1e134c46a885f09ca046cbce4afb89ee13ec57d4add89ea571a1c0c30902de15246d6842f0a920c243ad816f0ac2034406b849d26ae150c1a086b30e061c14309851e8553184c8bd41db87020aa4bb6875303b50aa61c08377085e0aa46808cf119b22b74672499b8a22332a154d7c9055233746278ceb197e12c414c86c9110a528443e85f922f613cc2b342a9af86266c6718cb9188e335414c8423096247448118fc72ad603ec06b82a893371d4c37386c9188a335c6248cbb0962289432b86590f6633d42c6899a988b2e6456ec4d50d924af253bc0d70ab527b6b1a856693971bac3a846fb8cae0c443d944cfae924a5a1c0c377099e34041c086fb099e0ddc67b837719ba33ac2588add0a1a5e0a267c377099e33c41c086fb099e0ddc6718cd719f6196c2588ca315aa1b7c2869652936f0a645ee48d7ad2e14b2457cf37290e4d3a267c381099e1bee1ca97d30c9e076c18486132dde16d40498e76899f133c1bb8cef06ee1b2426a92bd19c1133e1bb97e30d92135446792bd25463cdc64f43818702076a1cdc49308890e061bb839b0bf218341c0875b2eda5f8c2678cd91a0233c46828ccb084633fc257970511561a22267c4cf19ba333cbf28cf6899f2e742678cd32fca3382267c65b099e5f9466d86db268d133ebc28cc487030e6c30685f906ee0e04bb686fb099e340465e8ce5189633fc36485c1853222ba267c2a50cea133c6778cb9188e33ac663865b09660a647ea94a0899f0a9426786751a2a314c6698cc31a22142414c86592471133e1528675099e313c6678cbf1a1a142414c865f2471133e33a865b099e142496884b32515133e3648c45196a55f49f84381873618342fc837706120e046808ce51a0a1b2471a4381898a0a9433a9237070232dc66a8cdd0d9227b21cdc3770b82235c2a797d30c9e561c6ee8393099e34146808cbd19ca312c4e58cf10d920e6cbd388cf110a1c4c0ad8807113622b43f793f3083e29da267c5c111ae5f4c327854f0612561c6ee839306ee26dc6238ceb198e33bc4df8cb90966196c14c97a7099e1a324dbc5c111ae193c2a795871bba0dd41bb86c9136e33dc67d8c49199232ec259865b144b0a64ac549b7aec21b241bb89b70736056cadb48d791ae0ddc66a86c911ae17041bb8ce1196e233c9518f43193d235e1bb830911ae34146808ce519e21b24bc448d791ae0e06b1997e50702333a46bccfb19c6332436488d68b830ddc184875b2eda17046828ccb19b23394678837d09ee3404832885d10ae227495188072ed517062e08ce1193e331466a8cdd0a1212ccb2b45c18b822894bf29632944b334cbc28cce8b83338c664837d095a1456284936b26850e0621186c909aa5cac28a8cd286ef0c241bb83810eb65db42e0816f0a922894b9a97b5003200ac09a4a258a9205bc18486c10582150c24e84430036231609a97e08b830ddc1c097c90b82231451286cb119e218c64a8be51c9532563659588980721c442d906491af142446b88d4944b170436588cf2546201c66897811841279e28f87008b83) (q (ReplayFast.packedGroup 6 0x1f64a6d84e3055e0aec081838506f60e1c17e8011041e1e24314862d091e109a284ccf10cee0c24287816f02b608940be814309a61b1c28485872f3e39f2284c76f11aa37a443a94b31ad9050e3638cf913a627446898cad09ea134ca5985870dca32942848ac910e20dec1c3814310b6228c3b594da99e319dc3638d050612143c1128cf08cef19dc630c22518c2353c6b7c6c718cd353e1128c289a17134c2c386c71471318672a8e5718f2342c672467798c219da6a3d54d09c20b32698c6c72a2131863638dec8cef089433b8d0518c1342e0ef85870c0a1b5c9574d0589fe3406363921298c31b1c1848c7d19da077c678829918c133c60ad816f2f3e3932630cd6116ea5b8c18887ff06021fac107823e8cef370465c8c611b7e19dc36b81df0c0a1bc49568908997b1b1c95c4ca58dca05045644c8f834e0362645c4d715911a360ef868c95932b24297468d8562161c26989d4844b1a3411281db18453206ad888aa98b30b24ba684ee8d1b08943468d011ae65ce46454c4b8d8e317c5894be59126222c41088ad15b30cdc37d868a8ddb077c15896688d1b0894376868d0b0e5f2456c8be50d8e1b7426b8c4b0cb61cdc4718de9176d312e1128b9e97cb161c6788d650dba0ac436392b709a6391256cc6c71ce62f94647473d8dba135ca45873a8d1b089439e86ed0b0e1b1c6a38ad90d1a5b6462c468d844a1bb439e86c70b0e1a346a38ad92f72077c14c865b197a1b1cb928b130846353a56cce731a0a323a346c2250e7a1bb42a7868c8fcf0c2401597a88d1b161c3638ad90d1a312c6478c8118b2196c26b968b1bd2238a346c299197a341432d8ca503be440c122c58711c2239444587e727461dd4aa682450c4e36dc3464ca5aca23292682c5870d8e2f966bb8be51a0932f66788d651a165cfa56ccdd31b8a32f469886dd09ae2b626a3cdd31b8a32f46988d2d8dba5afa685cd65062e39ca5f2c1df0562135c4eac6e51f7e5b8a39ec2250d8e161c376873d13aa312c6408c5909aa28e66f4876e93ab08944ea85f918e927563639709199e32f239ec6c71c8a33946ad873d09ae22be37282b11f7d1f361d591ac8e7b31e4b728d5a8ddb05bc2c386c7044a0c24376850f1a7e134435e86c1034e5f3417f932f2e6a0c44191820f0f9a008406c84a509425acc457873d1afe35dc6828de911411bb60b783090dda34fc36097cd05fe4cbc144917491a722347a648af8cb634b2376c6ed0b0e1b1c112854902de0c2451c82af18a65ecc180811b06220b243fc87fb10360ce46dd8d310dca5bf2376c54902de161c363822519ca28e46528ad70dca050426984fb055e1f6443284ee85a70ac4b4742bd910a238436f936d256e0c446f2422585a6076c15e822511a622bc36586ed17ca39d2376c1db057a089416988d30dda22be4578cf291a7342c3658ded1cbd089615e8d4705a6076c184816f1a7e134435e86c12f9a234c9979735034e1f3411284a509425acc6ff8e911a1635f474686cb2ac90af615e8d6f13aa36e4363876f26a638445f2c88510ca37b45f24e119ad65b946424dc9870a13d4bb14db98d8e221447083091b9236e2701c1df2ecd35be15e82d313aa1b1c6b78ded1ccd35be363888510ca1dbc2c38d6f1a0d37b627a95109adf216c6b784d5122e2bbc6f4c2b10dca228a6b7cd632f7e2c6a683cd6f1c9e0ac4372969093ab351c1698d3f0d661b040b786c713a92b860ef8cc293ab1d6c6f495bb0e090af615e89d50dba1b1c442886511c21cdc32d97c119ed275615e86dd05a60c240b78d3f0d820bfc18886c728750af636382d3195e0af467d84d7110a219457042bd8dca34542c389d713aa1b1c184852902de34fc26886c1265e5cd4677820f037213d4abd92a9119e4adc1c2837b070e226c15e8d7f0ece123c420842695b30ac46f648af9a0e329c56c84d7115d37fe6a386dd05a634fc35986c1061205bc17f83110eb637a438284f31bdf535c39d4dedab023cda6f4c30906820bfa6dccf371b711cf66bf93a50e79379615782fe9bbb0bf4997831102b650ec6e7c6990a5d37263638885119e2384403889b1b87161c32d873d2e161cda6dec76f2636216cb1f4c5f883e0a6436387130fde091404c9295116a223caa6862506ea317c5124db98dba1cdc32d8d6a9b6f02641ba841f18bd1bb636586dd0dd9351e1698d470ab936ce7a18db1a6ca5b8a4b9c1df12e536be32d8dada86635fe2c386289aa7161c6a8c65b0c511fa614c96508487077c3f482429a8f0b4c0b783091a3a34fe2a4816f146534be2c58c2c9a3b1b047884d1182de309e1848f1085a70c2461382d295f32be469f8cd91bdd3436259888510fa13f42b34cdd83be599448447c98f921a3a667c2992a7a221418888ad18df5d543d94c5f894e11ea629c2bf05ea314a60ec8b50b0e5642169c2d317f613cc6014883910615a2601c6cb2a212c0e3fd87b085a7076c169815b02de300c3648b029807339c67186c72f3d2c0ebcf8b9c895b12943d942d3895a2fec27983090a9e28e415797ad036e032c9ab83112b8e2b4c65c8ca102820ce437282d294730c2451c973495935d2427744bf893a156a25bc4b7097d29fe9f98a5d953e189a130c06b04c112b61848c270959145e0ef95d68a13300caa744ad8a2e142456481db17e2339c3658bff095a) (ReplayFast.packedGroup 6 0x109e08187590d6a15d4a96437b8c0e196c1bd424596da393a0acc159048a109c184850b118a167c26b86c7137e217465d49bf93aa390a462c30902de5cd4081854d1189142e36383091cd2142c4ea8e4c8a17399473486dd061205bc17f932f0622083c6d7424582b2142c12287398356040a34dc6dd0f7a1cda122c6c70612091474d89d5159a39f2122c9bf06122b34122865b0dba1a6a122c1030a9a0c246e68c8705321b7432d8cf903be091439c831105fa083ca4d8d7e937f39a42698c971bbe1b1c081854d05322b3474088d5110a21d440d89bf02b614cc62f81df1a2d2b36184816f05fe4cbc1448cd086d30c5c1b4968a91231ba4682450b820606ac285476989ae3292285cc4b0a160c24363810311221da45668cdb1c392b3636389d491232754733450b8a16312a3b4c4d50a52153418484bd1e22158c0ad818d093a14bc23d947710e1142e68184d502060c243f388910ed21b4437486751a0e142c6368c910a3a19649fb8acd2379142e363850b2eca37623b4cd030a521b341848cb702b613543b448918706181c4484d058eb2147430887009a070c2468186d10dd23414683c65b0d37321439b815b11c21a6c9974d0598fe142c7314d038a521b341848cb702b6305467ec65b190b1b7426b948b0e6d312e08181ab1a221b1c5ee8c4b190a39fc6b583172a79312e2c381030a9a34445ee86c719fa22143b788e11a0e352462b81df0cb6312a67ecbb517ba1b1c44288e11a9233ea668c3092f9a040c0b79735035200842a980d898cf0c2408187550d9a1b9c633832919f931862c382bd8d8e0af2624d1910dfe469a457c6c71ada22bcb9d43878a3a2fea0acc15906123124213838718fa324c42e8c72870f31240ac842709ae1b1c1848cbb0b0e3184389876f1006334442e838699a3135c6f48d6099773994b8a8e3e98c331240ac8427061233b442e8cde989305640a184271c9a167e6688e2e884f0c24081854d0e221954a4c41598286040c2cf842718c2135c0d586e70da21b1c6248c9318b6161c0ac4c498d8e050c467880718c231e437386eb06120bfc1888cba884f040c0d584270d8e233c40384d718f2040c18482ff2e6a4cbc0d480210aae542a57cc15b0ed31b1cada44278b3e050c36384270286040c3aa87e706125f3436387110d9a32dc1128c670d860c442c1974315f2315c63b82b10dca1da257cc6c72e1217e48bd851d0c0e2be22cfc103189206ac2cf4c498dce1bac6898c510a16343a2cfcc490d8e167c62884d71982235443a888510360a644df8c7982b614ba4dfc3092d9a0bfa2cfc30902061d5436697cd0fce050c65b822518ce0ca438886c319fa0084011806500d626fc2cf8c7923ee5c4267ec3092f9a040c678c557288532ee3638f7b1bb6142c6eb4c798a3a12f4b364c498286040c3aa87e706125f3467c86cd0dce32dc1128c7918921b1cbb28cba98f30c94633c3810ea1318637386eb1cfa321c73c850b8bf619641bd42258eaa0c2438886b309ba008c1b38371044a130619494b105f908962a681db031a11ea0edc4c1097203620a1c5550207142c08181db0286089474184f91ca12a7e54f92a68a17040c0ed8143044a3a0cba28cfc8287076c081850b02852b2608d94609473189c54f85308b2f165c77749d589ae2354b55887506225de429749d383be1dbc9a9888d1a8d040e0818c6093a31b740a08f430f7b521c277469b841e4e8c6bf41038286040c27f86c7243519deb32954c857b077c15889d48207040c5d48bc12e722e3a0a1c103044a076c0a18e931cba1b2444288e11af63cdc7474143844a050c6468d0303be5c946ba4143844a19dc36381030612050c64b8c511926161c15e86c118b634fc64384d512e61ef215ec225192e0c2415e8c8709aa1a6c0ad954f10e2316c4b9c2b10dbe228a34dc2ff18b60c4415886df2b024db215ec225192e0c240b78c5b1a7e134415e41438cee040c0a182af0d820894363869b0a2e089436383091a2632b42c386df1a7e33e426a88a30f7b21c445088e31b851a6e15786c70a2e345a0a1c677044a1b1c08183090d361ef40a18e7d110a233c47088072a9e056c17f8d8306224db20a1c587044a1ef436383090286077c38988cf116a200c403888f12e6083c6ee8d6d05621b7cb8682ca92e71b1c467889b1aa5050e112830902fa32b44b9815b028525ce2c389d28f7b1b1c68b81df0e26200cb718d868d371b1c184816f0a920bfc9978311041e274434d87bd1b051a6e184816f265e083c17f83110a921b1c2c38a39110a25cc470869b0e7528e60b78cad0612274e997820f0ed5274668b8e031b0d271668b96e51b0d1ef636f943a8ed7196c79b93a50c5119de112867719d91bb60ef8db28cef31f40ef97251ac1040e08181db0dda19dc72887158d8a319a376c67703b6040c285cc0d0a161b14a9f9745194d19de08181db044a30c2284d4a70969109e3fe973a870f337cb728d5486f71b1c44288cf2d7622b444d868b046e35fa15dc26b0f79040e33b81030612143c0b782bb1ade1b1c1128e871a061c546ba858714710aee18486770a1e05bc08186c7044a395472b8c791c8a356c2c386d709ae1bb467241038cee33c42848e1b0612143c0b7815b0dae142c9fc8cf71946161c269850b064a1b1c18489c5138e4a7445f88592746)))) (q (q (ReplayFast.packedGroup 6 0x28c0ca92c106010d161a2825b0d9e163c32682230c82191424f86f108820d94187870d0e621d7cb0a92d91ff2174c13143458de20d14326858f04461914320849f08821b3c187854d0e1a526439887550046025c20f86570d460c040ad8c1f190a39a43f3c6c92ccd1bc612d858f0c9a088c32095eb0ddb0a14a5443458b1e193411186410c8a127c04b844100460d14376828528851bb6111858f0c9a1904322849f08820c3c1a28023012e098c2e986a38522510a2e9c18d06010d16326858f04461914320849f0882008c1a2830f0a5f028c07b8262868b096c2c7864d04461904322849f012e1a34377830f0d9e1d7ca2483451f560c021a2c30f032a0364142826284b7163c32682230c82191404b86cf0a5e174c1a286cf0a5e088c2c7864d0c8a190424f8517061e025c20f86570e1a096c220802306ca1a342cf85b5060217e40ad80d9053e098c04c81952d4a1a8c26b853310e621d442588e70dda440ca018e888ddb321472146a39ce238bc74086dd29bd0d16367852f0446163c32686450c82127c28b83450d6a025c18780af0a9e501caf5843504ca4cacbd392d92c7a183c2d984cd0905096e12d82230b1e19343228641093e025c20f86cf0882008c1b285b504460c3c32685170d1a167c18080d90dae17e414f82630de222fc437809902b614bc32b85350dae1bc445f88490d46115c2588c168d4722f4718459f8646036212dc6cf0a5e088c2c7864d0c8a190424f8517068a025c2e9859f280e10d412d97a68ba7145c187816f0a920c0499596632581167e37786cf0a5e088c2c7864d0c8a190424f8517061e025c20f844100460d942da96830bf257342cf85d30d1b19c406c45d38dae3fe4180815b0de622fc43785348b3f13fc27c8e448a5f1934386854d26510d1604b830f06060bf40b7832301b2008c220976d068a57aa28bc30f01460a84131450b8a2e13dc2854517963614146fd450b89f62c021bdc0130046019403583a50829050e39c8142857b077c4f542258942106a0accaff09f61f9a0a1c143044a0562122c5030a0e2b12112c22509f2141c563422589f208942c38507162d089636b850715a6077cab6414382b2050c11285d3061209142b18b2501a2035c26b8af922e90916081854d06121c440b78f110d820abc35688af0d461cc4235819f02364c6a112c22502b2050c1228c7b0d8e0af427b8c6a86d30e0cb8e42458b0e1b1c12283691896311c63f8c551a5a31da1b4c58702060c2445586b5184e158c0ad80d706620bf410783690b0e1b1cadb8c890ed6315a1b4cc7f0ed63152122c1031a221ad44558516844b050c0ac86c7044a09142cf82bd82060c2445586b5184e34440ad82bd2b6e26fa15ecd1513aa33da122c22502061d642798245057a0abc35a87010bf2337427b885c857b089412283091a221b1c4e982bd09ee275466942bd89ee3322122c1030612153425e88ab0d6a1ba46138d1102b606342b180d7093a0cc423d82fd06ea083c12281df2a9a2224449889b0fde35fc11f82990cb619646ec42458b0e1b1cadb8ca30ed633ea112c1030eb213cc4628225055e1ad438085f919ba2b32112c225118a344412282bd19de0dec66342bd8b0e142c26b8505057a2b92112c8c502060c242a684bd11561ad43748c271a2206342b180d7093a0cc423d82fd06ea083c11281df2a9a2224449889b0fde35fc94a930a844b33bc65c8ca10cb60da20a1c159028608940a1810302b20e1c28bcc4b1701050e0ac814302061b1c18485570aaa06a459284d7197a14bc0ad868d055e145c5ba468d85fe5cd4376932e8287040c0ac8387028621342cfc4fb09ee2bf20a1c15909e6040c8bd85f9070e167c3468143055e0b04629855519ba206426a858722f617e42a6830916da33c419487b30602195c0ad818d140a29fc297841f10e211ec44689c48d1b1b1c988805b0d1a277a2cfc58702b213cc081917b0bf20e1c3638a3102860abc2aa8cdd0b3e338a0a1c6cd0286319a625c4fb09ee2b1257fcb190a0a37e23f3c4f715fd089663e84fb1595050e0a187e706125f3408186b3044a32da592ce4d09f62c924e2c3752bf922be0b785428f5308f43d446ed8042542a32ad22924ba1a14932446581960cc2213c283066105666808159084e1ab4081854d06121c4423286550e62174e2bd810288cb040c0d582af18961a8c37684650ba6161c6498d831bb61fa474d45d38d8e22bc26b876f256e4d4c36e89c5192d119616086ad0d82040c2a6830902fa1c44170816f0a86025c21993f722ea034cbd382d9006602ac2bd85750af243e4232925d232e475c925902f0ba65462376cc7d1ac237043768e688d471b1c6608ced1a2632b468b85870cb6134c36e86a29897040c2aa8b751896317c16382c903be04945654c5f8d8e1ff2457c4d3115d312e63e8e651ac2393426b8c6096eb1b1c67c8d13195a135c2c3954496db005409a97a495b3077c5c04acd9972328467787e9188d26fe6e58e7f1ad60c5cba148c59b7e399c63d8ceb0dda357a426cdbf1bee31ec6758d5f0532181c0ef884d16ea1ffc188877518dd109e08181ab084d22ae3ac851d2a5921766698c9d0fd232d240cc5870d8e328c66484d30dca4ec493646a3ab025a2a2cfccb919420a6426b86e50d4620644558ad88a17161c69e84d70579) (q (ReplayFast.packedGroup 6 0xe92074c419083603a491bc47127b948ce1f583f5201948be2c295929a070394681521b96e6049c72b4f95809a3e52909c6cf1f29484636682d91fb547f65b8812516b103a607780e9083536ee0218dbaa3ef1c9c35580d11926156a51cc42314712426a6394391211475e2ca8640a3a3482c8cc82cf24810e0617d93a70701380e32c8e032bd947062ca86690c8146b61899299066e083cb2351ab86264b1a81ac2b32069469e72085f6a3470dc429d85cca3230c941ab51838cae57228bad1750bed3ff600c8ffca2eb0a340e751738ca216da664c4a51991429e252849d27711ef637586690bdd008601780270042006418497d08e771b743de873aa0ff15142a68174a0df1cac3978262a0cb0d742149621071532260238c88a05f2c5c1b280c48a831c442a0932ea0471934111830105fa1afc08a8d230c893f8e25295209fab08f400780070fa650fc3e58d1303ca16241bc95928b7b193c2de4fc7812a0a2c66d4fbfa47a171c8ff4fab84f207fa7b0c49122e53cee06e80769e6f129433c4f33851608ca796c4950775373e95188071b9e1cda777c37f0b493baeb2695e69d2f006c0404e93a17e42d4860849103760d6c1e18d049d1f3a3c61885fb186d3a466189737174d3a3e30286011859160601f823d0b02344a746d5c101b13a2601a809c9d0f04140b24e83aae608aa740c5291cff1274b0b4e7daae63baa73dc493099139e69e08d949cef171c3b64e7584f220f2739c3eb294939c61af848d0759399e01a80749ccb124cbc54e61811a022c8704e5f837a08dc3ef4e5da17a42bc85890b51e6642da1b3c02f005a0d9a72dc08d04d608dc9cb4e59adae59fa72ac82d0f1d394607a93929c9f19442da4e4d861e193442e4e458b1a18342db4e41839a0a1c9f44e3d85c6012c06592fa9c7303c40db4e3789360dac1de4e3586ca32aa6d8c6491b6138c621b93e29c5f0a3c1054e2d824a592a715c28f2add07ce02c879503e5389635e854306e632aa710d5810e75387624e84409c371c3432594ca9c230c4445695e29c0711343444dff8bd6106269fc587111e227469f85a69bf301645ea4df788c252d26f6c87d11c2518c2b34de58eb214743804dddab7645ea60ec6c71839376e2e885c524a93766136907e9baf089c10d81029ba7024c07c93fe923b067448e4dcd8ca60a926e5c05d2a1d37162f293349b87025414380d89b830f74228931883ab08bc11581d50c7d043e0878d228f3f00dc3cf4dbf868e0cf43984dbb86b60f0c27083889b7318eca894db781de124c23080b3003611026d8c58f0c8120e642c88389b5f4824167923e9b5756b49724da981c601da6ccc829071536362ca8d168ee71b743b994809af71b0417f4d7390ce21fc2b44d6f8c82083ca064d6d86120bfa6b5c491037634126afc63b0885356e0af94b29aa7049c4d84d4f89a613b26a3c3c724f134fe6bf81d9041e097a69ec30728251bc62c6806b00d21bc2696cd1704465c9a68bc64d28491a8e05786a29a2b194ca034777860e1dda689c0df2381344632591aa9a1f0fd48d14d0981d65422637c65118dd341e3658d0888fb09cc7f1447b88fa1cac23d4d058ba23cb40384d0387b200ec03a4d0180e600140fd4cfb910a1dbc40d93532e9e0cea67cc6c92d8533de150829f01b1313e8b382b3189d04c602b9341026133c6024808099df1bac339875099d7049c9724cdb81f251c2669d37919a34d5497244c18ea20a2c2608301022a05d2664c285107d331e19380d899774514846814f232d32e61338265053e08ca65bc0a32ad132d6026807e994b190476385f6993b315c1534c978122025c2404c938126025c2a14c918d661ad408c401d8612033c198801c991303a405a4c878b7a16dc2c8839e98f713542734c6f8b26079c2db4c6dacb608ca57ccaf91bbd31ae018816b2f61319e28c8e20847f084411f493b927618a2625cea11896367a630c237066d317e0498095265d2f5604b8bd496eb3a840628b751b51315e13f82850c810ba610882e898ab47bc87c823d245129fe2c785b714fe314e02c85b498974ebca2382391d3d309e020902e8463071c118442f8d7e07242174be980564f925eac36500612f0e1448232958b2b146284b758e1a3fc48534b258c4a085258bcd9901892c061b88440868b163c1a24aff8d964eca57ec28d040d2be66d583131b0d2b7618a833893a7152426d816d1956150a444c88913a52b4e5e08bd506262fa2518ca3129d22eb2566c2b32ae9044e08986c2958b32cc1088d1294ff163c32294c30b6d0d161a2864094630c5c18e8bc293d7016c4b349d5851e081a4e9cd8d063a34da4e2c3150e76202c17649bfa6fa067a462c0af295522fe18a923305d922f63659418915f13d456e436785860d9a455c0570269222618b83151a4d21762a69498909b042c08686c290930b543814819824a4dba3f7c0cd036d1bc630686e90be51bb62a794568d47153c9d6468d9b625a2a1a2c3450b1e1934322849f0ac1174e18a938084b3067412c452f895e115a1a2c30f0c9a153438686cf1ec1096e362943680470c3c2c7864d0446190412d802302de3eb418040238b1e193411186410c8a127c37884410046025c18783450a5e1a321a2c58f0c9a088c3208645093e1bc4220802304b6025c1a2830f0ba61bb413145d3861e) (ReplayFast.packedGroup 6 0xa8e066828905452d2e04696a296933adc57cc68321912b1e073827b15870f347b04a9788ba3992544c53f26652a160d1853f2161002686285bf04da0004aa584890916430433990ca8003000400493628ce716fc250806b0bd6177c85a90c904da04bc339873501b24314078904107ca2a248618a851d792a2604784872a952a162ef90c901e241042f590b50b7e3b9c7728a97217a2a148578a89059e42fc7d593b727792a5e07885df09421d3c422841d02962a22339c5df219219cc54b4aa19d7a430a54bc4a10ac215e45464a8986c617ac7738ee508c62a5c655960d0c4218ec3188a891cb92a5e03585df219204bc66490b908ba2a3634390c495130a443a78dbf06612a169fb9609022217a22eed0af2a6a55422ebc5dd0bad231e1f788c694eb29d484e83cd24ed29d61e083c7215122264448af894d329a411d823721a129a6866823922dd299e5338a69169604945a44a698242048c6234a67958e2a5c0938ac294ab551c8aa4a4d949a457422890c4949b114c22690c2948b3b245048ed084271b3c1094a438a423faa515d03d203a17447ce4a2180b20e9250ec0dd2b05285636682df1df1282602986cf1411283e428941f085128261b292388f2b1b3c00c879494071b3416f8f1693ef2a9c5598127152927c636689f1181613e461449f18d9a13d427f8c12937b303427c8c30934f128c1de499f933e17142e3901e933f3e7c2e18f8e931f1b3416f8ec292ff1184b6049778d9a0b5c7f6496d80a6484a4b2caa116de04945ab495f8e1a1b0c17a864492af07643bb4947aba60362498c57301f20d2c0db492781ea33c2490cb952e422f82486c3cd0782427a482c0f311fb013404048f987ae49fa231c4630a7239fa402c019005e0e8a369c057299119ee09396d12635182618896e68c0313e427f8a548a33049c98d42d18422025c04880950126026c87690e10846057c50a425b8a9a3602097c12f131e1814304897f12d2193c0639405072a12f4b248c96825f255c168898f018e04bc0d7854d04b6046cbd2830f0c02146448681251441180647e8125133d146614c895084b704bc12d867b13ee2014369898f0d8a14643004805931e181453346d38da6108c300c98f0c0a18045448a8512a24b0c14c89268da7263c3028a428cf7096c33d897712da4e0421189888cf74e040978989131e19ec4a889648cf7263c3628683116a4c6c44e96f68a3322d498d8951113a1a7c3418626825f0b440d5851911e24e044c786ef05b6005401282d1035604bc12d867b067a0d0c50188f88cf7025c8a080952256024c88993e522760b9450489ff0846285228cc2d10356096c4c786051242251c533812128364c6c9bc82af25d2283a168c98f0d8a0b44302892114ea290c28c95bc85a3031c0db895f12ae0b440d8830d01220254328826503b224c44c742d192be031c0db81b1061a096c4c780d1019e024404a85f925d24f9419282af0d6a1afc188834320de0974a038a692f4a076433d89a7148a046c2f781f705a20b2c4de42d18da61fe4401880511920b44a2c89050a3227c24afc98f018e06c40db86c5012e02544af92e927ca040c19286bf06224e0432389a70cae1b4c46e495f818e0bac0db49318d8a24c44af49518d8a3e92495c0e71cbd23e600a8025025e02444ab892b12da23e44a88121013642ea4fbc98f0c0a28aa4d3c98f0c0a2a32493c98f0c0a269a12dc0c704b606bc0498097036215142a186c125d20baa12dc98f012e02440128549282606ac2bc85750aaa2db43969309124e00949fb80970122096c4f2890d236a28724f2ceeb1e85096e369825b13c9249e01293f7012e02444fb8927236a2932a09c549004a031c0db830d16d9501e04880951f2129762118a5d0a59501604b8091072a11ea9ffc6c929114fe611d8239222d4ba61828c5ea587193496f4b138d8e2c4a83bc653258541ce04b80952c35411e35a86bf0bd9411697486429e4700d479149c98bf20f4c83b498f931e411416a85f91dd2411c38189c901a2158a823c5f91dd203443ac8560a08b0bac06785f9012a024c9f2832512a61ad41a095d8a087193cac38395192d29a604880950ca229a2548d0451522410c11b9046952308e411d9072951f0b8cb464a69860e098a4e7d0b30b4642fa4e4c09701261accadc85450a8526f64e789c92f0a26f2522ca4514d217ec5214a698bf62a34544978514cd29165478a9114d25e1452253f1863a50ea9f2c095012641c283ec09501260c1c1805071860a0c02822d04520e208f483e53b3855609729d8c64f28c94e96017802d05854e4e32785b4a34f16348d34d818e1636029c1c58f005a088c1608d1725660c0c24f817108814e0604a809725654dbe11183070eee03b613280ed01654dae17d86c2a6cb0adc08e82c8a68f3b749a39030a6af0a443205341a96e232a7d8d34119d92b3e1e683d91f612a665678ae5024e2a627d8cfb120394d1e1e6901ca6830e1466f533f8b7e185a992c53f0ab54c7607280e31f994c66aac85ee83fb06ec0fe5311894a18fa985d73d18454b1634f82c6a5732e043679722a55f1b3c366861ea55b3f9c3b88fdc9cf711840778e7aa53b4ec42d24fb1a01a01649094835906a06ec1368fb0a53709ec1368fd6a51706ec936c26d03f549a60538266904b4f1c412523988ce))) (q (ReplayFast.packedGroup 6 0x22c02f879b106e1e6443c94c127a2174407e802d067e0cc4195873305c2199c0b486210a52419c82082ab266e033486285cd2a62430a1b7c13d218212440a590af034252c404582a3216a174478d4321803e009406d945701b2125c86242a3854600ac10442a380564fac2df90bd054643242f085db06dd058e09e90c1029642bc04581a101fa52c427590c700be1e643f894c127a20c842f481628f5f04f4860814b215e022c0d080fd296213ac863805f0f321fc4a6093d125d63c342f4c17d066a227a1b7c13d2182432c248814b215e0684045805f296203f4016802b29d242e4a1c93e91c8253043cc80d7216e4f4443c82e502d214a484985cd218618941b786668547052c09e815b0bf20a8c14782048547324482385ed0d7a046209ec9cf20821ebc2df85e9029642bca58802d1f9e42d416790bd21760a8c05d81a1027a42c4250834129f242dc0df81fb27aa1deca7342a39f9e42d40168025029642bc2f482cf217a52c43d785bf1e8a273c82090512176404485c833f0a564314a2b8b4b216e53e4858808b1e3e552c0dd83bf21660a8c9915011939e41047a287af0b7e52c401694392022128c99183bf0002552a808d0cb0d064324865802d0d0a4044862505185060a2485c90b728722d2a7e7c7af005617ac2f28efb28c5273e2f4814b215e00ac4e790bd059e42d47e793e907ee501c86249cf9f9e1ebc00f802507660ff490990c901b20a4414189ce9f9f00b400b91409e8b50dc24285e9029642bc00f802500563f3ca9a943321963d1485a82cf217a0a4491c80d89f9f3f3c05e8485005a539a7e7c01f1f9e4b6c8624fcf805a121499185e907ea43243b190b924721dec9ea84850f5e3f3c85a85eb28b13f3e3d785bf0bd2052c857801f059e50b485e950b216d1d8e0a590af003e00943b147af805a4b223b1c76301f642f4aac82cf216917a6250802d2646052c1df85e90f5a1e040a490410f5e42d47e790b929b254d41f683f920a242faa6cd43900f537166e290c8a9370fcc1fa83eb2a6a4324a6c90be9f9f00ac7e7828129351ebe0a490410bd21eb43c087af27520efca5894f32a1242e405e8fceaa130efca588817902e01daa79cda9102f00140fc45e9829642bc0168ee71dca53cc85e9509018206848588115022e0ef4a8685e9218a54ac86583f5102e4322a86cfcf217200b47738ee5077a17a48895509a9e642f40a590af01fa007c012814502924104a9a83f307f24314864919d20dd53ce0a590af01fa007c0d2814502924104a9a83f307f2431486492db1f9e41ba9cdc0011e353f3e0a590af00be52c407e802d29e60a14140828304fe432c85a90bd216e06940468fcf2842515c862932307e60fd486485c504024ea41fb87af208254d49cd54f3803e009441f549ba936546c86554e9850208127e7d45f1f9e0802828d3bd21911eee3dd945f037e0b3c0fc4b49a872174482890b30d0a2d2486254e780f60efc99154dfa18616fc71b54ddaa560362a5fc74b0d8552d6119962b045952c6134802b27d2007c01290b504f209b485e90b9233a42d413d9489894a432a507c48b094e430c52694890c4a0d74507501187ea4042a4dc48b0922123c86290c12186025c2955493891609f4a10548fa17a522e0d290af034653ec858539184fe4e42a32c5bf28c95226a2b84a72186293424384b4a8e30a14a3840078fb64f5441b877b075a001c03c4b2584ee2c92a43d0f1216951de8658f559eaa42eaa32c5d1041a42d2a31d0b92192516634190caa8af0394a1b5391848e4e42a23c3f31e5950e6071943782924102a19c4910916123c86090c521860fcc75e542588165432a0dce41011a42da967c247054d205e035812f01b20a0c40b51a381ca372a775c53b2126468a749c0f721711e36243835d08510f3e14784a30cf105263c690c1079e3bac86392fd002e052427590ae939f205c865478d8f1a43241e7806501e204bc25080d9051e273c8654e7f87ee3a5c9674a8d8d0243124e7d559102f1a0c85c43cf8f1a432407883cf2196205c85c8623010a4bec859804d1dd6431c3408e9307ee431240bc78d15f10f3e85a878d219203c4a0d90b9079e430404283f715190f3e3c690c91dd6431c73f90c5259a42fc1ad83cf0b8e09b407892fb05ce00cc85989cf0376205a775c78d2192394477590c4a8370a140789419a2560aaa3c6d4190f1a4302a0cc3fd10d9504e1df83df076e0d8c85f5407850242e414791128227097411b8b7c822304440895405837a09cc0fd53b7a76e01da9bcd2a12195484e07a90c501e642e41fe9212a6c7019407980d8a6130f341e890c525d315cc8634275811a09d4a1052db817a030424484870916430486190cb012e38dc664867321714b0e24c874f0ae6158291cc0bd018254ac07b8489090e122c85c90c12186432c3398e36a4271a1c86451b58d0a42e2732c0f12a564104732916f80723eaa8aed3f7215d45560179322a2834c8c0668080a27713ac863512b869e42ea889c6852195434634290c48f1b1e340fa90ae8f1b13ac3c690c6a19b15d428f4eeb9dd641be34390b89f57039403b4eeba1763bac14280f125b53bae34090ca9cff17e407883a9094e13cc73f8413010939fe02692fc9ccb0f341e483c12082431c75990be9cbb5bec0404b6f893a468a5b6c3f111f9) (q (ReplayFast.packedGroup 6 0x4324895814721960fd41f790bf094201ac80290b70b7e38dc8628a0f0aca06da0f2c1bb00723eac0f287cf0f0517c632c8c3c8a5716fc8784003800616fca438003025e17142e390cb21820986142826083fb07f4003c039276d000e85d8003000e034ca6640078292410403490b500d643040338007217a09e421687af091242ec862834f2899000e35390cb025e17e40a490410fae14ac85a85f104f61eec80280d9216e000c141942d217a4f543bd881700f6052c8579535034a0b3ca19939a902f052482083df07ce42fc3f690c68a571a9c865812f2ab214ac860948d2166001c40b452b850204bc29547d78fae521a40bc149208200e49e6849d21851f5e35390cb025e0524820827b0f76401406c90b7000650b49ea877b0fae430424887ae8faf052482094130292410403d80770076052c85f953506c60fb41db47bb84f604bc0a4904101ae121400387af218214ae2958a8c8f5f0f4c3b646a7825e1a9a3d6c04d25f51e6e07a8e7e8f1309fc9674763893e0a149b1463d89120f047dc46378d0a52222eec07109d6457223ed43900e21dfc23e4009894e50e4004442da15e06942ee436f8b1e16ea199c03904e250e47b08077216a1dec03487dd04e253fc7b090b71b8642d2190cf552172432485d85e9218e03e4a1c8499066610b485b877b0fba0dbc85a828f064117a607c8499284910b60a49041093201c4279842d08fb01ec9fb9534885b0f741e890bf2182177c99a436f80e24f54a168f070b7e4fdc85782cf217a0a441a086790c4211f2199c0f9093202541458fc7260a01ac85790c12276102cb57432180d217846e1956f0cf242dc859862129fd08161b188c6828b194c15340bd8992152c2664007a8ae431406d9015287244ac85c4003a08250e485c9457218a02f406d807101ae0a14140827f219642d485b85c5285a1f6c41b800321820f4c0b1800706be0d6c86190bf27ee1174a9a857f07fe131a001d041029650e485c9457218a42bc85d834f00065134a9a4003a87242e414090b5050642f416782852196171413f90b7285a4f543bd87d70f5a515c86280bb028a000c03c83bf07be529485f41ff8c9a099a0b3c35f091e4f1c1d685d1216a16fc03188230fba023c0388167216e20cc312852903fe42e414082070372086417082e526fa42c20ffc071287220f40d2915c82cf0d7c24793c728ca0eb20b1c3d329f904f607d9470810701c401380150052025c09790c32192123486085df07ea587a038cee71dca00b409e90c100e242c408a811701061214248848d0912432c86190c50a7e173431b86c30e964b4a041c205216a04f4860814b215e13ac863808328ae50e419090c52172035c2b98763050a09fc2ad90cb216e174410096890665020e09e90c1029642bc27590c7040a42d403890b1003e009404181a5217a05242ba82a32082432c0b18735218a2b1c85c883f06861fba0b1c5750196035c422855b064e05b40da4083840a42d409e90c1010642f40b1828305120a4485c90b7219602340df85d12c59058e0ff816302ce432a0ffc205216a020c85e813d218207fc10290b500e242c40a590af00be52c40158b4b1e3e42dc0dd82f929ee53e48599557046a0cd49cb90b883ff16fc2e89378810704f4860814b215e13ac8638205216a017ca5882cf03fe0dbc865816328421dfca2f842d0b8e0eac8648f3d102e020c859442da962081478d90b48107020c820436f83fe081485a813d218252c42e88f1b02cf04f48608205216a174432b8071216200b400f8025011a023c4c190b72186127429f85cd01b2059c31e965c83ff081485a8071216204f4860802d01ae07fc046808f216e430c145853f0b9a432c2b1863d0ba259744c141ff840a42d40a590af00be52c4a10945f03fe432c1458f07216d07fe09e90c1296217440ff4205827a43040a590af00be52c410280d7050e0a34140828f216e42f485c90cb011a0694a1c879b0f120ccc275855b0aea431a199c071216204f486085290a7e20cc86142a3894a1d3c4224169893a4c920b1c071216200b4015808d011e42dc861849f0c7608cc0b885cc80e3058c85e80250f5e42e41b7801f0bd201c4865815b027a430401680170e9e05a424690c31b7210b20b4c0712196058c85e874f004a1ebc85c836f003e50e42f480d9029642bc0d0808b00be52c407e94c127a20ccc17081690a52059a0b1c7af21720a8c85a814b215e0b3c0b147af80e2432c00f8025050a20fc2f4c071291110b619997a712a5058e1b7943900e2432c0a590af0342022c09e90c100be52c401585e929821ebc0b1941f09d642dc17090c7094a08cc310863b21860d7c21685290aea156a2f4c13d2182007c0128485091253721b7d43900e2432c15190b5029642bc0d0813d218252c407e802d01ae0a4414590bd216e0b3c17287bb0f5e05a4246852921861734338856280e30a8c85a814b215e068409e90c12962174424880710bd242e4a1c836f059e414485e45e980e2035c09e90c1054642d40a590af034203f413f8283216e42f417282cf09d6236c1b790c70fa6515c9e890c51ede05a2038c321027a430424882a3216a052c85781a10116017ca58879927520dbc2f490b9169201c482087f1800a05049ca45e9829642bc15190b506de42ec16790bd027a430424881a12962) (ReplayFast.packedGroup 6 0x2403890c1000602f485a826d02924104a1c805d011a2d2ca1085bf0efe020c85f83630182587488940c1829241040018073218a1dfc04190bf00e243041df83ed08f9020e01d83d91f5501ce0048071218201ac00180bd216a09b40a490412872017424a8073064204bc06c828b216e0234041942116961dfc2df93bd25aa42fa041c07300e243040358495064204bc06c8291291d01ce76790cb00e2430400183f515f1002603890c100d6000c05e90b504da05248209439090a052c004842d2a6a42f4a8590b70226431404180c121964b5424790bf218600eca56807307ea1dec86493d50b8a50b2089c003017a42d41369439029241040a58009085a42f403890c100d6122c24390cb2186025c96040c180e2430403580832196123c8618485000602f485a826d28720524820814b001210b485e950b216e16fca168ebd27aa1deca4d4083800602f485a826d28720524820814b001210b485e8071218201ac04192c0801350cc86580c100e2430400194390fda42fc00490c507e619ccaaf40098292410406080712182000c05e90b5090e0f6486180091c6d01c603881130182059a089c0bd216a044c86281f902924104001826d28721db41df8ece82cf4fdc0b341f98ba2171c19090ca82cf044c8628003017a42d41368149208242bc85d81670b7e07e486583211e26430c08990c50af213ac5028169218e14e4498819f116507e60a49041000602f485a8113218a09b4a1c8f61077e0f44863857325cd059e8578003017a42d41368149208250e402e81672196174424889831e3e1fc478d41678226431400180bd216a09b40a4904128720c8424c85c707a63c4c861857920f642dca1693d50ef601ec9de9535217e0ffc22e84c68227000c05e90b504da05248209439158e18dc1e6848921961db42df8113216e025414580d900ce42bc0b388eb000b017441e94211b961deca2f80051fb201ea0b3c1a502cd044e05e90b502924104001826d091250e41e6876d0b7e2b1c865811302cf4a8485e4113817a42d40df808d09120524820800304da50e402e807129165084a2f81f9059e457205ec003017a0a3c86590d1017a000c08983bf050e42dc046828d217a0a3c865826928720524820868321920fd420090c1217e124401d80771b961dec0d181672162430c0aec57902d1044e05e828f2196000c57c81130cfe4302089c0bd050e42dc046828d217a0a3c8658269000650e40a4904100ba1244089815d21862a5c1b2845d259618846d883a1150a01643cc90b30fc653fa0aec0bd050e42dc14790cb0c4a044c06b8003029241040ae90b3067e0cca0aec1c52a05044e0a49041217e0f1c0ae80bd050e42dc001829521ae044c85942018afe149a0aec0bd051e432c248828701ae000ca1c8149208216fc2ed820302ba430c40b90bf00760d6c1e393c482bb432c85b82950292410420f86250c8e2fd41e390bf2a0642cc12e8237171502f603480bd218a5004861820102ba4302100c0bd218a01a424a80d9005204bc86485e507ea4d2a0aec0bd218a01a400181492082125c6e180d9216e04bc19090cb0c4a05741df8333216655bc839898882bb125c0a49041099a4c244b440bd80060a5405e906f219102f600180bd0bc2444a05ec003052a46d4a449604800742e400190c902ba02f485a85e521e102f685c815d00d602f42509004817b02f486290b902ba01ac2958003219242dca16945f04a2080425080d8840342dc04b89850402430a128d0b7011a515c0a4904100ba0a1414190cb217a523ca4942018bb2177c32390cb0c4a262205ed0b9000643240ae849504ee42d4100806b200a42dc0df83f5099a02f419090cb1a1e14ac1528dcd046a09443e9942f164a2a82128c2a51dce501485982512176526416b427785021794b024201800643240ae849507ea3b9477384c90642432c0359005216e09dc05e8d0f089614ac0df82a705060d2485e845f08de430c85f848f0c4a0d7421488411086517c3f188790402086418e866682bb44ac0ae44c9899202f426686a78ca64ca20aec89f000643240ae87d72182052482087cf2186205c85f83c72182000c86487d702ba1f3c8618817217e0d6c19086a72195205e20081728f9f4304001815d0642432c24887d70a560d7c19f83ad106250bc15582a504fe08d485b81bf16491a9e2488d051ad606fc8599391216d0cfe0a49041077e0f4497484cc82bb1f5c860852b218a1f3c861833f216e02548029559216a205c03390af02924104419815d04f21a9a419c1a50d4d0cfe860852b218a20cc46390b5067e052c85748c78fae01a41408e8c90671f3c86190c1218a20cc44fd49d216920ce2958149208254c4418942f037e09cc0ae81472196523c592828327951f3e3e790c4902f24b480247cf8fae025caac90b521821f3ca3b433f89120524820945700ba42ec19f90bd291e0b3c13a945f04011f5e06b94188f9f09ec0a4904128ae2b0a3ddce41291a09921a4cee71dca0d2485d47af879a3eaa353c343217914ae29590b50b7e000c864912b028e432c2e890c10d4e52b43d790c51a1e4b5424a82a5017a4eb23d7d12b2606000c864912b028e432c29590b50ba243042df86a7295a430c0a49041216e1ebc9c390be8f5f1894253848f00760f6452690650b421862353c3bf0006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f7e33493b89fb3183cb464d1f893e1102676c09104b9060e0af81270305326633693b88ddf1bbc16b4b5b99322d6c0938d1e90f3038c43c4adf81ba4cc256ac1a30342467a2eec5dd161e049c56a4901ac862402551caa323fa048c0908cec95472c64551812715bd33461898f7a98cf1b243658b9a8a27144c63343b581be0ed20c1ccd103053f562dd83ef0b6d3f3e99e87c09f8f0834103828f1b613ee618e936c9f431b743728d869be316546f84e8d97163a32486c3cb12193e0e1839022996f0c3465b46ed8c9e1bb20a1c5a102853dbe24696809eab11343c64f4587ca45ba353c54b0d4d205e3868816879f17ac1e74e5d81e639723b1c0970ec5312e9e78c4a9e831d3c7f14f3d81223f7a3dec5950f7939363868e4c9ccf03747334f3b806a3cea6fbc4931bed36e624f8db89b8701a46e1401d80520072493c40d124d3c7e324930c9cc302247304f1b8e1a1c2c35786b70cea17cc251870f266654840624f1381de48da786d2350c3d130619484c098d70c246354cb9861632e2783c6e929c125ce36589729bd31b2c6f44b7581c64f32281c71116e9007600a801c82b3140c0ac450f860a143a773cebd294a11fa4ccc63f0c8a128c4cc4ee581d64f72765c0eb20d93a6e02a93709d1308e47444173892605ca74cc53f275529d6145863b28150e861d08a7507a20f241e1909a87430e8474c83dd07aa428274cd27107c6425a1d0c3a124e53a56146820a8cc30a5c330868a9d27161456185fb2cd656ba746c1031d17194c95f4e7f910a12cca33453d8d8214f445c4e658b42185a440c1411c2d20ee41d88808f571ba4b13963b0f565a3272fc6850675107620e8ff30835395630895da9c2f0c7415c87729c2711ac6554e0f8a9636026fcd5370de517d636485f49be7194ca2447d38d9e59c2276c6dd09a613b4434967a87430e8493f4183824e060a3b2c4b325210ade32d865f1d29078e74c86591d3504762a3864f08660e4c240403f8376018411e803f01121f4c7ea943f0f961d940bc81e3056e047498d4df18cd24ee4323864d1d8d373636386c91be516662ca859904652c46322863f15f70a2c33e4af799021a22281c5030a0e13e457b48af915e2bec6f88505162137162bf8f4094d3015c1d14985930a29a48674d6b81ee06da687c1410fc53416b798f4c997716c430c4a9f88462a7c3134c3d8d92516a5c5c64b257d1b16362949096970c94542436f8c920dba5a4c4f517012cae3ab830523212c9602083891caa027a57cc6cb116a1c4c447880315f12c0e0ef888b0ff62be696285a695b713fc8834ac78cb657ea561c4f506412a8618a9480951b178471745bd872a16f2542c75706ae283e6648750939f426c227909891b743548d048c7918e236c5ff498980ae5a541d14985813229a48b6823d230125a6070803527b254c24b2c36d2645254e00c8fa092630a34195492d819606ba475c02b005e5f749d883a291b755dc463837d17e1231e70b9576918b25944628123024e2b6a462cb15024233a244fc75d2c0521e61728e5e9087168c03c967507191e7e080879e90670154028819e90630844bde48178c9a5a92084c10902e91fc602780b28fc704840ab8b03136114b62b495950a591f5e3228265093e58623e7c7cf0bf6180c5f847cf97e6181c61640bd9d1602f23ccc64b2d091a9e35286af0d4d1db617c8f488cff012c03f4673a8a216e2333c64d04460c1c13246378d964b1a256c325095917d6091945a8bbb17745b5812119c51776091812516a5176e64684b118e517662498461088914ae04b849d01b1138e38f872d06ad131e25e92f288fb46548a1814f2115117e22f8b2b09ea2c62237ccbb08de44340aa906088df054c0a8905488bf13fc27c8b10885b275432043a194ea0f648514349884653c4298433f8f0e1dec46584af1e750cce32885ba8643134c1c284e2854719341118644850f10dc98a428181925f2c07c8df908fd09de32586530205094636495b68407194c4624167852203620a4c4672e95044e024933881831184a4b801b2d8d02f67098e0e80e7014c5ea406f8cea19f424f8644801310c4001c64b27710006001800101ee42e413790bd04e2432c00490c10bba0a8c8634009800609ac85b8271219609b476590b480070004064800325b654aa001c0031f0642ea001c0011d26000406d8149208201740a590af217a0694039942128be20f43bd80cd017a42fc00190b5059e17d478d94f3001216fc03787af1fe64302001c1492082000c01c90b3038a000406593e88007052c85790bd034a0524820805d0002036c039883d0ef602f485f80cb2a560b8c00190b2817b00040a49041010654aa039c14b215e42f4a0d90b5059e256a038c57502d1000e0a490410002036c06680771cca000a004d52b0001000e86083e51b8900060008073218a01c4860806b0006052c85781a5034242f485880932582444a000c073218a002403890c1000602f485a826d02924104a1c80c1217e00ec1ec8dcb0002023ca6f40c1822642dc04a800900e243040358003017a42d41368149208250e402e83630182508404790c30936036414590cb02ce16fc00081f9877e3af20b3c0712182023c861849b017a42d499a89830b8a4322060c071218203049918073218a01c486080030946444a089c073218a) (ReplayFast.packedGroup 6 0x33225eac01318d52f160098bd48b3f004c2cf41db8026076a25bc013096d2e2e00997a696cf004c9d84b37802657a257ac013200920fe009883e95a3004ca854a35802655224efc0132339273e00993ee930f004ca21473580261cd24a6c0132581036600980d88977004c25d4031802600c2190cbed17ae0c846e6876f26a62cdc5cb812713622eba492c12702462b423e4cccd16ce37343b793531362350a190c9250d9a25e43a9894d1d1a2fc46e68987020623543b7885f26a633841c2904713be19a43d9832106222e2c3e489cf2dca28d24c3cbf1130e2bd25c5c4f519952bd65d78bf51a162e5a4c3c9250d9a25e43a9894d1d1a2fc4385864d115a1bbc30c917b09e61f3c5f58385130e5c446fe494d924a25e4366854d0ea62fc451b8dcd129a235442f832109e62fea51dc6f51a2d28de6f98b8b028528d66e48c6493d73af42fb49df9bce2b0c70349cf9a762b0c6a049cb89ea15a24bccbc512f22fb24c8c6532655262e32996a4930f0e14a428c8293031654652497d861a153c70d4979955e313c5cb496f83be2be24b3cbed124b418c4928bf692c3194c0578264924b1b5c4924959900e4a5a4a6cd3b15ea336466246f7ae1e1bda492c4f92829248e1c2904692070c1c7b548ff8d7e3eb432048f584465c9c15140b981725794028836e91db23b417c8e3091db192c21b82870c86165495048ad86125912445c8ad1ba91f267028d412e8231a237ac0131a491bbe3348d8c8d130ca433887508b4b12ac8d144a98c9a1cc21bdc64f25e50a5e30c917a822303dc981406781f6556202dc11127ed007e4e79048802723d44b784a900b65984033801f002613ec09a81ab11da590488740d584f641b2069c64d0c8103260a082b118b101ae294844080d314a40b24065811e022c8b4405b80b6259cb3086ef00ca14744c5406580d2016c03289810dde262c308896680d301a4035917b0de901ae14b93a105b101a64c08065924625f406486f522f60dec06486f522f6034c2df80d50cfa17ec034806722de0194275917f0ba246fa032c06b00d2019c03290a502a646c21bdc0d3066216fc06a867d12c2249448185fb0cbe0c5c93740c98dde262c4f585f912460a5ca0880c90d9a1bf44be85850b4a25341bd9077035d16964b0806b00ca5a7c47f87c91036129c445841506ea16921bdc9eb0192248c4be85f90d12261c0d780d5019239341bd46898d8e01ac0328659110a22b434484a7082a0dd491749238dde016c49189670c26262a491c6ef131603542df80d300ce45ec33e88f512de2644b2084fb0cbe46f247fd26b12c10c4e1898c612531232618788c886f7132c1bd48c9815e194c13348a98eaa272a37ac2d7052d1bbe377829792de0a5c45488fe852f22a414b896112b21bd44bc911113151bd608d857512461b5c27c910711922084034806700ca1bd419c829506221eda4acc8a9052e007c009895913be04d427c914493bf0a5c454892292b313ccad189229153019c032801f002604d4b4e846e8de336bc8cb429b8dd21c1214bc9eb052e3d9428e9660852f26444ac89610de21844069833101aa19f406482ab077e0c5c035806900ca4884921923d210a47fc14b829b1ec11bc645480d31dd20cc44b0805b23223ba4035806913be28ec51a83170de245b47df8a36a3233ba49d0805b13be28dc2fd916c915322a47749662a303181436c8df8a2df01ac0349218912f161444b516d80d2019c8e8506b8b0a17ec2d24c7180ae31c27b5c7110c9a088ca3983010d5a1afc3988f6b1a2d411e36396229a8f1b0c17d8e8296970c1419297af1695331e6638a848df71bec8558d472501139635f86b50d761b042f984e5208d243631f864505163a0a37dd06b121a429219bc6fb066d394e3098e530c261c0435885b88b27164c0e285b6a2bb4b04295863ea283113c465513ba6162e7a895c15f1179444e04980d8a1df418c7f640e7a22643dc07390eea227037c0709226a1cb450400c90e4a0c7444c3029062a227412c5fb50e5a7d2035c99148f9878a23e286cd27b250a0f04944482588a601041e0835b0c7a20941c550d58112023c87250d18d86433e29d849d1601432e18382fca19318947aa50c78cb6390a050c487089e12d4a5380a088bf11b422f50c1a182156a862d195218e461a26dc4db2189431e342919aa18b136401850c3a4ca1a1491448dba1aa236c86c84532365131e32984c6a183158c3aa8750a17f1224245848724f942f63419226a1772e3414c8be6a173012c0f842b7a66e035c15b50118c26404285bc58f193332645884137826e54e42dd50b58546127c68b50b380a207c24abc29512ad42c6326859d04421902487c153121d42be03b8f3b006e0002851c30704463e4284cc6cb2ed1357e24f8d5e82e305c426d8118934302544d050938c32185c1fc8f64a0df0f346ec44c981f64c1c24c84c9028d41b606e8f60a0cf0c946edc30505f92bb69338ddb24152b9657284fb09f22bb2572cae50a0e3582832d3f9000141861529226856f03ec26641e3856e078a41cc0af0ca65aa21f4c4f7268620e41f45051861e2d12777c49f2c2d17fe2ff85851ddd339621b800295af25942fb499b95ae14044cd8ce495af2b4427e8ad6a0831b1cb8e5023a6b614c280acc57266d24060928900a0230e5478f4fe3883e)) (q (ReplayFast.packedGroup 6 0x4aca697c6690b2a34ba72bc211183934be1d9849d1be2597254fc58b02be2a7a549c5871a5d29be27a8e3294931af431f4a17870a48ba4d5ce57070a38ca41cc54f1071234e32c958c883b234c3b74225844a1072197c291065d252e2118a2885a32a4c4a58a17135629241688a6e9fe331f4713809b16e105360a68ff10ea142ae1958ccaa13f1904321859b08811ebe01c87aea137419488a50598e96387431f4e3f8d2e297a2eac5850ba92c462528b109257192c707468b92561a2a46dc3852cf256ba2fac4fb0be9007e52a801f029e236a548d0c71c7d26164c2814f152118be2ce86f50c5e02548b6502f82de152426c843f0a850cc606b833099f31c3cb2245a9916a33e4abd888f0b51382e06580cd0cf918be33a86f50c7218bc0678e0a91f323e4b94902f24f20f2493a48f9a1b223e493b83cb24e540be1ea83c325010ebe1b583af162103b6076825e9bd74a4c6f54faf897a192c9794a7d8e1a3eba52fc6c72d7118063008a5f09ea29f2705c59b22da4c8433e4965886a4c52282c7190e1e1c5c38680c5205e25921f0d05924c50f6e2828e0b07ce0f6c1f0909a9333163c324899894ab293452a91528a0b382c28283dd07aa42aa282d09f07c649e2122c2450a0946ce1a080c4a15b00b41d150a9896612bc5fe509da36e547c8344e0ba13a382c1eb83d92159382e85483df251137ae6f584b11c152c1e25984af160d467675e955f22f9466e7208a8d1b61464e8ce9078a1a7262c30f429b8eb60a6a06ad1b12366054c8c990d301aa466a8d9d0f924a6035493251b1a412054c8bc50f3ad5a43ca8d0d1a10b8a171c92b51a1a406170c906519da4060f34903519780de19028c8c0f7193945fe145822aa2df45b496c806f0b364c828b6c6410c86025c37a509da4f649dc1f2909c8a2b309428a8c0e84774784874823b23f1259624184448bc7178c4b25169819606c2680c0e304da0a743fa877f28be34028aed32307411bee01b80350001164e2c986fa8a0b141456551139d563a8c1e08ea495ef196c57b50f3a1e6492a888c1411765442630695daa1eb05046ba43698d8e0da2879d08d078e494a86ac057260229a21f4c37d07d142960b680309a6334c488450a1812a02441325097a4d20362283c2af0a0d41b606594b4a09f581c9708266a09b14fc9e45049964e12c45844111919204444b050058816187a5a8c2652d36099a4b3d189178a080a492c92512ce2d4274dc0a301b1370606e8dc0804b009474d4fa18d962212456c711115928de2a78a369d131b5c7d04dd381ba3a22475c02711d50dc624e8370959f0efc5674b678b222d9a47ac30711e9274e01689d28b2316446e94fbf811643527b5cf6b28451e8e38d871704ce1e8c1324f6b802e4f0438d87190e221c3c0238049137d0e0617c838099f71b2c67d47d78fae1902775c6c70edd0a060528280908700e442148498eb221226e0c0411b811eae30687aa9cef0f4c73b4969889e25a2475c01911d51e7e0aa879e86e30dc47754acf87ca2b3a7b0c64d26dd39f69d78e7c84f709ec7b04bf78d965be253fc64914fd0d1632683448f935ebc5fb46b38d661f2251ac32914691c561928cca8a0f083c181438d871a1c545d9438d8a0e5502156c71f0e46097a129c25305590046008882d071938161588e049e6f172c7384e9b860e00b400b8bf704360362272c6ad09c9381e0928aee95a75b0454b841882e30b040b84a3194622b4a67bc30519ed350e6a1825e9c0b049cb7f4dfd856214624e4c0eb04c5164e4e491b9212e0f5c85041eb8b2607aa6f6c1330001379e18787d29ba70e4c9c94dcd8b1a58ec1b197729b9315343ae934c9b7b1944994450789f2141c5594c59805e00b400d93850ca231626d7c0cb01ae132a6bfc0f90995312e62580c4885b08342164c59825e17e459b8c590b6934c627c8d3093ab081c4ea8f509a875b74131442f8d7e10bc2db4d41824e30f20eac1d50c8534eeb978b9c98973a9c6254ac390b22b0a698c4ff181534b612f90b304c53496ad488591bd9343e188820f2195342e1838d2c99ef167c5fb47738296465a336c1410ee519ae335866d01b127ae4f593b899c31b1cac94cdd842235fa66dc5011a1d3336258919499973cdc3a84cc9819a06ba663c1a70ab626840b79070998b0acc66e4ca58eae0d0c5074bef97de3294227844d21e53296923845321e9007e00f904f089a114c8264befa1ee4964228924896fb5e944c340c98dca032256bc29511912a6e18780af137d258618789608fa31f4412f499ba9f65e724bcd3a512c91f2635e86c115ad0c8611e8b7c852f2fb46e68ca5052e1f244bc899b064125e64b38bef1b7a14345574967924a2a6a190cd3119950a5e65289790642259c19293e5095a1d5c28f829719de3182652c97906420c944b384ad0dce4f9418287570aaa329426081ad01b132960d58320991f0c943ab97c50ea117d626985f48027004c8ae49a180262682641c013222531ae0098cc689b7004c26d4b4b80262d2a634c0131d35283e0098a0e9333004c4cc4a8580262a12339c0130ce514ae009852a91d7004c47545978026165a632c013280101ce0098072827b004c09e41678026059a630c013191d31660099450928f004c4a34bf780265f425fac01319ed2fc60098cda97d7004c6e94bd78026) (q (ReplayFast.packedGroup 6 0x24964928bec9c5717847154da58c3e43ba6d1cf4b2205225e58684b116591b5629f8e1c87770efc1dd938707723cb401693f72139089628e84bd044917f636a88970bf926164c29065213536561c681e29a3714a42ae4bc59c76584c7214a8da52231422f4c1ed1d223dda282c2b305722e420e0c01b0a0a10840e0801b0a0a1c2c3868711005a00bc5468d1b0cea3c6ca9285df018a3a945e28ea322260f0c2f48eae9a372a340e0801b0a0a1c3c35b86af0e1a00b40178d951d4e3b049998bc5017e17dc8898ea3078a346a6cac01b0a0a2a340e0870b0e223a849ca8eb10e1e1adc357870d003600b4017841f26662f1405f85f722263a8c3418d1b8786362c7978eae951b070400d85050e1e1c34016802f297a3bec9f593e91d3e3a846d18d93018a035c147944b083e4ccc5e2937f088a3ac405f91131d4636542258063092239ec0d195271b3d070600d85050e1e1c2c017938b1a362a3477d8eb103823a8268dc70b0e1a1c44016802f1d3a4e5ca928f331b263a7c9bf8d9505ca4fdc68d82cf1b494e5e21086b70d5e1c2c38687111d6238542fb836b272b4e7c062538b8d6e1abc385870d1b164e2c78d8eb10bde38529c5cefb27d23a8414786831d61141638587112c0e020406680f5271614129c9cdb122fa15dc8d35391a85650f25c1c30d0d9e1c2c3ab8d348faf1ba4bbe41d183a24b92143c6510b1e008c111836f0fae0a1c5c142e38b1a1834374977305c6035c14793232c4d4de63fd885926f14dee0118f82a6f30b2435097169277084449d92e4a4b3259492c488b9606222a9bac3cd26e94c069808be0a6ef07a40f38030a6eb1bec03a537180c6023c2469420a6df114c732c3c10f1620a4a0e835b0c7a0e2c2df8e64807f06ec01f926ca6db102465a53638e461c7c1528af504c94d7e3069172845f040c117535b8122025c23f4231820608c227fc4ff2d69495e1929256a6ab51cc35f82a2a69b23a455050b7a56642dcaaa534b89a613dc594467b870a19ea9a1c4f529ae440a955c1d92bc1200695585c103b220024bcc97926454d0636596b0a67b177caaf5339890e113446f42f785ee541a1b6c36d2591461627d8501181544b686c87b2a10344b4840814f230927ae33489eaa66f035ca9d53359c8243c412e5331a6be58aa856c01721594c96b078440a2df1b1c8b7532182822eda98ac7ef2c714c3674a8e2f0f653a5e0a08bac87770eec1dc80cd1d2d4c2e8009252a613126433e53078d0e4982981c54914651e5e2528796959b1b2c566530185322e1a975c1ab08bd157e24e855e953700b4057811d15352d9e637803103d22d9a4e4c9c91a854ba6387854713154b9eb418aa30a4e04cc8b052db8d9a1c2c3a99076a5b33cac7d952d589ee3502960c4f725814b3e38686491b9114ee29d855aa32f163c8cb52c58d924b0646a886926e94a762b394d52c2510b60e2842c9a6b153c69a516f8d921b2c6734d6f978a11fa6adcc5722dd321615986dd02be135c6428d5b0cae21c443b88a31026160c6b75299a6aa0622949c12718254a4663e812716994a26aa18356a3fb536c9b491fca25355ec34e8ce08b531b1c2d44ce58cae3392832c00120ca08f4894516d95620e145594dd5a2da2a9250bc6c7142d1de636e8778886b10d43514c8199023752942c6e11dcf197c3bc44819d7a3b9c24047998c961e628b6c1df154d297e3639434898f077c3638a5e895345b4322849f02cd0e8e04a809104c50e5e38684a8815b02b41cb84c68053005401483a3192d33b604a8cec962308844b040098cd6002231fcb110c7d49f6a5b8f3a94bf1dbcb008a5ea4f75a9c9be43af87620eba93cd5f9225d495e92b90a2a4ef04f4a918202a4eb10142059188946b03d49bd4965805e55c228bc5170b3d08a61148bd48f93192c18382230cce02b4053896501222e2c3e48a3521b210c43215273855e076493948f58b0a2fda114c2290f9123b621b82a311ea1af44764add90422b72076c0ed16a1139e1c284e6a4e734f49bb8776a4e314a42bb4999a702266285bc649216d0dc635e837092cb166c4b24d258a0234925bec54d16f9331e2528cc6921b1c34486526f8d8e4a721c0c6dd27e10bce17983809537153c54d4d47a8f6351a19fc035067d0a062a7828091ff0bd447f44c98b921322837c48920dd42de06b90b68bbb05f42ee484387be210a934c2b105662eaa931c66911511bd632687770cce32dc04880a924ae167c85a86bf0dea05aca395259854642d4220525791ea342c24f8bf49c7f187c7f646c59c7e1b12923c605170d48e618682db06ad48de9d2960ea46b0c3467c40a181c20282076c04f01d948be867863ea44316ec20485b6826f213409b52198d9e16dc35b873087330e641c88bd49c13183c7044799886e2c443cc47d7860e088c3eb4f618e1a10dc3cc8287044200c426d93e3022a52fa56fd34115bd2e0e7b080530ccd26de4db8b828467107c32b917c81db03b43f880cb0465484e55e8aa5157620c455551fd8a0215a28dfc593082e0a5a6ffc5e11bfd12de25b841aa37b025404880c7019e4eca8dcc6691b6146d69c090d8a2bb457414b5153968a301404d8b8ca22b12c455849eb8b2a27aa86cc6710cde0362677c2112aea460cac6425380a2094a585c757064e33ba286ce331c4e143458550c7883e) (ReplayFast.packedGroup 6 0x1a1c90546bb897249f446546b98efe3cea351d3bb22f1199622584531abe0d9490045cd8d0a48322e4d0790f5e4782293c0f723f5136e07590e8897303e490380cd077e12e490483d5079248048009202897303e490380cd0972136c90583d70a4d136e25c83bf267a12e4066920d09b6149e9ef920089b703e490383d920f203cc34291fa897303e40789192886b4714a7d917888634eec89144258d8e233a1f0cf271e4a1cc21dac6cd0ea63a321a2c34521290e4e37183170cbe593a1a2c437216d0b663678d3485771d6c3098fa8852714ac39a820284cb19d4933424782de240a0b3c1d915ad05263748700823b0b6c94441199676045e5cd812115650446664892d19064c1408c410d95a2268486040fb8b16234a053c3e31f95019e35b8d1501aa1944033859122e616d41ca80a7286211c4b038ea11d561a1c6c540a78e36029c04089050196109413140a78e1e1adc357870b0e1a362c625841f266611742e680bf1d56127c1e585ed1c2a3ac2033c7190e1e1c3438880d50896194411a806724a2029c0f382470b66092c5e18f33275a120ca76841f2666129c75b80bf282e3a8c73c8ea11b3e3ac424880411eb20ed2053c0670e361aec35b86af0d72194476083950726413c053826711623a9a053c70d012a1c3c0a480a708e209240628eab1d421a144a68eb080cf1adc68a871b0e1e1c3406a865100ce0994a808a1102921e4a033c71b0e321c3c35b86af0e1a035432885b3192e043413193ad09061724999849301f63adc7588ea501b2019c73c8e9f05063a742fb8d930ba20b946d3410d8e1e1c2c96980a701aa50c432887190b66325c35b8d15046a11e4088810d25fa1c3c3869333282e107c73c8e9f1d423aac05f93ed1d3a3ac424481bf093e059c6c982e503460aea088c0a701aa50c435b8d1525f60a4c750410d8cca38f475840d58a9e0c3c32886cf023a1c342c78a7d022e10c442680d5068a1cfc32040d5823a045c21884b90d9e1c342c7884d00121fbc35181070a9e0c3c53e80af0896194411a863b02220b9c16a810d23123c7c98a86f9077e595493a83f5085a117c84690f901aa2b7a086c6cf022e0474386858f0862213400484b90fde1a8c08882e70316043471882d90a9e0c3c53e839508ba16cc99183e125b615721f0c2d50a4e1d7cb4188bb0dd60f82218c2d90b1e34549c09377162200c216cc3930869045e08e802315360c3c2a780af033e04749c084b90e1a163c68a86cf14fa008c00484310ebe3d844df9507273a00ac08b86c30dd61d0c7e38e391ad6148422f82d90f6d12e608e93810a9e1b3c1878a7d0e1a02bc328825b0ade0d14af7821d130d10c6187854f015e067c08e938125b6393426d816d0ab90476057854f061e19443678431097200bc016801b023a259c2b787110e0512e621880af061e194436787a3097215bc9e98b168f4702bc32894ab086212743d14111801204423d1c30f0ca21b3c9ed857b19f110c600480af0a9e0c3c36790430fde1a8c218870b1a6a1e8c2e6883911ce31bc5b3816d033e1d246b581b7021641b4af548e7a31200242d981109073002480c47a3801219441c997cb036d1c0e09a89be8d47080c07c88e689b700249bb8110886300240c8c7ef0ac10026057854f061e002426d8431032207a40f385b30d46462424981a717ea0364af5821b0e06067c3d1802d02691e8e187854f015e002426d819103d2079c21885b30d4646242498bf52bd6069c06c821b0e06067c0d586cf132200c441c810d14651c0e93d811d214906462a780af11920c3c32886cf069a1ae435786b70d761e8c0c88ec1005622ac0cf443189b60024057854f061e1944637859116ce10c400b8cb924320d1c5ea44db812e031c06881ab11cd10c6004854f0d9e264432882e7086257ac14f834d06aa0d3c5fa92770d5e1adc75887930e06126c2f68d948863069c057859116ce06ac0f48c6f0012153c36789910ca2091c21880d711ce173426d816d2605239e10186a3072a1332218c6cf084a31b46df8bd48013153c3678991015e0c3c328870d14fa4e044738009069a069caf5821d01b210c4af7930922f9239e386854f0ca21b3c1a681a7119257ac2d9821d0d4631948c44009acaa4e04386854f0ca21b3c2c8834d034e57ac71d80091b865f3a471cc571a85235e3658f7a91071b24b694025804a03640ba821b20e121be3288223232d1a2ea6388e50eea36b4484868b15ed205e26b8de88a67048494c89c28a5b1b3c96744ff841e431c299400389fe308c0018b4111065e048819613185e195c616864d277236345e68ba10d963214ade8c19086e2ffa27fcaa11845000e6118aa1000621f443f887b10de230495197812206584c4738c2f0cae30b45f0864d2772107c94b8c190a92205c8838c308007308c36e852d048230c45ff88e32f02440cb098c2f0cae30b4001841f086e306426b88d70d0213fa471cc311846238c4608ada9107220c611452d984614b45ff8241154313d4606452d8a5a308a473d781220652045508d11185d14b660688e725b630cc2a7830f1c362f8429688572546440ca408aa11a23195c1888d0b179914b605784d309ea59bc1ba8d110d46306420f852c91cf4b6c6198c2f2f02220e60688e709ea220a760c6cf0b761c5c3614e7b871a2a8a71dd2df0cd5)))) (q (q (ReplayFast.packedGroup 6 0x483422584990995013e08392071ca2041c9038579009e3d74891404f820e481c966920100b64bfc02787210a9e1524055920503a736bc63240aba412004487484510a2614349898704809f046c904815122f24bfc02d9659002253ec0cf4011820e481c7c4804f032e06340ce819b045a00440558473040a41e498792092f3a532c2364011809e065c89181d3045a013c0c691c50116065c8918101020e481c02d9607008e4b341df840d081e0fdc90092092416480c270806306b600448fd84cb09321a0c906422d809e065c8918107240e15fc90481550459013e083920700b61e4483c81b10afe48248d88155009e448a116c79120f108ae19a907901ca022c7c38f89045636fc1a691ff23f609bc8d1422b80a6016c7b9847723c255e412b824f23f6396c8fc4107820e1e44115404f809e4bd2115c10703a622dc89141d383a641e2102c8b72246074e0a78130820f052c8bc81d32402041c90491b102a241e4891944507e204e62759202820f041c09c85751ad504e60e99201029645e47599079029e448c02b8205035604e2102c107029645e402d81d324023acc83c814f22464be48ff81a500be43a40d8817d0316471408280e10112016c3f69203091247cc8fc827f134214ac906920504fa509ca9441ef8d024832083c1d32402016c3d69079067e041c098c14b22f1041e083817d21d2016c0e992010f5a41e401a91fb01c2053c8918057033204c490583e51f561df4a1f81791ba602748f091f9046a530a098c13123f608142e64131880a41e487484a72406464c0988a690c320d942df8969240904c68fd90e90b6616c48f082670641041e02d81d324021eb483c91fb21d2129c3428687241a482c10292032326041c20281ef22f2053c891813121aa112c2d985c883df101436989252245041e02d87ad20f248248d881552246041ca9c41d380b6074c1df83d9010a41e20e9d0e908a60dd425381d3045607bc06792f9045a52a20f7d07900ba4be4118823527321e1c8ff8217051609f40f7428ba3fe0384044828a84634be48ff821720f20174070808900b608c40be8c270f0e0a9c134828b907a06940d1843484634be48ff821720f2017422980e10112016c1188851109e507c153826904fe0a1441e91f9241a06940d190c922f2471408792048463237c2b281b0845b47fc0498095012e4f948e291f908f60b944ff422b83a641e48fd90e90456114c3c588411196344c34282350472478490691f9038e29d4145822d240a18843c6422b8d7241e20e9d0e908a601040e98015009601248f091230456482c2d181c9046247ec68985810f16003c6cc423188a6010410b8231065e480c41483fb071e1384904432f88a603843c58853184e12d40be856525fd08c61d4882517ae4682115c05b010a10441fe92090ee2480a10bc48b03df2f5c90641d380b64bea008c6232ace47848fc80450b4606f400841cb88a62c920e4c05b0109042ea5b939880df114c2848c2680b701bc35f86b5019a3e1c7c480f120f2072c900810b00b646c442285750a42147c2028ee88217072c90080c7019a032c41f91fb139e43a4078907900de1ad436084b901f2481c7c38f891cce1dec3ee81ef0896113c90283650daa32ac8e28621039223640bf91230216015c0188c6903a64784a7f91f8839301bc06580c7046a08f411c91e123f2072402c8b8b045507be25c81ee8397031c06680cb107e47ec4e790e901e241e403786b50d8212e407c920701b63e1c7c48453042e4714118918b143a05fc11a823d22464784085805518d2072c1ac85a12ced08c606580cd139e43a40789079018e20fc8fd806f0d7e1ad43608f871f12016c8bc91b1029e15d4891932d02160cbc11a823d047247848fc81c918d23b6c115902f04610cbe07c920708a61aea10bc0cb019a273c87480f9240e114c063883f23f603c483c84b9042e232c50e87870862208c2ba932d02d214a41974431a9f646c210bc06f0d7e1ad436080cb1f0e08d411c8216865f294490242179a8e47e2037c4db01e241e40379209065e10c49008217018e0334065883f23f603c483c84b901f2481c7338a1d0ef608d411e8239104647848fc868528164834310863b1eaa4812218c217018e0334065883f23f603c483c84b9086207be50e8235047a08e48f091f900b207bc2d98702842f031c06680cb107e47ec07c9207042e1732218c0f120f201bc19fd209065f46c40aa8430842f112c07c9207089e4814229920106ca1b548e28e350c42433c23180c7019a032c41f91fb01e241e47c38f890cca2d5431891f90d8609ac11c874b065e085c3ee833e865f3e1c7c482e105ca47fc6df832e80df03c407590e901f2481c29392030972033406580c720f220fc8fd806f0e0617242ea85d7240117560ec80c7019a032c41f91fb01f2481c38185f9006a12e41ad86f90f165074414863d07161a1437085d5112a3d3237cc0c7019a032c41f91fb0aea00d406d88cb013e08d411c817d23f206ccaaa8b2b108917268fd91e10b9252dc68945d7880a16cc14b884480df031c06680cb107e47ec22580eb21d203e490384532402113c9028e35219e032c7c38f890d0e1a14905920d16aa19942eb86310d861d2c03745e38d0e47ea293c52701f2481c7c48f87019a1be41fc85e325691c0e07c92070df3) (q (ReplayFast.packedGroup 6 0x471429f8a8902ba00340be8ec502ea05dc00b8115044e33dc08840fd86d60104891817f03f20c8204fc09f06d63b4c04f80e1093602640209123001a05fc8e28ebd2c1a2a2429f8faf0ab5038602d8b6c813f0384767809e81c3482402091230012027c0cc840f2402138480c8ed70209027e90192090082448c006817d02fe471402bc10f01f900f69048041224611844bf8ebd07d60fd41fb920124163c7c83c84e101c647ec12991e10b463032006c0412246072c00692070082448c01e800900ae48240838365056a027c83c828b11b2112c11a812901c201640f9839f0b66106a094c041224600f40049207001a015c9048107056a027c83c88d9046a0a2c22596c101c201640f985af025247ec11c94c323f104a6324805b1939038611a809900b60984aae823a813f003402d8b6d240e041c0068365013e112c026839f0812482c3408687241a1d8c8fd409fa40e480c24480572412041c15a80e10082448c01e8009013e1e2c3c787a110aa04a409542b5879207e4901410780ae4824006920701c20104891803d0012016c902844f013e1e2c3d0812b020e41e415a83bf11f90ad60209123007a481c9049205089e038404f878f10aa121c094c4f50969041e1f1828a80af481c0708041224600f4004810720f2015c9028f992a51015e0839079001a481c0209123007a00241729193051612c4020800901c20264172920326ea1e1442a848906ca025c2ba805702d20c6a083ceb3001b481c04c8009240200341df83c124063af423d8107160d00369039201184e1e2c3d08009231641e40209123007a0cac904800d09be0cbc09482b524060fec083851e856b309c3c58829283a1e1c229808900c60d6c31e838b0ec21b840ee85fb056a297a197c0412246072e07f810108690036613878b0f42038401e81cb001a04aa195cc270f161e8407084e11fee00340e54321812e0104891803d0012399c145844b0aee1b5418dc529009e4712172c3ed1d79098683c91e100121ea48fd425788ba3712027c041224605fc080877b0efa05eca1f804f02c908c60209123238a05fc83c80dd0012016c900918b0f3e481c9048493040b15fc265404f8082448c0bf805b034647fc24e8ad113be013a0ccc365009a100c87f41458a524b2a083d2070332041c903836303a63af490282052ee248349c393230aae035c02d8f871f121a148fd8231028a0e744cc838d0c1a2a420a2c54b028a1202118c36300a654141cf854b069a0aaa102c44b089e0e7c02990e883a7481c1f78199a41604bc02d86870d0247ec130920c820f15d4083413987f60212089cd0329ea4ce2083c0412246480490484e100122aca082c38d163101f6275920880af127470e9619089643a407084b4808304cc0208204809f47e46e991fa80833d74020920102fa013c0c581ab238a1a8c2bc907901ba0174044920700ae482c03e806f0912121c901920507de3af203ed20720f2037400487870ef654a47339205077e3af48c9406f834200243d3817b107a3bfca8c826906360b8419591fe80af068401a800907ca0a2c733844b089e1dec902817b1d0e14a477781ee8083010406e8230808305f4027856500b601049048057124e044c678920724060efc244806e80af05f40049079231615fc90340418d4613ac901818b094201041ba809902fa013c7c391c50342041402b844b013e1e1c0bd81650a52158c0cc857912564ccc23d4057a38a013c0d5804102fa00247c28057013e1e2c3c393fd02f63bfca8c8cd115e5015e2298579240d013e004805b03a60efc02b8107240204e412b817d009e112c23090e900820a2c83c892707ee01f490480fd24050a2e73380dd262d013e02b804f0271095e09c805700b6095c23087f084af08c40e990e900ae04e4249825703a60efc00480570272124c02d84cb0896287411a88c284af0efc87480091cce1df4a1f805b23c2132c2258a1d1a2608ec57a91fa82734eec09c422f892e4e3209cc05703a645e4117840b07ea04e4904422f84ae08bc904425780ae125c2b08ee90a4108be905812f22f2041c02b81d309e613ac901849707ee08bc39a92ef0ac22c2c96c422fa0f248140839201001205f46e08205832e43a2083c05703a60ffc1f5920924061b4c07ec4eb22f1015e083920100ae53248bc80fd2412081409c422d894a0362102c0fd241212842b08f6508bd041e7ae805b03a603f41ba9209240e41e420a822d094208147b286011e56041c96440fda40e074c1df805b045e480420388b3240e41e4072800902fa065c0c590e9238a00d4733877b0efa05eca1f809f2a52112c90288ab0da603f48bc81a11d020592117c22f04633d7483c422f826608b6004817d032e462c87442058aba14a400490791a061dec4118a512f7648120e9c51f115e4822083c56101b22c2c0da40ab9a0611341ae965f0ef9013e02d81d28023125c2654009809e41e419f8107240e016c2bf81b1020e481c2bf801121d2013c83c803501ba016c7c4817d01564c5426684c501ae121424a84930932112c2a79203240a483404f835f0f161e1ca0e882302c610a490586212bba08bc00490d28157041c90383ff24020fcc901835b0816482c1df817d0afe0044874804f20f23cec00890e9009e41e401a80dd020e481c02d877b0efa4f1ca1f94fd013e) (ReplayFast.packedGroup 6 0x155c06c40fd8cd63632070c24126d2459a05dc37722cd02de5518dec8163048c0908ca080eb1b3c3348b0b0dd601d2055c6cf1b79027e2c782a303ce07a49c1843f006101f6182821b06460c0203ac58d0e1619248dc8981214e3b1c74195551faa1aca039c0e329fe00e47bf40718a965262037ce450c1a164417140638ca2585472287ab00b2539202ec549048d016e1f7938680af0174031805b0d8a015a02ec0571242017414c806317022ddc62e8dd480bb016c02e805680c7015c02d82d7260207b415291e500bb248419d881d11821b5c379405b80ae18145f0930112a1015e15290bb03da3a4416b91e480a3082c37581ce8083269c9d28cbe807b1d5c8804011a42a4a342e89280801f485c2e39282801b197c32d8c348017032c142931880130024900800d001e0fac0e94009801e0efc0209123002241e401b800900161df403c400b8082448c028920909c200240089079001648141ae800d001e00dc1df80ab240e0fd4905884323c2016c41393b50712112c22890e92dba05f40c6803d1fed0146007801120f20034005920500120fcc1f692072402340c3bd882314a214a4771400f801e3b3c903400f80164814028920106ba0104891801120f200dc00483d91a06044c3be8565001d014600683632549004600680e100a248240089207001a002c902804122460024900804306ba0f5422684e10712478c415852910d60e3428d856526750146006805b0271004600683f71d9d00360a5920300b645e400884eb241222cc0be879121d23944006404785f22f0a008c05720f2011c8bc920309d6482400883bf1d9e464a008c5750082448c01b800b240a480c1af848d0012004490380e500ea1dec9e388231ce23dbc02884288023480c005920500122814008852908e23dbc87488410efe399a02bc041224641e401b804722f2002c902920300124804aef84eb241215d402b9207140a14a47b788410efe01e202bc00b240a12340048d0301ca1dec88288231eaa2944028c6590a525f1490640118aea016c0084047a2f2016c2258047240e125c02b404f871a30c2023c44b00164814901844f089a43a490080531dca3b2c0be819d238a011c07290791d6601f2023c1a1094e0104891800b240a480c2468063011e002427592091d6641e48c9803700ea08ac037877a807b04048e2400f904e507c2268a51071614a42d082970ab9002e007805b007a43a4005849308c20812005c09700b6481c0279203093603640048097001e481c023804f2406126c75e83f9029645e4005920120f2340c3bf920720f2039402e805b00a247fc0d28071042e2bd413a91f880e3482c2f1920680a3482c903829103dd013e0988489001e00240059201008e41e4681877f01ca017402d857502d214ac8e2826901160684a104047807a1e44874403d8016003c0209123007a47140bf800d1ca2011c1df8ebd2bbd011e020800f0016448c01e91c502fe003472890792402010c004828b089608c201ec071001d002e00780412246002c874803d001a05fc03891c4807b003c24983ff04ad002e1b2846700a60e94029805b08ce02cc01e96190a92002a01ec00f292a10141ff92072416127c0f7400b801e5254202805b08ce55e4637807300120104891803d20f200dc1df83ff240e039403a877b00a602cc1b29619088605b4005403d80a6016c97b800f809e43a402d8f871f1200f4234846b001e02bc1a9400f8082448c904804f21d200f4233920109c2010c230920707aa112c00791c50202002402d8047016205f47fb87a5105a0e3c2d081ed0082013c874803d08ce480402d9123001e4714080844b08c2481c02380b102fa00249048ff70cba1e04681907900860f5427087a5105a36ec901838f23c2168c90583fd0391011e02091232412138402183d50012011c028907923c2340c3be8827276a0e3c56c812c807b12740209123001e4714080804f21d24824004805b013e480401e80b7016a32240be801b20f23fdc3cf84410f3a02ec294929e807b0104891809f2402010c00791c50202022c02790e92412002402d823501fa006c0238051195641e48f0862100ba0f742958269043a47e40de82150fc21dfc3b38d0300ea0d6c903803d240503f604f9201093a0104891800f238a040402790e92412002402d80b302fa3fdc3ce817b033a002c22289d30a5205940d093f722f1002e3268621061e05f4867849d238a025c02d8f87072e14ac2bd821d23f2002c8ff894d0e9228cc84f409f893a013c874809700b63e1cabc805306ca118c71a93dd061e0e5c1d2852b0af63d4486c856080af15e4265400f809e43a404b805b093a14fc06c800f02fa348c0bb802b002e00b408a80b301623a6469e846b04360c1c4a682831ea234b2007c057240e482402790e9093a14fcb0c920107aa010489184e10086016c04b80d9001253ec8bc80ff1fee1e743d287dd105a13ac90185771512112c1c4800f013e06340bb409f8c4209a41708227043247e202bc04f21d2016c7c38f8908c2025c29f86d50bb236dc016801b0b36064c9be80b50c9a345c2b790d928dd013e90480970082448c004809f20f2037407e920307a2399c02b91c502fe1e7c027800d028a480202bc53f140a482407e9203001a05f402b40fd813e016c295849d20f2025c020836b01fa))) (q (ReplayFast.packedGroup 6 0x13d437843e9822a1d6c976936d05360fa43dc93f708de2aea1f4c39f1eca4ba42ae41158eb64bb414d8375073e184c6128115075f12cc1234107987230d40838c2c873f06ac0f581170eb64bb414d839f0c260ebc269946116be4b546a2439f83d6045c14d839f075f51846ae439f83d6045c3ad92ed0bf21c1414d839f03562d0c1c784c718021a9c5c4439f83d6045c14d94611af10e3e36596d483d707ac14d8ce883d70a6c65481eb16ae32a4ad38aa683d7134c08b81ab173e536c42b8863269e2a9a08bc11705362e8c3658117071e1d6c14d8f650d9a23140d581eb1d1a0e7c598838115e10e7e09281411cc6385c6cd41eb822e0a6c0f58e23024a2c220f5c117053623140d58f65073e2c54593904909ea07aa1cfc125181612c428081eba712497208bc39f03d6045a1cfc39f03d62cea1cfc1eb0356302c55991110a021dca1cace9521e20d5a0f5c395024a07ac7b28ac0872b07ac7b28ba8871f0e3c1ca81eb17650e565c8829b1aba0494575438f9eca32bc7038d628717277c507437f8afa02aa1bbc605186d0dae3098ee886a72dfc14c8bd8868b0e0c622433f824a220a197c38d18b50c8e399856502fa2052190c6e92725034e2c780d3232e382c47141b1864a1c543a880cb04ea06c217cc50113d90a5e2c783450c1a1e62118c30f072d060e9a996da80c716343068b0b00c616e411888eb27d1047e18e97d68233046409181251669044614b8ab3022213e455f411180de2ae417c818322da410455e8ab315622a9c36388f711e64c7c67081e102220774441858913ee049c08f87671c9a1e2c55b9115192a05e4af842f980de2ae40c186c7052e13cc2fc917b1582221447088d510be45b419f832105f10a5e14b806f1572060c363832f158222144708323067f1ba4b098aba86470cfc1908323156d0cfe0378ab903062acc8b69128865f01bc55c818315622acc8b697112e3e2ad443e855504822ada14bc06f1572060c5588abf0c0a1bdc559418386360a5c556806f15721b1c366832f156e152c3ac818315820cfc6f98aab15ba1c4a19fc32f156e1d643668aa700de2ae436381112bc21dbc5559353146e27dc1664183865e2adc3ac86cd154e01bc55c8183067e2a520c1c32f156e155455a854b0eb21b3455383531be62aac0c18ab286a70a5c556836b154d0cbe197835286d75d445524353852e2b04556806f15721b1cb6c8aa8865f1b34553806f15721d4c197833f946e4b6c55581112bc10cbe5538a95065e2aac1598aa70a322aca197c297155a2a9c0378ab90d8e377444288b51ef617e440d831115f20cec3d981d902220a5432b87c90ca60c1c69f8abc86571b1c3894297865e0a5c4be831a852f2a9c0378ab9052e04440a195e115550a5e329806f1572153c363838d157e4b6c14b8aa915820e0455543218bf2181c6f2824683cf15346f3406f863604b40f38ac100de089628e82a880df089455d806f1562091c25783ab0c060fa4559422580de2ac40968891048e4d2c559406f825a193c112832100de2aea190c12d044a091c55984f72589079e1908ab115661b240f3860d250a2aea0f3c12d044a0cac327812d044a16440f3432b848e13dc55d83ab0cbe13b2112c6130b7a0b9c1124321825a2acc364934b048e221444888e11576197c554968b155a06ac1958a94825b04b418d8321067e2af4808851e867f0c8419780d5156e04b42798ab30d92188408188b5113a484cb2a8e7f048d0cbe54a8ab315520cae6fe8aa686432acc5588ab7025a13ccadf412d95661b2418d8321065603540968abb065e2b0415492c1048d0cbe55981eb8d924a12096c64f0b1a5954374860d1c8a58546e6812d03d50cae55b8ab309ea1b24191d1151ea50c8618d832106461ba430687010eb606ca191cab7222a2acc27a831b15764a7456082a9256a091c26283ab24fd0c8654a8ab7156613d418d832315760c8412382a90c260e542de85911f66012c50592fa86432acc1908ab68647193c722961503b20dd496e8aa6864312cc27a963686370e3455f42f9956e2acc26989a485d32d0c5dd8e05181d027e9c0809e844b224411242e5a1ae4cd2171cc5912c90ad62c6935e852f1c44b7041a183423a1a145c6dd1a4909f6358905884eb06ac66342698b360eba132c5950c5d09161df824484c319b435089d084af38b43d8815684a736c41079294848f2e5c5d78bed19b22aba031c60d05c616440319384847f0afc696423b8b16246a11cc32526f508ae371865f045508c6374860d1b9a16e2115c3171901089e774826480eb19a4375803d00e905fe5899597089a3382021c1df0b0e0acc1088ef72ab619dc3ff87f900861fac44e8809134608fc314862d2076037c0bf845104fa123c0d1942884331b3cb3942178a5637c43cb4205a74e4daa0fcccdd23060ba204fc09f050d07ce00685f083df4cdc97841e9824a302a0f3c2e32d19074e06e9515215d073e5658c51024a31f20e5c39506f507268a980b6837b12bc2ff837f2bea116a0ccc65b1b4505dea308d7482db436451d416586160e5a0aec4cf2f7d05263068148828b152c6f9413996b60b32098c127110504b662985b682571cbc17e8301058241fa094d1a115d9045628a8bf282272e445bc81df177104466ea8ab8821f3a448f841078cb61a2a082c1ad1616) (q (ReplayFast.packedGroup 6 0x35244f7418f830a1cc20c3c18f1c9a061c1878460830f023c044808d0e221c3c4b582431de6061c7814243a7ae25aa0c7c089011a063c4b5947b1b11063e0ae81850486224442e830913061d64366808b011202340d4891d031e43847df89a11d8e439c86f85d11c6e438a121c9550486118214bc9950dbe2712121c30908ea25c4092846913f6144412189b513261b244ce4243811e02240468475024a51742348a07132e27ec4fc85550486134c50c944116521f944fe889b052e51b450944758112023448588fb120e11ce4d4880f08d71faca20424381120234092824308d228320c3d69926fd05760ae81871319119e9e0896a85a7152c4c54187811602240c389c1122a06ac49e863513c5061e4aa804309e6061c16981ab11dd0b4e02184f3030e459c430880305a606ac4994461830a21720c3c1870f824d4c42d8461024e48c2230d5cf154d061e0458089287a061c0918aa683031934111851682bb0604230898d08ce11ac48a846b011e05744f1446d8a3e010a235c46b154e023c0ae89ae88d7023c04593f310ee204c439884b10e2216c02184f328ba1d6c3668089122e049c4d4890711de3a34a01891088d320344d444679232271c527916710c2200c16989e888c7023c94b4461830229ec53189ef008613cc0458769123d06064c68181123e060402184f318062a9a221c08b0112110a0c0c75b0d9a11840c2923508c60604497935912650606045808902464d740c04463811602245cf89ef0c6a250a230c75b0d9a02244e089e3030a14cc91a893c88b7022c04688bc889f023c044808d280651a4a364443824e4d74a1e4441830a33e221ad11b0d0e447a218cf211e2a1a147944407a25e461c0a790828537197c14d43f19656349a1f7c095012e033c068904482ef05dc5cf41f1802a07c21edd4cf04cd0886017822083e3009c9c081f0844319342ce822107b507c639581f121410f6e3208d1f0c890eee98d82b317a50db6099812f11e2451a154cf171e321cc212cd36f2731095e0e290b2829310548ae410787de4a92080ce4121e2097a032c6cd0e161b9c1b6404999b6336460540438222010c08c8133009201945c881410296443a032c043009204040888b3b22222ecc3f18b9a80930444021811918ce13ec5d98b9b0ffa26c2021c111008606ac8c240438092010c0888b9102821d6c032814917460d3c0a581ab231a2e7c083824707761f32083c111172205045cd82a90c262ea48dd86832685010e0218c67020206acade8c0a82035ba40884043808604445cc8bb117f20ac40a08069824a095a032c04900860cd41a0834f034e06ac0328049022206ac19a86cd0eb60d041a7814b00d24c84021814117622e4405ac2411f4221f2034c23502fa3cfc8cf918d04de01a48bb82e720d2096479190dc80d309bc79f817d02223d1c86e8791032e063448e824f20d245ac43c908080cb052c0be811103da01948bb919f231a09bc7a390dd0f22065c0c69579016a41a41f8916b234a00cc071808b02022b5446383bf1b9601dc242877b02f601a42ad4065a2de050499095bd1761010e186804902221d6c366833512fa153c0a5810707b641dca6581ed06820d3c0d5873900ca017c0a08b911772256c5de8bab16f2044c2c38cc5008647a4341893a80cb07b40be811122ee467c8c6913b04de3d1c86e8791032e0634239847708d641a41f8916b213a46dc032803715aa16921f8c1ed221e44741f4c14102250f6e38b86af1d5e3dac380936d146a4bea083c30d0eb60b6415d8106841745a4105439f8a22091a030c0611ce902c654c80b116ba04945a741eb91764e1c1ed4117af5e0baa083c86d1d5d01260838b91020e2a9c02481071eca05045d4865f1736134c27d869a822b436ca514107820e01243659284820f01243ad92ed073e184c7b28705022e0454619810706ea17e435786cd07d25a840d58b8f185641dc0f543e982222d1c61989c313b641aa1cfc39f1eca0fa41f883e9073e101c27b8c0a880f13f41f443f19c1a13d46fd43e9873e041c1ba80490eb64bb42fc8f65048e30ac2598765107615b21cfc11703560e7c0999144873f3d9428541159eca2f02083cf65022a2f043ad92ed073e184c083439f822a2ee408a86cb0092045c1cf830b022634121cfc0490cbe1d6c97685f90e0a1b4414dc8dd110a3842001c003186507ae6038e931829045608b9460820f3d9414d8049022a091c08b867f020d045612390f31e5a557c8ce956103e6493c1ea9260820f0dbc0f98675249e452493283dd1eba4242024c29b073e30941f8875b1eca4bb414d8117073e0454083861300921c1435886b51a8a0fa4188831d03d6363a1f4d4d31be907ae1828ddb06ae09fc07b82a70f120cca024ce851c3213f4259925d228a3cb48798049204d041e3ad81eb022e0a6c97681070bf2131c616410783d61b2c14d8f6518722eec1c0875b25da1c14368829b1eca30e45c48bbb0bf21ac435a8335179e0fa461a8a93020e343c3b543e9a16a345c7fc8d3c822b04540f581170eb64bb42fc829b080e184c5c4837517760fa46164407873e0a6c61281eb022e0fc4a308bae87e307ac3658d0c87d30ac40ef8e58822b0c2c1cf875b0e0a1abc14d86cd072a04541f496952c16262c83b865308ea4eeca9c90db04ce0d0c6128c0f1776) (ReplayFast.packedGroup 6 0x4d4c6a98a6081f7021c0c380c101f62a049fd87c114c2216ca8e40fb813e021c50c8307131a011c23380fa830f15544f780c10886278a060c0471251027e023809f08b624ba04fc0c1011602240c38555173e027c6054187810e022c0448a61030e20443e2943d13ad061e043824881834fec3df8809135202964e093fb0f8e221c4e54087808e05740528087064624da04fd3911351021e045808d014a03049fd87bf1012520c95187c310961f1c043808f0112500c195809f11da3d0c4ec409f93fa027c52040c1814a021c023808f01120304476809f127208844a240c1808e24d4243818c814b021c326898d0d9a011c0ae808b0112029449b8a270eb21514a2489f9136a26a440887c5287a287a052c0870c9a26340238467014a0c1c476809f018228fc53986c7011e022445a884b08b20e1460540c18a8a5262052c047014a24d44d9808b011224fc50040a5814a1b2c045808d2016520a052c08b011a520c40988e90ba6260c407884b010e26344bd889113721b7405288bf19ca26ea043c087030e03020c6c04702ba022c0468935290624da0c3c08f011a51b44528813030e05741214187811e0234a36889d11ca2294409808b290635244ec40c182ba021c023808b011202344a48a13145a520c40887c505de2e92052c08f011214ba043c98d008e119c1838087014a030453c80fb8a8a0614a4c40c1808e023c046946d114a1f1c9fd8928814b030422780a5127103064a49159148d0296047808d27f61f0c3e3889d0149021e0ae808f011a021c516946d113a0e9c4da4087810e26342a3804708ce0c1c3299499008e023c04680c1158e51b2060c94914f24fec3df87c70f8a4a8c443881f0e6e397c2b54087811a1a4434b86df13e6196cac64047931a05740c3804712ea017602e808b011e1f9c4e0405d92e21b2c045808f2ccd011e023830901f5011e045805d008e27e44ee947910163ee2023c04700ba021c060895c810f022c0468297132d0176023805d010d030618a808b011a0bb440787eb01125102052c62d0d261c4a043c089011a28bc4d68a1908e6275a02ec18d00ba011c3a986e70d9a063c04387b3014a398438586311239029638592371cc2384c48e4087811602340c6804700ba063c7308191018247343a791cf093a1b9c38580870ab615240c98e25014a03641418685238d064e1b886cd0d86023404591cf274a24c48e18f07130638dc2e891c883230174023818d031e1d3c046808b239e06440c286408323022c04685950b3a260c71b91c90ba22bf48e1418f893a1d4c37386cd029a18ec3d9853b1cf906360b4805d8ea61c2c02386cd00ba06340c780470ea61b9c045808f011a472c0a68289032206140ea4191811e022c04691cb008e1d4c02e870b0d9a06420c7c04700ba1d4c38586cd0116023c04687b3031e472c0c8c6331239063e023805d0ea61c2c366818d832606540c7405d8ea61b9c366808f011202348768fbf029a01743d98f490c663bc4486405d8dce0224047808d21da3efc366876d1cf9011e0c6804700ba12fc98986cd011e02247818fbf26fa541c7a4802b0d86156c044808f011a43b406b84a5094216640c88982808f063402e8047076a157c13b92d12955011e02e8089011e081c04690ed043e088c7df8047031a5f1c2ae4207831a081c11197c2840f063402e8e610496081cbe1424b85ee127438886cd088a4c9485186e7084d081e33380231a162d5492c4191a1fa081c875418d861e03ee36681910ea6110202ec30f0d9a01743a9844101f60634045808d0496099450388bd138d0996045808f197a4fca125c08b011a280445e89c0831b03ec045808f031a283453289cd1352204443a93f314ad063602e8753031a25ac3668651123903ee02e8753031a028c05480af0d9a021c045808f011a0d2423097c323963d3c1258265056a260c07d8a4714f23ce4a044265810e1b340c6805d0ea6118405480a30692022c047808d04ca29945148a8688c3028c18788ad049e1564180832901b1099604380a9014609941a4d473058205b2132c6c70116023c04688cf2552201c52c93f314d509264d489d6848727e44d489b480bb02bc045808f011a0174124824304ca289c531846917950996045808f011202342318847280611d450d4249950211845254243861e063402e80a3015202bc1218349014602a418780870491090e0438243049351cc32682230d7e0b0425483008487023c1328a3d235e291a02ec18d04864e24057808b011a017423b824909164734a2a91d88917022c04684b1149627f4a41848790264d32124c0af049212c4525831513f9092618786cd0116023c04691db239a093c1248db919f2474c8ef868323aa1bf48ee4477811602344fc88bd1369017602e8477143628b42278a2e88ef11dc5258a5313ad11de047808d08ee291c4f086df062e514a23bd409089e211caf989f28487023c0468a27150211dc02e824314f111de5408a27011602345e59483102623a47dc89ee88eb27f451e8469a046520a231c08b011a20242318a2314e2520c5034463900e118a1a4c08b147e29e4540834914c51186045808f011229c4a01940f2965099604780892806113c423880715150886a0186c71e7103f605180a9015e01740b582230eee03f411082651ab5090ea36889d11ca))))) (q (q (q (ReplayFast.packedGroup 6 0xd042ba8735029645bc08890c52a224c82009c1330222046493c4011856a0442007c18d002611b40c68013098a163c324838d186e37ac30e90950b6a10b49c3800f0022069c8da4011871a4b9a007c00f0021004e0c6838d0026069c07b80eb010e36c4107812d03920e3416d8ba70c921d5c185823904ce0d5c188818e825b1ecc1a0836a810f004c07c80eb01ee069c07880db019a0efc0c6858f0c921d5c19a8087061608e41ed8f9104ce2754107907b032a4a2416d86130086393c09993df03aa04b48a791510d0e44c20eac0a1025b046409640a1846a028489391210d0e4492050c00104f207548299139226e44d489986fb1cee12ac05041d5853a1fd43bf8f3b20b61a1c82f4195871a0c441a0836b174e063e0ec8297071a2a8c17740878b1e1924367870b010e184c373842f21a229fa043c01301d6069c0c6838d016e2a8c22f8ff105da021a009d1b52702163c324818f0f660c9c009418f871a063432486cf0eae063c91a8195060a07520c7d17d14ee14aa0c6c58f0c921b3c1c6870b0e6615546e4827d077e08941198abf05b6063c5d38b61031a04848c88cd307e109f60d691b52702155432486cf0eae1c2c2b882191b7e1d44896827d062a0bda19bc46f0221061e1a78186864712943a84315a336187437589ea861f302c6278bca85ef006c9c28591190d003e00785c50b86483a177c1d11a4e51fc6ce4229861208a2176d31b0d4230f2169c6e713cd0ad64c28b7716f22ccc66d8b84826f196c72540678a96019c05540618d9e04da023c04700c1001602380048543011c3b341739c1619d4984849902e6326214bcb9f206a2f2a086c55702190a56404880702be13fca064101a1ae0402129c4b1144a22d404d86570fd6076412941838ede060c04d428ba3ae30da144c6c70701018e1448c1900c630843738bfb1092183455a823309e62e741458bb480c72e7455a806305123062031cc21008608cc1df8063176a08cc279828b85621b940a08c0909a638b443284f10756306a144cc0905162e7411983830512181c1b4833f164633fc14a8b1d0bba393454e429584660e0c4414289846630843038289066a26dc11983830c0e30845f28d3b0b550a26671828918ed0a2e1458bdd181204445ce804309e608cc69d834485172f746048111176a08cc67f83830c0e168460b8c21008608cc1df870b02960b4c1ce814118910a2614c8b031116206c19b426580862fea12ac2b319dd092e66c8c4f1a41023e192808f1f05092614c8800846730841198243871a307a119cb9d048e08cc0888335181220641c38c168467091c08882330a3a010c5ee423398121b9c6278bdd191e2f22113cd4d160a336470f4221824a4de20f9c3c9048d05761e1824681ff0f04123405f87b642e2001c05f008613ccaec86b10d5e576c3ad8ee9061607cc1ab831101fe044411385fb0c06000c12386510b6a08841ff815c844f2eec61c81410cda1a8439d41f386161d6caec80430542017c0f982550d5e1b341a6857d0d9a4c4c67c88b283e7576caec86b10d5e3ba48b980ff000617ec0888c39181e30945d18125051505760ae93072459057634090bc81ff010c28e837f0f9d017e02180ff01d622cc07f805f04661d6caed8ee90d9a06740b281f3044d03fe023830b0eb6576c02f83950012423c0a59199008608d419a90fb006a037407f82a1053e0d0c920815d034a22cc0be809d18c21e1c242806081ff423c06e8035001248ac136829d0fea1fcc3bf943f1b52232c1df844b095e4d4492f405f808e010c759924d01e20c2c3ad814b2332017caed8235072a0b9c7ae8791010a394400491f1228e4a3c87d83fb24be06ec07f925527320d6c224423384660c2c3ad95db072a052c1a191d1177508ce847830b0eb6576c1ca8009046a0cd49158bbb1a0205040a59198844319d47fc829110de4f9a03dc009245609b4915908f01c60a74a71807a840f091cb1c859283ab2e9c6148b451826049c6d594db1a4e51ac43041958e1619248be85390e61064e9498ba6830f064c0c385550eae1b9c36886a50e160754398864f15fe117cb99819483ab1b9c2aa845f15fe151c1c68195985256f4602419383261d5c37583950dce185c747814b23a1064e3738190830f1d5c37583950dce052c0c38e8f0c2e47440c8c38d177d061e3ab8357030e06ac07b86e70d6a1c2c1c68111183e063c6568b61031a04841538cd304fe376c693418f82222e9c1588de1182506360d5837f15ca04cc0589144830f1b9c0c2cd3118522efc5d38c1326b22afa0aed3e505d503ee60584b11c3d0306b058bee804b5ebc01240a58962066204fc37518f5026e258836f212a0dd42fc88a70466565a047c32524ae342c05190d8811b1464939909881171b2438940898bf21702043ccdf16b2026c628405da2d21cd2023c38d008e05744b14047808e253c044808d00ba11ac3e1405da7f60302023c08b011e01743e087bf26a6201c29a8087008e25044e38a4f024e26c44f4405d810e011c045808900ba25044e3943d149d021e043809f13ae027c0238555125e02945cf409f82ba022c04480c101f6027c50f943d024e3f3a04fc0c1030a26340c3875301f6027c366815d27f61f043e29353103e5b8c6a9833b03b20a54500830728923424133418781f6030404393fb0f82) (q (ReplayFast.packedGroup 6 0xe9423883da802b076400586cf0d521a9436689651f7a3b0c01d80151fda187c30b83f508160efc2df8fdd1fd6013400485f71b5237643bd848d27aa3f84a168fa708be12f46af404d80163ef407187270e521c743928e2b020a3fbc154849102aa441200ac6cd0d9e53bc366838d2e4a2efa005c12300161b3c366861f001600540ac8e5d1db900560ac800b0d521a9400a81692ee63b7400d92e2802b02040ac801500161b3c366955f0c36407476e96071d7604f4026408182b2002c12386cf0d9a05ac30d80bd1dba03cc48296071d760204806801b0772407402683c31ca240da0b5c16902b2002c36786a90d4a1b342f7970702d6418c76e416b81e6020400d90e482b305fc0058159255e1b341238e7302ea08040b84159801605fc75e87270e4a05640b5848082b305a400586cf073a05620c3c61f206105fe00592af0016091c366817f203a0f44291903682ff002c12386cd07ce0f4c291901a82eb0f9c1ee900c82b3002c12386cd02b2148c0b8d00907be40da0b6c03b00723d9a0b5c96d08f105a600592ae821f0e3408741238016047636786cd20c5013612387270d9e1c948188edd078240341ce90ad11d601346b7400b8016005600a8095004e02448f3957e820b0154109400b80164d141a781048017002c08e812301ee0efc36682df131e051c7f781691fd60fe42058fdd1fce039413d949f001105a608887270e521c74392815302aa3cc49dd82a8823b1b341a7811c82471b34970835107fa103c3c8812302d20d3c9758fea82d31b3416f9211142a4ab47f541238d9a0c6a005c38d001504760d592eb1485045e36682da80171b3407b86cf022e3a4400580d905561b3455f87270d9e1aa435287290e3a1c941a78fed1d1e53bc60983b3024a17cc15488b70f75045e3668abf01ee1c9c36787290e3a1c94091800b05560d3c7f68f6329de304c86d811c80171aa435280d7053e002c08b412381ee048a09fc2db1ec504b62f98e8e82471b3c35486a50d9a070c153810f00163a3a090c3850b51041639387290e3a1b34392813302090476a5181250551045e35486a50d5a1ca438e86cd0e4a0a0c13f8c57050a0bf43a8888903c63ffa087c6cf0d9a17a2084c6cd1d1d041673d82a8816f40c476e80b7048d037e36686cf03da0b6c7b180db871a3a4205bd3471f8a0f6480640b5a94626fa059c12323f902ae09282ec8153161c0bf40a18d965b6204dc6cb2556026a043c0df047a0a7203dc091014602a41a4816b02d901be2a6959a8053152c01484bd26b501761c686e7174e0e3402e86e72dd22afa032c38d174d01763738051871a304a012c54d0461007e35886b51a7a1d3468b4017864a4f941828757003e15540d581ad002e1d44260822c802f007c0d5800f071a15540008325035a2afc18286b5117204240ba8017005a02cc2238aa3016e0144012818700ba125c1d28a5519be355466c8e2680bb1c2c05582db0fa901461c68ff109f65baa00fc00f064a0c143ab801f04ea1d440c39238803f0c9418287570239003e00087570e161b3402186e700ca0c141928b4b022e1ecc1a786ff0aea052c03d83bf191e09d429e92ff11660174099916901b603ac0b880510362003cbc3963b166e5b04037801f17622e645fe8cdb1671003e36686e7064a1ecc5a580430dfe052c0998087022204640078965144232ac00f8bb117322ff49ac8bf8801f05c429e8325060a045c3858335001e099c39580a11172150cb6084e4814316fc0b482050bce165c050914b0066454482b913116ea4532043c1ed0a1e0bcc007407b80ca010c2ba80430dce021c5a54065808615d4279807b00de01946339510810f1d5c37f82d280f7010c2ba916f09e60444a888065861e2e7a008d0a9048d003e12e8010800b3954866804280031d5c38580010dd62c2c2ca86690ea20c941a0800f019a00143668e5500ca25e4b5940658e1637c48678050800b0e340028abe801f1bac3ab86690ea20d0419e832520e61654585821718d5001600086eb0eae19a43a88341067a41cc6528b0b0e6a04141c68005034e003c5cf8cdf09623f949b3400f801e052c862806521e9001637587570cd21d441929073071a31ac697800480cb140405a400f9aaa38cc66d8b68800b14942628deb2d064972000c38d001e000400280651d1e021c11a800f000200140328e8f025a0c94aa98e95021e0e3461b8757066a3fb40b28ba7180a30c493491f503b207fc04c819d01d63cd43f881bd168a451c090807a825b043c1c6875706ae3fb4043818702ca07c4652410f871a0c2c043c1ed021d0196000800f0c2d001616d8001801e1d5c02186e7000a0c949f28689169612b49868751194a43645f886ff139e023c0d3814b022207b409981190002019488b91312242442c167811280cb07b421a823d00832ddcb748b80800b021c338866f139e1b9c021800f0e160bac65290d917e206b407881a7000a0d2c37f814b00ca04440ff8041256a081c7fe89890259010608886cd008204cc20b8367074a0064096d17f05690196338866f139e07b44b290db0c9a0f6c51082c300ca46fa002c08705d643640d380f101b619c45f886e7194a38bc0078ee90c32424c0a583bf0266044408c847d080e443482a913f00121224136813f0009021e02184f3001e1ecc17583272aa6) (ReplayFast.packedGroup 6 0x13600586cf0d9a01cc109825703da3f040198ef5046a0962014c11700163ef42fc85bf002a00a43418687206617ac80b83d3048e105c026807380b2084a026c00b263a1b3c39486cd0e4a3dc401c93cd204a28247828267047a491c7484029802a1a1c76a4015802a00a4084804d00e63b6409f807880e70424014804d002a002c0398fd11ebe3f04071c5a300f31b3c36689bc80e700a408e804d002a01141df86cf0d9a038c03b877b27aa01cc03c8e8f0b7e117c25e838d1862304c60283851ece4a2c7c64079823a0efc00a804d008a038c01480770f06226408480790b7e37fc3418f79201e168c1c6860a817b17ec1bb4073802a04247ba8029009a40242d186cf0d9a013a026c04d005217e408e83eb021203a4077815900e60414097849702fd01360ac804d02d20054014811d07d6048c0b1816b1ed23bb401a80bc82d71c94005872904ce1b3c3dc83bf0d9a00e46d4877d287e02f477e823d02f205f4a9c838d151a3c7205ec6cf0d9a02f45ba4163802a00a400586cf0d9a3f0c7af8039017a4f320acc029023a0fac0398105021204bc2fc84b6809b05a408e83bf002a002c026844b08ba11c47b68fc902b23c02026c169002a00a408e83eb00e604141df8109025e17e400586cf009a03bc0748a0900a6404c7b68fc9074a00e46d483590ef64f1c0b1902d093205fa026c169002a00a408e83eb00e604141df804d002a0e34392800b0e52099c36786cd02d63a44776416b871a1b348a9404d8246002c0be804d1eda3f24780938f296e05e2026c7270e5205c40264169802a00a408e83eb00e60414393872902d23b44504845d009a05ac0b8cbeb18e104162fc86a90d4a0a3c2f6810482d305a4014811d02120fac24b812f0bf205c407780e902ff261c265417182d204741f58ecd002a3ad40058ebf077e00a436786cd1d5205ac0be81790f16507405e8e7082d73ad40058ebf1d5208f4392872904ce1b3c3dc86cd2a720e345468eac82d304741f58ecd06be123424b80151d6a002c75f8073077e00a422584711d52344c3c58787283a208ca7e8e7108523b842df8621051e19e208ec11d0051042601486cf0d9a0424831413f9d6a168c764410987e600a42fc86cf0d521a9436681090bda3a3a084c3f300e600a4097828f0e6901e6082802880e700a42fc86cf0d521a94366812c805305ac1df807308163b740058fd301c60fcc80e80290ae64b0c8fb903d04f63e74146873480e7125c0b580150d9e1b3403990371eea0fd40c6861680e705c40b583bf00520054084807302d21004022813f034605fc3bd83bf1b5201e20bfc00b0e521c9412f93c727aa06940bf86cd25163df411b8b490af206c61c68c8c834b3d5ca168f5a82ff3f0c7c08fc106b605fa09fc015005204fc0e693ea827f002c394872504be04fc0cac6cf0d9a036a0b4c3bf00163f4c7bb8419203a038c01c80770ef64f1c738902b152e068c0b44073821205c40b583bf0052005400583f507d63f4c7bb804501c601dc3bd877d27aa50fc9458f9d03463ed40398621079e065481e86252055068e07c8ad0832b002c1fa8fd315a625fc2258d131e1104260b8816b077e00a400a800b0e4e1ca438e87250b7e04241fa83eb24663f4c02280e300ee1df44138e37077a40ac00d83592d2a0f8427083890896114478480ef292e2b4412f41759eee002c36787290d9a1c9409ec26701b504260b5813d083216fc01489f1097a1e5457e92a1021104f62df813c82e31b343678edd267e05ac76e83f51d9a005475a8ed900163afc01486cf0d521a9436681711d723c341488835077e39c44f88ed1098631920b8c0151d6a002c36787290d9a1c94720816d84be036a0b5c0150d9e1b340d1861f1dba3ddc81b816b02e900a60b680291dba102c957402982da00a42df800b0d521a940ca81a5077e0fcc20585f3203a5c1c7e9828f01c605c49c741a582da068e3668200832b05b400a86cf0d9a40147bb416d802a05b409fc6cd027d05c607c877b278e14ac738902a82db00a40b88ecf02da06320c7c039077e16fc00580790ef64f1c9ea83ad02fe12447c085e11fad01e61df800b00ee01e40918155116e3c520c6c3bf0b7e002c81b8ed91fa2406c200803901c6402403b835b0ef64f1c9ea83ad092240e42f08f9b02ff06ecb124175848e002c36787290d9a1c941ee83d120063f0c1ce847104ce3bf411e824482e305c436786cd07ea187a0b8d03702db15e44f8416b892a091c800817482d33ed4310807282b349f468941238016038c06e8ef48053005400587270d9e1aa435286ad0e521c7436687250d56125c0918095012e031c0678c9319da317c3228ccb128e00a4037838d05a1048e24b80150016048c022813d201a3b747e98f771ff6038c13780f91d9e15e426583bf089601dc3bd877d0efe4f1c411943f104e344c7848df720560d741c4815909e60fcc80e93711ce23dbc0d281a30dc2322a0acc7270e521c74392903709c222dc1f0413d8d9e1b3430b404582da3b240228eb482471b3c366812308021852091c01500163b747e98f7701c600e476787350af20efc6d78077089611c43be8f09287e344a084c99f145504163678108817b16fc74740819a5a07b200ac11700290136367836508ba0e9200ac0151fb6016400586cf0e521c940f68965277e))) (q (ReplayFast.packedGroup 6 0xa2a019c4af048d002e1c68c1f176a00cc00580a11739002e031800a806700cc5ee403b903621f419c8317046612cc2b54039800e0512019c033048500de02e8b4a8067010c019824709e600e401b8c090076336467a8b1e807733d46b3403780721b2c01b8b6b1ab22c3c3fe89c2806f001c01b8033048e4d2c269804309e600e43ad82270a96193cb01824b1a822a7201ccb53154e17d4671403788da00ce021851d00172cf4005811080531b1c36d85fb0535002e60b80b31811001e08b80070d9e00a47f3800b048e00cc1eb83cb1fb63e547ee403380161b3c3668e3e801700a47f380070d9a002c7f683fd082210247ee8feb1fb60e3455f87710f223be2005c00b1f7a00a43438fe68053001c36786a90d4a1b34014840f07ee3fb409680070052103c7f684031fb610347f58e3d01c63d8a014c6cf0d9a369200ac3d5048d001e014801500161b3c366803b0b7e001c01c8ebf1f463e0498e942d27aa1dec01983bf2096187c7e9403380161b3c9c780771ebe00cc01b90db026a3c5201cc6cd000e00ec2df8029002a002c36787290e4a01340f690db046a34b400c81b900724c740298f9704da49b4a2f93d50fea1dec14e8335008a0efc825818680a7002c98e87250e521b3c0f68d2d0372006411a90db0b7e1c9c38e868700a6015419a805900ee00dc09a8f0f07c210c483785df1e3901663bd878327aa1fdc936829d04d63df202ac0530d9a1c9400587290d9e07b469681b90032436c2df80450ef64f5493682dd0011014e36786cd077e187c567404580ee00dc09a8a028073001c392800b0e521b3c02681ed1a5a06e413186cd007616fc01480151daa3ae4343868524da3b7477087db0c3e177c41b83bf00f1001e00394c5002a071c9df805900aa00cc36781ed046a00ec01486cd0072011476a8ea91d921a1c342939908a63b747708e650bbe3b32022c7250e4e120c36786cd008a3c148038f21118e0efc0e9838d032501162df86870d0a01148068f8d201e41bc2ef9002808b16fc041877b0efa4f1ca1f863d27323c2478585df1df900e60058fcd1d7e3bd47e0810b0105001e01d85bf0052005400586cf0d521a9439486cd0e4a01347e68ebf1ebe3e0401c81bb000e17cc0228fd3046a099c831904b1e8a07941d8877b0c0a168c9ea8c131f8207ec02983ed01860e947e8844b09ea029a003c00b009a3d7c0148f8103763afc00a931d1f9a1b3401d85bf0d9e17e430f8007077e08d49c781fd03ca1dec3be93c727aa1f2c0fd962923524a6c8c082b10bbe304c7e1863d119a1b94269836124dd01363668029007616fc00a800b0d9e1ca4392804d00e63b5475c86870d0a4a2c76e8ee10fb6187c00385df106e0efc13380799d9a39c431e8a4480e700ec3668029009a16fc00a800b0d9e1ca4392931d00e63e5c34386851f3a3e7c30f80070bbe0efc1338f8f271e1dec9e395310c7a3e4c5048f8c80e700ec366804d007216fc00a86cf25164f543bd8da9077e412c072861f206205d4041896d201901362df8029002a3ad47ab8f7120de1a1c3428f691eee177c7bc4007807616fc36786cd0c3e0efc00385f900520054005804d1d7e3d7c7c0931d03fa4e3c74886d90ef637e49ea9628809b16fc34281951d6a3d5c7bc906f0bbe3da2003c029002a002c76a8f97000e3f32022c03b0b7e00a400a800b0d9e1b34087904b008a1a1c76a8f97000f3dc498e80072515011636686cf0016036c7af403b8052005400586cf0d9a185c7478edd1fa640c47ce931d04da1a1481e80b7077e00ec83d902b008a3ddc9c7878312ee1fdc19a829d046a037a022c6cf03da531411a8f091e7652dc8a0403b8d9a1b3c747861700164c747da803b037e01140ec838d186e30c47a6889310061b345d3800b1fa625dc19a8ef70fbd011600586cf0e521b34392816d1eed00a600a800b0d9e1ca4366872503ee00a430b8e8f041a3f4c818803b008a3ddc12f8e9117122e1c34285fc808b002c36787290e4a0714040403b8d9e08d40f6800b1fa63ddc11b8fb480530134014801500e600a403c80e50076013400a80870089039600a86cf0d9a0efc30f9346810f021c2f0810e810f091c36686cf00ae0cd40f685bf0d521a942f68405010e1a147bc90391d2213e495c8b9a810f40cc80b8f7104e200e46d4877b0f064f1c3fb8e71010e40945048f04808b1b3c03c803b03da0134014801501ca178402280e881cb4d1c20b8246808b01142df86cf0d521a9436685ed0c3e0efc342901f020a403a03cc04d005200542f285eb20621a1481e403b809a00a400a803b00e73b7476a85e10d0a3b8201dc04d0052005401d9017203a1784342901e8077013401485bf002a002c3948725007617848189347048e105c03982671eee282401c8da900f240aa01dc04d0b7e005436786a90d4a1b342f6861f077e039407480ef201e00ec082c63d106e1e146d440ef8d0a0132074c6cd05b63f9a072c00b0e521c940398267141203947b8902500723cdc6d440e58d0a3de481680391b5201e62e59530809b002c00a80291fa617947e18fcd00f23bd40268f5f00163afc01c80151f9a3f0c1e6824701ca16fc07484051f824f0c31e40e9802a002c7e68ebf1f860f3412384151fa228247e4835f031d01e60058fd31f9a01347af86cf0e521b3439280990279) (q (ReplayFast.packedGroup 6 0x3940d6859f01b2086c0954081835604dc099865106160ddc0d682e71b420202053c2db014d0cee141833b031e162c09b80670aae0c1426b8d9514ba0aa60f282a904b10cee09b86510b1e155c24e863e857b0a0c30e80550579034e328867515f6034a15ec2bd043304dc2b88218857b04dc0338651061606ac14182bd01a60cec2528afa867706ac1bb813306fe459215ec13700ce19440d583771b2a19d481f80a705b645940c78f2b06764a1c0b1c423037904de3ae83810a96185c74782bd0616058c08481371b2a19d481f4381809e3a3c141858506ee06f41c0802500a2135446d43818d8e0a0c9428200857b0ddc02782830b0a3a3c02781b9057a01921bfc65f04010df602e875086af0ef47f9802d003619ca0b8c1712dd50d361cf80c509d103d607a9146848f41541b1913e81eb0d3489e9387227e0d5c1239055228603d447e434d869e0d348a18f2d227d0dde0d5811886e3127419e43698cb6079218bcea5048e3aaa130c501062e098209ec13d00d50d9e1df84b486cb0efc1d642478796091a1b1c3c7048d0d861e6824686bf0f44123435d87b2091a1acc3e5048d0d5e1e9824686a30f74123434f87ae091a1a6c3c5048d0d2e1f1824686930eac12343458a5215421a1c5290ac50d0629484dc867b14a4222433b8a52111a005c54300150ce621b800a866b10f40054321887e002a18ac43900150c3e219800a860b154c00542f78ab2002a179c53900150bbe29b800a82df05bc00542ed89b2002a16fc54900150b6e2a2800a85a71c3c00541f1861607c2168c343084d041e1b18106859f04fc1da42c3860e4cc215ac6c708390aa6364877884f30a0c0278279208d0a2e2588242807b19a4375803c809b183c262826f04da01320bbc17705162e7a153d461049505b6121823302da08f213fc1e522065e0413f86571b1a063a14fcaff11690a7635e922e8537104c47c824683d707ac12342978266046489e425584aa06e2084c65302110a460c881a30142080211fc307047d08e612c8243103208e2147c38500a10a2e1c6921a808b0e340224285871a0eea0bbc38d02ed073e1c681ce85070e3461b427f871a2f1213ec38d158909ee1c6929084f30e347d84275871a26aa138c38d14dd09be1c68dea84db0e3485d426b871a4142132c38d0bb5098e1c689f484b70e346e84259871a389a125c38d1aa909161c68c7284870e3466f423d871a36d211cc38d1c6508de1c68b4484670e345b44231871a2dca116c38d1699089e1c68cc0844b0e346594217871a32b2109c38d1a6d081e1c68d60840b0e346144201871a30fa0ffc38d18f907f61c68c6283f70e346ba41f7871a377a0f2c38d1c85078e1c68e6883ab0e346cb41d3871a349a0e6c38d1b3907261c68b64838f0e345b141c3871a2f4a0dec38d180906ee1c68c5083730e345c641a5871a2d620d1c38d17cd06661c68b60832b0e345b84193871a296a0a1c38d02865db4618418f871a30ea0c6c38d1b06196c6c340219c82082474a802080bf581c75d805e82735b8c77b813881b71c3403990b505462c0418382a30446036a0c3c521028905fe18488331fe90476186854f0239048e091800a82f3070c9f384e2818b0df412340b5816a1c5c186817904ce1e4405a817911921084387870d06825f0c06241798e2e02d465b830d0e1a1c440bc8b5100325ada0bcc7910b9d02d61738421061a0d04062834f0e1e1c3475080b507361114755849f0d0a3ac205ac7190e1e1c3438880af2bd65a6405a41758a3a010a0b8c4f7048d05b667d975682d750ec46786992b6505a636588ce82cb01ec33341638ca6152c053415992422eb45f08b9519862f8a08cc11913ed05161d08415048d04362aa810c827f15d413240b1922602c44628ae114cd00962aa800a800f001c012413d800e48da09bc00702c904be0038230825b001c1cb4123800e48d208ec00714f9045e003825a821f001c6e4410b800e28da084c0071c1d041600384c881f7001c48640ef800e3a32074c0071d150396003889e81c7001c4af40df800e360206dc0070a81030e00391748177001c83b40b7800e2472059c007257d029e0039328810f001c9954081800e4b5a03cc0070add01de003873080e7001c3614059a6825184089405395b2303201dc547001700ec5ee80530356002a029c2430086147c1df82330486002c02980590576010c28e8243008613cc039807700f24d0c07d8da280f3090c02184f300e6302c6b28cd9173d01de121865700ee197c32d8e6d064239ba03bc243008613cc03b886510ce216443f856701f6459c1208cd680ef01dc32f8d6926c2392203bc6570dba090c374962727260ea46a7813680e7090c58e8b0509624a746d181991642195c1908b2280a7090c029851d00860162029c00700a60efc119824300160164021875b09e601cc5cf8aa719c61b7465188810282134c65884ef146e21945618cd680e7001c1218059008613cc3ad8053001601cc6b28ae71ab258c462788591a4221f451b856709623532039c059077e08cc36f8243008613cc0398c0b163a050405d40739812018e9ac811080b300ec5ee40538076090c6e380430a3a2c7c7358e4719e64d646b3403b973a2ed40508bb500a6302460b971f00750156301824680a7018c121404d85ae4182022c6570cbe) (ReplayFast.packedGroup 6 0x1afc322809500ba1b0407182bf055e10bc30e8065073257da022c045009b1d5c0598016808b008c1848117020602a410780c1083e135c01e8aff119e035c17f80450cae1d1c31c80b3009a01ac06a81a3049201ec0dd4045850645f402780a3032223d402281ba814707f4051822681af2bfc46a887509ae31e206ac1b10492096a035c32f00d607ea054c0c1083e008c26b803d05060c2408b8aff02064acc322864320ce0bf402785830e8e0c440858885119e206c13c88f50152084a060c4d715fe4aea057c02300ad02a6141979703222fdc0dd40a383be0ad2026c8cf0506013c13c88f5032100f60118309022e040c01e804d00ad02063a48228809b008c1848117020647046eb86691fbe00f402e91a70102013454787bc8103595475e407b83060912035c21304a6092a022c2991a0e3e92011c02300f6011438887490175008e022807b064a028c1948311004601ac3108065061202040b782df05ee02a40cf8d7f06360b74b4a823919560302054c0911d35028e022807b065201941848557130e2df456482628103013c0de86c70846020412d8bdb070a229a040c4230d8e1dbc589888d010209d431b86832bf9020621186c7051e229a03dc04500f61d5c074801680f701ac03d820f0436020405180a902b605bc128894b04b102a6184804500f6020483e821b0146008c027806b0b0e1b1c05481632e5902a617b883e814741f407b8292810301ec04088c901460c240228109043641f414980cd2719028e329821f043641f4184816f05fe0b041408292810301ec10d820f20fa01ac02280650046013c1848081015205bc16f82ff0d820abc35a800b0ea20bdc20f871f01b24fd405188a104ce067c9a982c48153013c2c386c709ae1dbc95e881704950206011804f00d6161c03d820f0cae1b1cac6407b8046013c0358587008a0c2418082fd02b605bc35a807b2bd6020438f823e80f70c2417e86b5060205bc0ad8023009e01ac2c3804500f61c7c32980818ea2195c51c81bc80f701141848117060205bca5480d7271901ae0228023046a0c240be818f0c9a1bbc0b2822300f63a3c08086172b1e428c04782d70012487c87d8273037e3e2c311908e808b0194040831100d605bc0ad8045035602a439e81f68153020418888d68103020469e90cb041e086c011804f008a06ac035816f09ae063c0ad801d0d8e5e3c2c386c728ea307420f836903b6080a040c06b02de01140d58065010213540f18bdb0142081a040c023009e3bac011806500d60bec157816f02b6013c36393530102063c2c382c72f1e07644b081e512e6092a040d353008a0194157806b03565b2c326801d01fa199a035c0450e22008c02786c7061201ac054830105fe083c11182af0582063c2c380af0102228474484d7114502be2a68653015e01e40cf88ab25e502a602281ab00d60cc41a140818c5256941b4406b808a06ac00e83090a9a02040d4806b1a3a002a040c3090602086c040406b808a06ac00e802300d6153402786c70612240c1828cab1e82063cb608ad106e60364788811b051a1ad40f285f7017a3654054406b80d60116184804501aa194c077875f06aa0e8c07240d58046013c06a818f0b0e011416f816f04021b1c36e812b062203b400584d10d823884181820f1b5a0194158818c81db04ac07681a7012e12742cf412b808a05bc18482ff0d8204aa076c04505be05bc184812f05fe1b04076412f81aa01140b7820102360bd4161411b8622063c16f816f06124cbc36086b50d7e002c20f96c102363eb4ab1828d0bee0a0a06ac04505be05bc184822326aa04bc1808097066a06043af4045826e0c24022865301de1d7c1aa83a301a901161008137008a063c011804f0b0e1b1cbc284d70dba09fc47093a30fb2141c6a840458402008c02781370d8e0c243268223060201141888e00826f08040ad813719fa063a09bc0650402056c0b58d0b0cae04da0b5c0230402056c02786c7062205aa09bcdcf02d104ae16f80edaf76002a072c16f01ab01f40d38292814f5734141402381da029c0728023031e0354184812b0cb6029c100412b80ca194415484230d961dbc46a88cf26a621d444d862725621a7434f820f254e0b1c0ad81d9060252bc3e8411b86125c0a076c0a701ca0c2438882df0fa615ec3af40e5814e0c2438880e502de0b7c3e980ed093a002c360834705fd03b60d5856081cb029c069c1ab1a35029e07283090ca2029c1ba811700ca1b2c011818f01aa034c12c82712e21034e2119517114e302a053c0d5002e008c0c780a7084603541848651022e0194076809901a609bc22b884b053d034eae680d3050503b6053802301aa0dc41848651022e0b5c1178bee81cb0194011818f01aa0c24388816f05be1f4c17b87490e8a1d0483e830105fe083c10d86c1055e1afc06c800b0146107cb608e35033e469c199811b05060764165858b2d9d034e32c862b0475029e06a81bc81030c144c3406b8af603a2033c1370ca2029c19d82bd00ce0c2c0d5808101ca04ac12f820f0432034c076836f22fa0e4403540ed826e1944053806703560ddc141818f0b16194418580d31b2a03b43148259113a52ea095c1370ca20c2c04090a106762fd2076c30b031e0cf46ca842322be254c07640a785a6029a072c1370ca20c2c04090a10676)))) (q (q (ReplayFast.packedGroup 6 0x206c3fd8007009e01ec0ef8ef70399001e32780b70dd9000657f8001037a5624028400180460004102818f000e341c0de842b0049001e3aa80070e16079c01e8243012a561201ec70b0eaa079c0128007031e00f41418aff00ca163432888b52556212c2dd8fd906ea00cc22a403d804a108c00386592bda22741d388b5034a1a5454f40238002008c1028007008a00f40e79584807b01140128755031e001c10883a71f422b3444e881b062200f4958926b047901161138025031e090c211800705c209f40dd875515fe51f4a9e83110079008e0008023040900f632b865901161d42011c023031e0194003821106ee009497281d10ffe0c4444e8831050622a432b92b10379008e1bb8025000e06ec66981ab0459000610280010c9a1c2c01280230dd619a493185951fbe0a7493880c2804701940008023007a09ac0038283004a0acc36588cf0dc2135cae28295009d00f63aa823500c204b2011c001000e0194102802300cd007e18682df00ed0006000801e80470ddc01282e10e161bac334855724c6165418881d1041e04f4323401f800e007c0dd822705320a9416b82171f7646aa00fc2050346015c0dc86cb000e57840ec81bd212a01d40444007800e070c0de8017004601cc059818f003e0092011c2a500460b5c7dd87131006019403781908047005c1364007800e070c0118065008a00f4011802500ca1b2c5418176808b008c03286cb031e10ac01ec095054d007e21180c0800f08d4326800700ca0c1c043801f0aca018406f401f8c9a00f403286ef0d961c4c401801f009e06f4141858500ca1b2c45a8177017a12c4047400783aa089436580450ede216c02e81cd09aa02e45e58755000e029c03c84e7009d02e60e682250d96075432680b9009e060c0e940b9870a248c4538fe30505023e44787750b4e255c3474045804a19340e18045060e088c04388d11391021e326808f03e2021a059c0730046040a057d38d0646346a054d07522e2053c88c40a39a5a0714156409f9956002a04dc29100c9025612c8127046502361a5908880eb009404a8377011a0a0c03a818f08460acc16489590ff10256012844b0cae1d5436582e1012a063c211865905061bac454814d06e20c44152826d258e487410881fc812b195c1708db10eaa0df402e90290219023632b8659031e36c410780250a5a44ac11b408b8dd60a0a039c07b0c920072037ce7b1361018603980611a0e013c037871301162084401823304b20914675808d03a9022e03781690ede201c42d809b0116025415a8282813708b433d81fe812b07740f081d900de1c4c40188b50eea223c0b488070c42022c14180bd20d6285c330837904ea06540c982db26ca0a843f08215225607347c186090eed022e3958fdf0dde107c17980a326920732039c23d00de0724030804f071e2f6a030c1a300ca0184037807303f60664039806f00c2022c04a832f24d6566440f409584ca12c412c812702d901ce045872b0b1e1c64037805d00c20d1417782f300e64acc7ef80fb058223fc10693f7054a09b416b95d481170184037808b0566026c28c8094811701842c7938100de0d140459383050e0a8c1909376811701bc03081c703aa0734a688bca803f007c04f406185b6068c26b80650116017416d806115fe01bc389880300f2027c053c1c7024e073204fc58f01b63614143407995fe1dbc42d87131006163c98d82cd055e076406d836f013e0732030c06500de2bfc395858f0e320174030806f01720b6c2c7872f0e321cac03c92bb083e4acc8be820f0cae029c122822d03fe09ec5268130814f1cac124408b80ca01bc397872b014e07240ca808b2bc2208440980a9045a0c4c0cc40a9abc207648d68198814f0b6c57f88cf09ae0a5204dc231013608ca051d3490a62057c0ca40959816026c12c406f8a9a01bc57f9367040901be037854d05be2bfc46788070a9e02549a4844d01460cfc18d40a385162e7a04ac4b1181501be2a781bc80d701ec00e8649031e020457f806f02b605bc0de842300d501be00e872b004605fc04a807b054a09b41848649020601bc040818f05ae3c4435f82c1057e01440de8b37297616e47049223113a1dd42fc8e0305050256011807b003a192439c406bacce014200ec0950e22043c00e803d0e220254087804500a201ec1008205037a12c422f806a812b068c0c8802304da014436496df007a080203dc0af012a01ec13b801d808a153c06b801c80f701ec027809500ca077c0de805108be048204bc0970015025601181ab00ad020638f80230c96050a03dc023037101ae6f1929d06ea029c062404d89ae0be2022c16f008900760268023007a0074388830900ee01ac081834705fe1afc988406b8046040c184843b0926126c1a3822918e220bc0c3404d804600f400e8103009a318200ec711003a043c1f78102808b00f43888045018e033c068801d021e251a022c71106120b7c03b857b0e220c2416f8077007a008c081804d008a0cd400584a5149101361848dd7265e0c0435f9356808b31843af403d80460c243888117020600f4022816f05be01dc026806b06720cd471b8097010231c441788331afe0dbc290814880d70b7c0b7830900161d246bd404d85da0c840054045809a02bc57f8309022e03040228713100600f40118103083e) (q (ReplayFast.packedGroup 6 0x10c279875b2b0a2f1c88887e3167603bc5fc84b1002e00740268004803b021c00e8074802f00040438075008613cc5d9811122221f8c59d9585178e045400b801d80164d0200bc001008613cc043800f18161d6c0778bf90dea304405280171829003e043837700ea51845d9400b80a601d2003c11119b22eda002c0010086000c37f806b0eb6007c395830b000605bc002819f0d82093cb08400580020b7c01e804300061bfc035875b003e193403b816f00fa069c005809f062a0362001c007023200040038133000a01d4088801d02ea00dc004800f06da000c8a380290b8e171489f9149134e128c01682e327ee44641ab83e9221900a65a18c2519b62eea007c001003a05d401b8009000e04cc002800f0086102c20883f9080a450c82a913f052e12249b9835b01061dec9e383650ba24524993867c803b00040038133000a01d402184f3003a03d482a8029227e091c1a482e8806f0014003820a8053016ca23913d06ba450a00eccb51ca2021403f913d2286033400d80ff076e44fa002c0050001003e03980010052003c03a80071caa02c402c400f800200dc175800f00021b9c1858a85064e00dc03a813f000e1b2c3b7935302720764993801c80530004014836b00dd01ce014806f875e0004034c0750d96198c0214029800204fc01b8bcb00ea001c605804309e62cfc093959f19d5001e000830d000e003c96d875b0e160b6477485f9005201a40d386e70a9e566c635804309e65c4417b406980ea303456c931e8053000400386e7034e0c34007854f2b3601ec1ba8073032e1e440438001000e003c186875b0e160b6460692db00ea052c0f68ad901520442003c0010356010c28f800100521d6c0d580ef00ea010c279800700de01a46ab8aef01c2358a034c00100de001c72a875b035600a4077804309e601a458d8897161a2cc42b68e9310fa2cbc42c86132cde57641ba86b11e3e393c39c4069800201bc003802902961d6c0d580ef00f601d40348141199a38a2037c007035601d46058d7700d22cb2003c001010206ac6058e5501122ba46b8806f0cbe001a044c0010356302c72a86dd00ea1b2c0348ee7164d020600086dd005206ac0d3830d008613cc6f78311004a346c16f816f05fe01e6360800a805300040d580750d96010c27980290cae01e404095bd18162f2c44288e1023e313c574408180f200a432b80810112021e0438110811301d43658d911a961b7c18e88dc810f000403a804309e602aa040c0010052069c186875b00ee5494ae14079982a021c08840298222000403a8029010217e40d586cb008613cc03c8087181625bcade8c7f00ee38a2043c00100ea010c279812504421ec40ab8075189e05046944079805206ac6158001005202040d3830d00ea010c279875b00f2184c042842105b23054110887d0482301a03cc0751afa33646064029800202040888079010e39540148075181a313c5e6402980021d6c186802917760a245e740878102044403c81ab00ea021c00883af00ee01bc02c4087800201ec03a92610cb6021c4be8bd1189e3042043c39d118e492203cc00100f6069c0d5830d00ea010c279875b0c264424042842105b20044930800d0cbe19245e78c0f120201e2040c001000601ac021875b01a6007c0bc884480f70004021807b081606ac774938880f700040d5846c80f300043ad812280eb000403d807500f22a9c0ba8b9f19aa134c02184f3193e35cc9a7407b80022e6c364807902ea2e7c02184f32b7901e600080750086147c1bb8aa717322e6c9ff834c80eb0004021807500f206ac28f4079800201d44be8ba500ee0aec03c8c4d0b0e311c269875b02ea03bc621916f18821b9415c92b680f300040ba8b9f00ea0aec8b78aa700f2339c26988d510d24d3c6534079800205d43ad807501de25f45d28b9300021d6c72b832b084a196c409889b17521b9c28281f880ef00043ad80b5017501d65cd8aa7166a569c5c8406f83d22e7a035c00100861c2c169806b0a3a346a035c86d00ea01bc536806a80eb04cc08c8da080df000435b87170d5e576403a85b50752070405a886d03da01bc05f8495083e2c5c9f0850280eb0ea465a80bf083e46ca039c48308f61cb424e8c6a80df362c751834f1d5501ae18b8d8a80d300040a082b1008613cc034406782de35b2032cbdb09ea2f7a030cbb709ea2eca02bd085247e0d7c1a8923d270e48ea028c67504d2269a027c0af1f6e4e32022c0010e021ba40f5403d8126025a012d3730a55008e846924b06c6494a003c6dd29d656a2000c06500a2001c2698001040a13d46a08236800f001c1bb946103210076185865321422fd484b40018d96001c011870b000201743ab8b83023a02ec027818f0b0e09540118001003a070a011c007004602cc035837702e20142011c285000e0ddc0c2400780ca001c04d401d81020072003c31b2dd2001c0118c031815001e0038023004a06ac3aa80010e1602ec291805d0aae3b3c810838b05e209b491440258a4639ec0998ecf22c20094436905c804b0d841ac835d22b6458c0839156800f008c18d80071cf600948b3886110b61ed43e38157028206640008189013200f4775804e807b12f40e54025804a135c0648206800f00043aa870b2dd2001a011c31b09f60142003c4bd035602ec5ed81ff24d6) (ReplayFast.packedGroup 6 0xc005809700a6035c36e800d17121fa45dd400da2de3b9a005c00d000601a402e80a7002e002c0298093009a106c012871f0d62488420f81d91c7a29fc33a812900522e8a005c0170006002c02e400d800601742508ff3077a4e1405a8017001745bc06b96d900c1000e0a58003014e002c05b80a501020c1c0888ad100f6007c237818b01164cbc35a80488017029c022800b00b6002c05380450cea1934028808b00921ad469e804e8017000c022800b001a0ef4016801b026a0cda006c4a10017004c0668047008a008c017803f0006029c24b849d08360514029800b1a3601fc033816f05be01e2005cd0b060e1084045803900921ad486582ff0016015c04e400b801e002c004805d049e039c00690c3218a243c8484013808e008c01783072f5e029c015808b00921ad4865821b09760d0c033801280af1ee483f4047805e029c06280f715ea432c35a804901161582001c023014e000c06280f305a22bd43c881f5008e00bc86586b5057e012402680c700a642e2023c791000603cc01180c5008a3fcc1fe879b0126015c063402f814e013a001c0230016029c17380b90006103c20480a90116012435786b50d6200bc2a5865300e202b497981f51eba11e4126904d093a075c6488343061e00c2017c0a90aca008c001840f08120ff417380a70f22039c12e80f11342019401781f5007d00be0538065001e008c005800900ba00bc29590bf17de0d9c023884e805f011410e821b005d019605b8ad0808f011c18c831f0109000e02e8097002e018400180a100c9015e02686b101261c7c022829b0b6a2594964404f818200fe91f923d09d6463a015c0a70ac1008e02280230076025c30c86510055008e022803f0032003c7968023014e00ec30c8cbb011616b40b9804f019e02cc1688039005d013e0228019001e3cb4011803b0842022c01f861903ce3c4c2d98cbb014e099c183808100ad00fe04b803a8033129c01f400b809e390403e800b011202f402482570559002e027809104123a5471780192162002c017c05d014e0034017407d818a3cf2027ce4105ca022405e80490e3e1c8c3dd80a2805f03049214023805e008a022c089012a01cc024808b007500960539389014e00ec022804f1416016c012925a809f003c05386852f764892022c073012900fe02781ea807722bc00b4011802213140074017814e005c01d90c32712003a01dc07d012a01cc0448049018a02ec007803b01e63aecb0380c6807700ec9858044802f01f404a80730bbe494c00b8105015e003c079803a802f01f404a85df24a61784004808900921c8c38f80730bf202f42df9229002e00ec00784992c71005e7f49607002e43e401f91ee80fb029c505937300b601f432a8075814e4e22028c0512abd0176053800480b74dcca5c404f808a00ec02d808d24a5011602280150696421a022d24b06ba423201dc1f306c24232017c02f21120d44922402f82ba0d7c843402b81e2022c04b804926da0584a27400180022e1406a805e804f00bc0669323009e03e407881450076033406580450e3e009c33e80b11009009e0158027003207ac2cb809e809f00ec0668561009e00ec06680cb01f219f407b81a9006a004a02bc0c100ad013e07c80f101b2051201dc0f901e2026401d8075009e20140a2404f819a455201dc0f901e2033401783b7028a026430c85b12fba013c047805d01f203ac065803b08fe0ce405f8b6f2f0d013e000808f00ba00bc015804f06825e1a06cc075100901965cd84f5173d000e0018064809f000c0274001827e000206bc00302b10356667800081a700040018c7481a3000c1a940cf800607ba038c071000103261678000818f000c9b140c580064cda061d2db000103060018a30817f000c85540bd8fae000205dc003056d02e600191bc816f000c19840b59ca60002059c003202902c63d58000815f000c0a340ab80062482054c0031c71029e7b28000814b000c232409fabfe000204ed4990001026e7748000813345ec00040978e12000204acedf0001024e9768000811f1d4c000408b8eb20002044c6e90001021e0018bac810b000c695408380062f6a040c003065901fe00181b480fb000c155407b800606ba03bc003036501d6306800080e71844000406f800634ca036c00315c501ae0018c9a80d3000c152405f80062f7a02cc00317c5014e3098000809b1c1c00040498e0a0002021c00316f500f60018d38806f000c68c403580060b52014c00300ca36cc030401f800606da00ec0031729003e0078110802f017c0f6400f802e003c84540178002000c7ae81f510da450c8ca815124ba147471c400f80da003c00e801721ed007600181b3033a065c0cd899b08f9005e00b814b2329005e00181b3006a0374036813b08fa062c8ea80031ad6489c0d9817d0fde3a5c14c809d0f0e05ec9c681a0801f15d492e800f22864eec8ca81531eba422a007c15502a2422c0fa9194801700bc5c5821f219500165d481112dd23052001c0751f4221f400080870006010c37f806b001600143ad830d05b22fe40078c0b09e60902005c111010e003c03a8bb300922cea002c087001e302c0028bf90962005a002c001000a0464043800f00ea1d6c0778077178e002caf040178002003c0438069181500160008087176604440078c0b00ea))) (q (ReplayFast.packedGroup 3 0x60058011001600340098b9f0d962edc6128055002a00140618000802b017c32f822b07261a340b38b848027002c1d7800f092e58e2006c077001715d4001c013002e025c029800b22de17e42539597002a011400584a70006017432f800d1f76528200bc0750015004e009803a802b000c03440138af2002a006cb8905320162005c0450006002c007805d0032581c0098069001a31545bc89e500850036007800b001a00cc00c803b012e581c00a936d000601a41bd80d124450036007800b0032000c009800d00ba044c4f280aa80270584ace938517d2012c0138030801b47bc0f9801523da4e1c8f5400b80ba) (q (ReplayFast.packedGroup 2 0xc279806f00da01ac3708c4f22ce00dc42b885900424a8c431887d0012353c2e89103007a032412080848003002c0068001000e000c27981110ad221f442c800f1722459c5d9400f800613cc0888569110e208443d92a31e860014069840b080a49ac020800f231212c45cc8cd917f1001e6058007173d) (ReplayFast.packedGroup 1 0xd400580070026000c0008073013604440028261172220645d94003810e020c088935900390006006800b000e0004041801d00c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38841 : (runProg 6 (evenMask 217) (s38841,get4 s38841 0) p38841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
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
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h43 h46 h54 h56 h61 h64 h76 h80 h84 h90 h91 h106 h107 h111 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u79 := (R u111 (R u80 (R u71 Z740 71) 80) 111)
  have u16 := (R u80 Z758 80)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s38841 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3569,Z6600,(R u1 Z4 1)⟩,⟨Z943,(R Z4383 u106 106),(R Z7589 u28 28),Z943⟩,⟨Z1856,(R (R Z5143 u20 20) u84 84),Z1856,Z1856⟩,⟨(R u56 Z2671 56),Z5685,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R Z190 u84 84),Z3761,Z6825,(R Z190 u84 84)⟩,⟨(R u71 Z1161 71),Z4671,Z7825,(R u71 Z1161 71)⟩,⟨Z1975,Z5285,Z1975,Z1975⟩,⟨(R u56 Z2884 56),Z5837,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3988 u76 76) u90 90),Z7018,(R u1 Z392 1)⟩,⟨Z1497,(R Z4848 u76 76),Z1497,Z1497⟩,⟨(R u43 Z2249 43),(R Z5399 u90 90),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3118,Z6078,Z3118,Z3118⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R (R Z4170 u20 20) u84 84),Z7227,(R (R Z674 u16 16) u46 46)⟩,⟨Z1725,(R (R (R Z5063 u20 20) u84 84) u106 106),Z1725,Z1725⟩,⟨(R u80 Z2499 80),(R Z5502 u91 91),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3355,Z6406,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,Z6652,(R u65 Z26 65)⟩,⟨Z1056,(R Z4432 u106 106),(R Z7688 u28 28),Z1056⟩,⟨Z1876,(R (R Z5171 u20 20) u84 84),Z1876,Z1876⟩,⟨Z2719,(R Z5710 u106 106),Z2719,Z2719⟩⟩,⟨⟨Z270,Z3805,Z6864,Z270⟩,⟨Z1222,(R Z4746 u76 76),Z1222,Z1222⟩,⟨(R u111 (R u71 Z2021 71) 111),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u57 Z2947 57),Z5902,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z452,(R Z4028 u76 76),Z7096,Z452⟩,⟨Z1574,(R Z4878 u76 76),Z1574,Z1574⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z5423 u91 91),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3202 126),Z6150,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4223,Z7266,(R u7 Z716 7)⟩,⟨Z1761,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1761,Z1761⟩,⟨Z2560,Z5562,Z2560,Z2560⟩,⟨Z3415,Z6448,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,Z6713,(R u1 Z42 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4531,(R Z7739 u28 28),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1919,(R (R Z5193 u90 90) u91 91),Z1919,Z1919⟩,⟨Z2767,Z5749,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z315 7),Z3860,Z6894,(R u7 Z315 7)⟩,⟨(R u121 Z1280 121),(R (R (R Z4767 u20 20) u76 76) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2071,(R Z5350 u90 90),Z2071,Z2071⟩,⟨(R u121 Z2963 121),Z5988,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u43 Z503 43),Z4091,(R Z7131 u28 28),(R u43 Z503 43)⟩,⟨(R u80 Z1638 80),(R (R Z4915 u20 20) u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2339,(R Z5447 u91 91),Z2339,Z2339⟩,⟨(R u111 Z3243 111),Z6232,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4275 u90 90) u106 106),Z7313,(R u1 Z828 1)⟩,⟨Z1819,(R (R (R Z5101 u20 20) u84 84) u91 91),Z1819,Z1819⟩,⟨Z2614,(R Z5615 u106 106),Z2614,Z2614⟩,⟨Z3454,Z6502,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3715,(R Z6754 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1125,(R Z4587 u106 106),(R Z7762 u28 28),Z1125⟩,⟨Z1954,(R Z5237 u106 106),Z1954,Z1954⟩,⟨(R u56 Z2832 56),(R Z5779 u106 106),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z338 7),Z3882,Z6920,(R u7 Z338 7)⟩,⟨Z1447,(R (R Z4798 u76 76) u90 90),Z1447,Z1447⟩,⟨Z2151,(R Z5372 u90 90),Z2151,Z2151⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6026,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z615,(R (R Z4138 u20 20) u84 84),Z7163,Z615⟩,⟨(R u1 Z1675 1),(R Z4964 u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u111 (R (R Z2452 u79 79) u107 107) 111),(R (R Z5471 u91 91) u106 106),(R u111 (R (R Z2452 u79 79) u107 107) 111),(R u111 (R (R Z2452 u79 79) u107 107) 111)⟩,⟨Z3317,Z6360,Z3317,Z3317⟩⟩,⟨⟨Z884,(R Z4327 u91 91),(R Z7491 u28 28),Z884⟩,⟨Z1835,(R (R Z5121 u20 20) u84 84),Z1835,Z1835⟩,⟨Z2646,(R Z5653 u106 106),Z2646,Z2646⟩,⟨Z3521,(R Z6546 u28 28),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,Z6614,(R u1 Z13 1)⟩,⟨(R (R Z967 u84 84) u91 91),Z4392,(R Z7593 u28 28),(R (R Z967 u84 84) u91 91)⟩,⟨Z1860,(R (R (R Z5149 u20 20) u84 84) u106 106),Z1860,Z1860⟩,⟨(R u56 Z2683 56),Z5689,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3775,(R Z6841 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),Z4680,Z7844,(R u71 Z1169 71)⟩,⟨(R u7 Z1984 7),Z5291,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z5852,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3996 u76 76),Z7041,(R u65 Z418 65)⟩,⟨(R u126 Z1536 126),(R Z4854 u76 76),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2253,(R Z5406 u90 90),Z2253,Z2253⟩,⟨Z3123,Z6094,Z3123,Z3123⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4176 u20 20) u84 84),Z7241,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1734,(R (R Z5068 u20 20) u84 84),Z1734,Z1734⟩,⟨(R u57 Z2515 57),Z5513,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3373,(R Z6412 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z6660,(R u65 Z30 65)⟩,⟨Z1067,Z4447,(R Z7693 u28 28),Z1067⟩,⟨Z1894,(R (R Z5176 u20 20) u84 84),Z1894,Z1894⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5716 u106 106),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z290,Z3824,Z6874,Z290⟩,⟨(R Z1232 u120 120),(R (R (R (R Z4753 u20 20) u76 76) u84 84) u91 91),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u56 Z2036 56),(R (R Z5322 u90 90) u91 91),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2951 121),Z5954,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z461,(R (R Z4051 u20 20) u84 84),Z7107,Z461⟩,⟨Z1594,(R Z4885 u76 76),Z1594,Z1594⟩,⟨Z2295,(R Z5430 u91 91),Z2295,Z2295⟩,⟨(R u126 Z3206 126),Z6166,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 Z799 80),Z4239,Z7272,(R u80 Z799 80)⟩,⟨Z1765,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1765,Z1765⟩,⟨(R Z2585 u54 54),Z5583,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3424,(R Z6456 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,Z6723,(R u65 Z63 65)⟩,⟨Z1105,Z4548,(R Z7743 u28 28),Z1105⟩,⟨Z1923,(R Z5200 u90 90),Z1923,Z1923⟩,⟨(R u126 Z2803 126),(R Z5763 u106 106),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z319 71),Z3864,Z6899,(R u71 Z319 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4776 u76 76),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2079 u120 120),(R Z5355 u90 90),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5998,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z4107,(R Z7136 u28 28),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1643,(R Z4921 u90 90),Z1643,Z1643⟩,⟨(R u126 Z2384 126),(R Z5453 u91 91),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u111 Z3247 111),Z6260,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4284 u90 90),Z7336,(R u65 Z845 65)⟩,⟨Z1823,(R (R Z5107 u20 20) u84 84),Z1823,Z1823⟩,⟨Z2625,Z5627,Z2625,Z2625⟩,⟨Z3488,Z6510,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3722,Z6760,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,Z4632,Z7777,Z1129⟩,⟨Z1959,Z5251,Z1959,Z1959⟩,⟨Z2862,(R Z5788 u106 106),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z361 71),Z3886,(R Z6961 u28 28),(R u71 Z361 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z4806 u76 76) u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2162 u46 46),(R (R Z5377 u90 90) u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3046 121),Z6036,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z625,(R (R Z4144 u20 20) u84 84),Z7182,Z625⟩,⟨(R u65 Z1695 65),Z5010,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R Z5483 u91 91),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3322,Z6374,Z3322,Z3322⟩⟩,⟨⟨Z909,(R Z4339 u91 91),Z7518,Z909⟩,⟨Z1839,(R (R Z5126 u20 20) u84 84),Z1839,Z1839⟩,⟨Z2656,Z5659,Z2656,Z2656⟩,⟨Z3530,(R Z6553 u28 28),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,Z6628,(R u1 Z18 1)⟩,⟨Z1032,Z4405,Z7614,Z1032⟩,⟨Z1864,(R (R (R Z5153 u20 20) u84 84) u106 106),Z1864,Z1864⟩,⟨Z2700,Z5694,Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3782,(R Z6847 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),Z4708,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),Z5306,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2933 57),Z5859,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4007 u76 76),Z7055,(R u65 Z427 65)⟩,⟨Z1553,(R (R Z4861 u76 76) u106 106),Z1553,Z1553⟩,⟨Z2257,(R Z5411 u90 90),Z2257,Z2257⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6120,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z683,(R (R Z4186 u20 20) u84 84),(R Z7249 u28 28),Z683⟩,⟨Z1741,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z1741,Z1741⟩,⟨(R u121 Z2541 121),(R Z5532 u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3382,Z6424,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,Z6682,(R u65 Z34 65)⟩,⟨Z1074,(R Z4474 u106 106),Z7713,Z1074⟩,⟨Z1900,(R (R Z5181 u20 20) u84 84),Z1900,Z1900⟩,⟨Z2748,Z5731,Z2748,Z2748⟩⟩,⟨⟨Z294,Z3830,Z6885,Z294⟩,⟨(R u57 Z1239 57),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u56 Z2044 56),(R Z5332 u90 90),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2955 121),Z5964,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4060 u90 90),Z7119,(R (R Z488 u76 76) u106 106)⟩,⟨(R (R Z1604 u79 79) u91 91),(R Z4897 u76 76),(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z5436 u91 91),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨(R u126 Z3210 126),(R Z6194 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R (R Z4256 u90 90) u91 91),Z7277,(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1794,(R (R (R Z5091 u20 20) u84 84) u91 91),Z1794,Z1794⟩,⟨Z2598,(R Z5598 u106 106),Z2598,Z2598⟩,⟨Z3433,Z6472,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,Z6727,(R u65 Z67 65)⟩,⟨Z1113,(R Z4562 u106 106),(R Z7749 u28 28),Z1113⟩,⟨Z1931,(R Z5206 u90 90),Z1931,Z1931⟩,⟨(R u126 Z2816 126),(R Z5768 u106 106),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z326 71),Z3874,Z6906,(R u71 Z326 71)⟩,⟨(R Z1363 u28 28),(R (R Z4787 u76 76) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2083,(R Z5361 u90 90),Z2083,Z2083⟩,⟨Z3018,Z6006,Z3018,Z3018⟩⟩,⟨⟨Z550,(R (R Z4124 u20 20) u84 84),Z7143,Z550⟩,⟨Z1650,(R Z4940 u90 90),Z1650,Z1650⟩,⟨(R Z2396 u106 106),(R Z5459 u91 91),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3259,Z6272,Z3259,Z3259⟩⟩,⟨⟨(R u65 Z853 65),(R Z4305 u90 90),Z7346,(R u65 Z853 65)⟩,⟨Z1827,(R (R Z5111 u20 20) u84 84),Z1827,Z1827⟩,⟨Z2632,Z5636,Z2632,Z2632⟩,⟨Z3498,Z6518,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z159,Z3737,Z6794,Z159⟩,⟨(R u7 Z1139 7),Z4647,Z7798,(R u7 Z1139 7)⟩,⟨Z1963,Z5264,Z1963,Z1963⟩,⟨Z2866,Z5821,Z2866,Z2866⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z3976 u76 76),Z6985,(R u80 (R u71 Z365 71) 80)⟩,⟨Z1476,(R Z4821 u76 76),Z1476,Z1476⟩,⟨(R u43 Z2213 43),(R Z5390 u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3092 u64 64),Z6052,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z644,(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z7205 u28 28),Z644⟩,⟨(R u65 Z1703 65),(R Z5019 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u111 (R u80 Z2484 80) 111),(R Z5489 u91 91),(R u111 (R u80 Z2484 80) 111),(R u111 (R u80 Z2484 80) 111)⟩,⟨Z3328,Z6382,Z3328,Z3328⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4344 u91 91),(R Z7529 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨Z1848,(R (R Z5132 u20 20) u84 84),Z1848,Z1848⟩,⟨Z2662,(R Z5665 u106 106),Z2662,Z2662⟩,⟨Z3545,(R Z6568 u28 28),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,Z6636,(R u65 Z22 65)⟩,⟨Z1049,Z4419,Z7628,Z1049⟩,⟨Z1868,(R (R Z5166 u20 20) u84 84),Z1868,Z1868⟩,⟨(R (R Z2715 u84 84) u120 120),Z5701,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z247,Z3799,Z6857,Z247⟩,⟨(R u56 Z1197 56),(R (R Z4736 u76 76) u91 91),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2013 71),(R (R Z5313 u90 90) u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2940 57),Z5868,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z436,(R Z4019 u76 76),(R Z7085 u28 28),Z436⟩,⟨Z1563,(R (R Z4866 u76 76) u106 106),Z1563,Z1563⟩,⟨Z2261,(R Z5418 u91 91),Z2261,Z2261⟩,⟨(R u126 Z3198 126),(R Z6132 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 Z690 80),Z4203,(R Z7255 u28 28),(R u80 Z690 80)⟩,⟨Z1754,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1754,Z1754⟩,⟨(R u121 Z2548 121),Z5541,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3388,Z6432,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,Z6698,(R u1 Z38 1)⟩,⟨Z1079,Z4506,Z7729,Z1079⟩,⟨Z1908,(R (R Z5186 u20 20) u84 84),Z1908,Z1908⟩,⟨Z2758,Z5743,Z2758,Z2758⟩⟩,⟨⟨Z298,Z3837,Z6890,Z298⟩,⟨(R u57 Z1248 57),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2058,(R (R Z5342 u90 90) u106 106),Z2058,Z2058⟩,⟨(R u121 Z2959 121),Z5978,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4079,Z7126,(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z4910 u20 20) u84 84),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u111 Z2323 111),(R Z5442 u91 91),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6212,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z811,(R Z4267 u90 90),Z7285,Z811⟩,⟨(R Z1815 u107 107),(R (R (R Z5096 u20 20) u84 84) u91 91),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2610,(R Z5609 u106 106),Z2610,Z2610⟩,⟨Z3443,Z6492,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,Z6741,(R u65 Z71 65)⟩,⟨Z1119,(R Z4575 u106 106),(R Z7754 u28 28),Z1119⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5215 u91 91),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u56 Z2826 56),(R Z5773 u106 106),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3878,Z6911,(R (R u71 Z333 71) u79 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z4793 u76 76) u90 90),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u121 Z2126 121),(R Z5366 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3022 57),Z6014,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R (R Z4130 u20 20) u84 84) u91 91),Z7153,(R (R Z571 u16 16) u28 28)⟩,⟨Z1659,(R Z4950 u90 90),Z1659,Z1659⟩,⟨(R u111 Z2441 111),(R (R Z5465 u91 91) u106 106),(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R u126 Z3302 126),Z6352,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z864,(R Z4315 u91 91),Z7365,Z864⟩,⟨Z1831,(R (R Z5116 u20 20) u84 84),Z1831,Z1831⟩,⟨Z2642,Z5646,Z2642,Z2642⟩,⟨Z3505,Z6532,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3756,(R Z6808 u28 28),(R Z165 u20 20)⟩,⟨(R u7 Z1146 7),Z4659,Z7810,(R u7 Z1146 7)⟩,⟨Z1971,(R Z5270 u106 106),Z1971,Z1971⟩,⟨(R Z2874 u120 120),Z5830,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z6997 u28 28),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1487,(R Z4841 u76 76),Z1487,Z1487⟩,⟨(R u43 Z2245 43),(R Z5395 u90 90),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3102,(R Z6062 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z650,(R (R Z4162 u20 20) u84 84),(R Z7217 u28 28),Z650⟩,⟨Z1718,(R (R (R Z5058 u20 20) u84 84) u91 91),Z1718,Z1718⟩,⟨(R u111 (R u80 Z2489 80) 111),(R Z5494 u91 91),(R u111 (R u80 Z2489 80) 111),(R u111 (R u80 Z2489 80) 111)⟩,⟨Z3341,Z6398,Z3341,Z3341⟩⟩,⟨⟨(R Z938 u20 20),Z4371,(R Z7568 u28 28),(R Z938 u20 20)⟩,⟨Z1852,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1852,Z1852⟩,⟨Z2666,(R Z5670 u106 106),Z2666,Z2666⟩,⟨Z3563,Z6584,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,Z6602,(R u1 Z5 1)⟩,⟨Z956,(R Z4384 u106 106),(R Z7590 u28 28),Z956⟩,⟨Z1857,(R (R Z5144 u20 20) u84 84),Z1857,Z1857⟩,⟨(R u56 Z2672 56),Z5686,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3762,(R Z6829 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),Z4672,Z7826,(R u71 Z1163 71)⟩,⟨Z1976,Z5287,Z1976,Z1976⟩,⟨(R u56 Z2885 56),Z5841,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z3990 u76 76) u91 91),Z7020,(R u1 Z395 1)⟩,⟨Z1498,(R (R Z4849 u76 76) u106 106),Z1498,Z1498⟩,⟨(R u43 Z2250 43),(R Z5401 u90 90),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3119,Z6080,Z3119,Z3119⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4171 u20 20) u84 84),Z7231,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1726,(R (R Z5065 u20 20) u84 84),Z1726,Z1726⟩,⟨Z2507,(R Z5504 u91 91),Z2507,Z2507⟩,⟨Z3357,Z6408,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,Z6653,(R u65 Z27 65)⟩,⟨Z1058,Z4439,(R Z7689 u28 28),Z1058⟩,⟨Z1879,(R (R Z5172 u20 20) u84 84),Z1879,Z1879⟩,⟨Z2731,(R Z5712 u106 106),Z2731,Z2731⟩⟩,⟨⟨Z287,Z3806,Z6865,Z287⟩,⟨(R Z1229 u84 84),(R Z4749 u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2022 71),(R (R Z5319 u90 90) u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z5906,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z453,(R Z4042 u76 76),(R Z7097 u28 28),Z453⟩,⟨Z1581,(R Z4879 u76 76),Z1581,Z1581⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z5426 u91 91),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3203 126),Z6152,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4227,Z7267,(R u7 Z719 7)⟩,⟨(R Z1762 u106 106),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2576,Z5565,Z2576,Z2576⟩,⟨Z3417,Z6450,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,Z6717,(R u1 Z44 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4532,(R Z7740 u28 28),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1920,(R Z5194 u90 90),Z1920,Z1920⟩,⟨Z2769,Z5752,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z316 7),Z3861,Z6895,(R u7 Z316 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z4768 u76 76) u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2074,(R Z5351 u90 90),Z2074,Z2074⟩,⟨(R u121 Z2964 121),(R Z5990 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u43 Z509 43),Z4095,(R Z7132 u28 28),(R u43 Z509 43)⟩,⟨(R u80 Z1640 80),(R (R Z4916 u20 20) u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2346,(R Z5448 u91 91),Z2346,Z2346⟩,⟨Z3244,Z6244,Z3244,Z3244⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4276 u90 90) u106 106),Z7320,(R u1 Z830 1)⟩,⟨Z1820,(R (R Z5102 u20 20) u84 84),Z1820,Z1820⟩,⟨Z2619,(R Z5616 u106 106),Z2619,Z2619⟩,⟨Z3455,Z6506,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3716,Z6756,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1126,Z4623,(R Z7764 u28 28),Z1126⟩,⟨Z1955,Z5245,Z1955,Z1955⟩,⟨Z2836,(R Z5782 u106 106),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z340 7),Z3883,Z6925,(R u7 Z340 7)⟩,⟨Z1459,(R (R Z4800 u76 76) u91 91),Z1459,Z1459⟩,⟨(R Z2157 u46 46),(R (R Z5374 u90 90) u106 106),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3033 57),Z6028,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z620,(R (R Z4139 u20 20) u84 84),Z7168,Z620⟩,⟨(R u65 Z1689 65),Z4977,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 (R (R Z2453 u79 79) u107 107) 111),(R (R Z5472 u91 91) u106 106),(R u111 (R (R Z2453 u79 79) u107 107) 111),(R u111 (R (R Z2453 u79 79) u107 107) 111)⟩,⟨Z3318,(R Z6362 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4331 u91 91) u106 106),Z7505,(R Z885 u20 20)⟩,⟨Z1836,(R (R Z5122 u20 20) u84 84),Z1836,Z1836⟩,⟨Z2647,Z5656,Z2647,Z2647⟩,⟨Z3524,(R Z6548 u28 28),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,Z6616,(R u1 Z15 1)⟩,⟨(R (R Z968 u84 84) u91 91),Z4396,(R Z7595 u28 28),(R (R Z968 u84 84) u91 91)⟩,⟨Z1861,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1861,Z1861⟩,⟨(R Z2690 u20 20),Z5691,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3776,(R Z6843 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),Z4691,Z7845,(R u71 Z1171 71)⟩,⟨(R u7 Z1987 7),Z5294,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z5855,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3999 u76 76),Z7042,(R u65 Z421 65)⟩,⟨(R u126 Z1541 126),(R Z4857 u76 76),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2254,(R Z5407 u90 90),Z2254,Z2254⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6098,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4182 u20 20) u84 84),Z7243,(R u80 Z679 80)⟩,⟨Z1735,(R (R Z5069 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u57 Z2518 57),Z5517,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3375,Z6416,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,Z6666,(R u65 Z31 65)⟩,⟨Z1070,Z4448,(R Z7695 u28 28),Z1070⟩,⟨Z1895,(R (R Z5177 u20 20) u84 84),Z1895,Z1895⟩,⟨(R (R Z2743 u54 54) u61 61),Z5726,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z291,Z3826,Z6876,Z291⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z4754 u20 20) u76 76) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u56 Z2038 56),(R (R Z5323 u90 90) u91 91),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2952 121),Z5956,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z462,(R (R Z4052 u20 20) u84 84),(R Z7108 u28 28),Z462⟩,⟨(R (R Z1600 u79 79) u91 91),(R Z4887 u76 76),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨Z2313,(R Z5432 u91 91),Z2313,Z2313⟩,⟨(R u126 Z3207 126),Z6168,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 Z800 80),Z4248,Z7273,(R u80 Z800 80)⟩,⟨(R u43 Z1773 43),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R Z2586 u54 54),Z5586,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3425,Z6460,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,Z6724,(R u65 Z64 65)⟩,⟨Z1108,Z4551,(R Z7744 u28 28),Z1108⟩,⟨Z1924,(R Z5201 u90 90),Z1924,Z1924⟩,⟨(R u126 Z2806 126),(R Z5764 u106 106),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z321 71),Z3866,Z6900,(R u71 Z321 71)⟩,⟨(R Z1312 u28 28),(R Z4782 u76 76),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2080 u120 120),(R Z5356 u90 90),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6000,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107),Z4116,Z7138,(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107)⟩,⟨(R u80 Z1644 80),(R Z4927 u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u126 Z2388 126),(R (R Z5454 u91 91) u106 106),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u111 Z3254 111),Z6264,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4286 u90 90),Z7337,(R u65 Z847 65)⟩,⟨Z1824,(R (R Z5108 u20 20) u84 84),Z1824,Z1824⟩,⟨Z2626,Z5628,Z2626,Z2626⟩,⟨Z3489,Z6512,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3729,Z6762,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),Z4635,Z7778,(R u7 Z1132 7)⟩,⟨Z1960,Z5254,Z1960,Z1960⟩,⟨Z2863,Z5817,Z2863,Z2863⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z3903 u20 20) u84 84),Z6965,(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z4808 u76 76) u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u43 Z2198 43),(R (R Z5378 u90 90) u106 106),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u121 Z3055 121),Z6040,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z631,(R (R Z4147 u20 20) u84 84),Z7184,Z631⟩,⟨(R u65 Z1698 65),(R Z5013 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R Z5484 u91 91),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3323,Z6376,Z3323,Z3323⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4340 u91 91),(R Z7523 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨Z1845,(R (R Z5127 u20 20) u84 84),Z1845,Z1845⟩,⟨Z2658,Z5661,Z2658,Z2658⟩,⟨Z3531,(R Z6554 u28 28),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,Z6630,(R u65 Z19 65)⟩,⟨Z1044,Z4407,Z7616,Z1044⟩,⟨Z1865,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1865,Z1865⟩,⟨Z2706,Z5696,Z2706,Z2706⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3783,Z6849,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1177,Z4716,Z1177,Z1177⟩,⟨(R u71 Z2007 71),Z5308,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2935 57),Z5862,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4010 u76 76) u106 106),(R Z7058 u28 28),(R u65 Z428 65)⟩,⟨Z1554,(R (R Z4862 u76 76) u106 106),Z1554,Z1554⟩,⟨Z2258,(R Z5413 u90 90),Z2258,Z2258⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6124,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z686,(R Z4191 u90 90),(R Z7250 u28 28),Z686⟩,⟨Z1744,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1744,Z1744⟩,⟨(R u121 Z2542 121),Z5537,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3384,Z6426,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3645,Z6686,Z35⟩,⟨Z1075,Z4486,Z7714,Z1075⟩,⟨Z1902,(R (R Z5182 u20 20) u84 84),Z1902,Z1902⟩,⟨Z2749,Z5736,Z2749,Z2749⟩⟩,⟨⟨Z295,Z3832,Z6887,Z295⟩,⟨(R u57 Z1242 57),(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u56 Z2047 56),(R Z5338 u90 90),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2956 121),Z5968,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4063 u91 91),Z7121,(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z4904 u20 20) u84 84),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5438 u91 91),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3211,Z6200,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R Z4259 u90 90),Z7278,(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨Z1797,(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),Z1797,Z1797⟩,⟨Z2602,Z5603,Z2602,Z2602⟩,⟨Z3437,Z6476,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,Z6737,(R u65 Z68 65)⟩,⟨Z1114,(R Z4563 u106 106),(R Z7750 u28 28),Z1114⟩,⟨Z1937,(R Z5207 u90 90),Z1937,Z1937⟩,⟨(R u126 Z2818 126),(R Z5769 u106 106),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z328 71),Z3875,(R Z6907 u28 28),(R u71 Z328 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z4789 u76 76) u90 90) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z5362 u90 90),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 Z3019 57),Z6008,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z555,(R (R (R Z4126 u20 20) u84 84) u90 90),Z7146,Z555⟩,⟨(R u80 Z1651 80),(R Z4944 u90 90),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u111 Z2429 111),(R Z5460 u91 91),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R u126 Z3291 126),Z6276,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4307 u90 90),Z7348,(R u65 Z854 65)⟩,⟨Z1828,(R (R Z5113 u20 20) u84 84),Z1828,Z1828⟩,⟨Z2633,Z5637,Z2633,Z2633⟩,⟨Z3500,Z6526,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3738,Z6795,(R Z162 u20 20)⟩,⟨(R u7 Z1141 7),Z4651,Z7799,(R u7 Z1141 7)⟩,⟨Z1966,Z5266,Z1966,Z1966⟩,⟨Z2869,Z5822,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z3977 u20 20) u76 76) u84 84),(R Z6993 u28 28),(R u71 Z366 71)⟩,⟨Z1481,(R Z4827 u76 76),Z1481,Z1481⟩,⟨Z2242,(R Z5391 u90 90),Z2242,Z2242⟩,⟨(R (R Z3093 u28 28) u64 64),Z6056,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z646 u79 79),(R (R (R Z4152 u20 20) u84 84) u106 106),Z7208,(R Z646 u79 79)⟩,⟨(R u65 Z1704 65),Z5040,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u111 Z2485 111),(R Z5490 u91 91),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3333,Z6384,Z3333,Z3333⟩⟩,⟨⟨(R Z915 u90 90),(R Z4355 u91 91),Z7532,(R Z915 u90 90)⟩,⟨Z1849,(R (R Z5133 u20 20) u84 84),Z1849,Z1849⟩,⟨Z2663,(R Z5666 u106 106),Z2663,Z2663⟩,⟨Z3546,Z6572,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,Z6638,(R u65 Z23 65)⟩,⟨Z1051,Z4427,Z7636,Z1051⟩,⟨Z1869,(R (R Z5167 u20 20) u84 84),Z1869,Z1869⟩,⟨(R Z2716 u84 84),Z5703,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z267,Z3800,Z6858,Z267⟩,⟨(R u56 Z1202 56),(R Z4739 u76 76),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u71 Z2016 71),(R (R Z5314 u90 90) u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),Z5871,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z440,(R Z4020 u76 76),Z7090,Z440⟩,⟨Z1564,(R (R Z4867 u76 76) u106 106),Z1564,Z1564⟩,⟨Z2268,(R Z5419 u91 91),Z2268,Z2268⟩,⟨(R u126 Z3199 126),Z6136,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u80 Z692 80),Z4211,(R Z7256 u28 28),(R u80 Z692 80)⟩,⟨Z1757,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z1757,Z1757⟩,⟨(R u121 Z2550 121),(R Z5546 u106 106),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3390,Z6434,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,Z6700,(R u1 Z39 1)⟩,⟨Z1082,Z4510,(R Z7733 u28 28),Z1082⟩,⟨Z1909,(R (R Z5188 u20 20) u84 84),Z1909,Z1909⟩,⟨Z2761,Z5745,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z304 7),Z3854,(R Z6891 u28 28),(R u7 Z304 7)⟩,⟨(R u57 Z1250 57),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2061,(R Z5344 u90 90),Z2061,Z2061⟩,⟨(R u121 Z2960 121),Z5980,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z493,(R Z4082 u106 106),(R Z7128 u28 28),Z493⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z4911 u20 20) u84 84) u106 106),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u111 Z2332 111),(R Z5443 u91 91),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6216,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4271 u90 90),Z7288,(R u1 Z814 1)⟩,⟨(R Z1816 u107 107),(R (R (R Z5097 u20 20) u84 84) u91 91),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2611,(R Z5610 u106 106),Z2611,Z2611⟩,⟨Z3445,(R Z6493 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z88,Z3710,Z6743,Z88⟩,⟨Z1121,(R Z4581 u106 106),(R Z7758 u28 28),Z1121⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5220 u91 91),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u56 Z2827 56),(R Z5775 u106 106),(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨Z334,Z3879,Z6912,Z334⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z4794 u76 76) u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2128 121),(R Z5368 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3029 57),Z6016,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z599,(R (R (R Z4131 u20 20) u84 84) u91 91),Z7154,Z599⟩,⟨(R u1 Z1663 1),(R Z4952 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 (R (R Z2449 u79 79) u107 107) 111),(R (R Z5466 u91 91) u106 106),(R u111 (R (R Z2449 u79 79) u107 107) 111),(R u111 (R (R Z2449 u79 79) u107 107) 111)⟩,⟨(R u126 Z3303 126),Z6354,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z869,(R Z4316 u91 91),Z7383,Z869⟩,⟨Z1832,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1832,Z1832⟩,⟨Z2643,Z5648,Z2643,Z2643⟩,⟨Z3506,(R Z6538 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3758,Z6811,(R Z166 u20 20)⟩,⟨(R u7 Z1148 7),Z4667,Z7813,(R u7 Z1148 7)⟩,⟨Z1972,(R Z5273 u106 106),Z1972,Z1972⟩,⟨(R Z2875 u120 120),Z5831,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z3983 u76 76),(R Z6999 u28 28),(R u71 Z370 71)⟩,⟨Z1490,(R Z4842 u76 76),Z1490,Z1490⟩,⟨(R u43 Z2246 43),(R Z5396 u90 90),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3114,Z6068,Z3114,Z3114⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4163 u20 20) u84 84),Z7220,(R Z651 u79 79)⟩,⟨Z1720,(R (R Z5060 u20 20) u84 84),Z1720,Z1720⟩,⟨(R u111 (R u80 Z2490 80) 111),(R Z5497 u91 91),(R u111 (R u80 Z2490 80) 111),(R u111 (R u80 Z2490 80) 111)⟩,⟨Z3351,Z6400,Z3351,Z3351⟩⟩,⟨⟨(R Z940 u20 20),Z4375,(R Z7578 u28 28),(R Z940 u20 20)⟩,⟨Z1853,(R (R Z5140 u20 20) u84 84),Z1853,Z1853⟩,⟨(R u56 Z2667 56),(R Z5671 u106 106),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3564,Z6594,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,Z6604,(R u1 Z6 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z4390,(R Z7591 u28 28),(R (R Z964 u84 84) u91 91)⟩,⟨Z1858,(R (R Z5146 u20 20) u84 84),Z1858,Z1858⟩,⟨(R u56 Z2677 56),Z5687,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3763,(R Z6839 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1165 71),Z4676,Z7828,(R u71 Z1165 71)⟩,⟨Z1977,Z5288,Z1977,Z1977⟩,⟨(R u56 Z2888 56),Z5846,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3992 u76 76) u91 91),Z7026,(R u1 Z398 1)⟩,⟨(R u126 Z1530 126),(R Z4851 u76 76),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u43 Z2251 43),(R Z5402 u90 90),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3120,Z6082,Z3120,Z3120⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4172 u20 20) u84 84),Z7234,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1729,(R (R Z5066 u20 20) u84 84),Z1729,Z1729⟩,⟨(R u57 Z2509 57),(R Z5505 u91 91),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3359,(R Z6409 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,Z6654,(R u65 Z28 65)⟩,⟨Z1060,Z4442,(R Z7691 u28 28),Z1060⟩,⟨Z1888,(R (R Z5173 u20 20) u84 84),Z1888,Z1888⟩,⟨Z2735,(R Z5713 u106 106),Z2735,Z2735⟩⟩,⟨⟨Z288,Z3809,Z6867,Z288⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z4751 u20 20) u76 76) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R (R Z5320 u90 90) u91 91),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z2949 121),Z5926,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z456,(R Z4046 u76 76),Z7102,Z456⟩,⟨Z1583,(R Z4881 u76 76),Z1583,Z1583⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5427 u91 91),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 Z3204 126),Z6162,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4231,Z7268,(R u7 Z722 7)⟩,⟨(R Z1763 u106 106),(R (R (R Z5084 u20 20) u84 84) u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2581 u54 54),Z5577,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3420,Z6452,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,Z6719,(R u1 Z45 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4536,(R Z7741 u28 28),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1921,(R Z5196 u90 90),Z1921,Z1921⟩,⟨Z2770,(R Z5761 u106 106),Z2770,Z2770⟩⟩,⟨⟨(R u7 Z317 7),Z3862,Z6896,(R u7 Z317 7)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z4772 u76 76),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R Z2077 u120 120),(R Z5352 u90 90),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z5992 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z514,Z4099,(R Z7133 u28 28),Z514⟩,⟨Z1641,(R (R Z4919 u20 20) u84 84),Z1641,Z1641⟩,⟨(R u126 Z2377 126),(R Z5449 u91 91),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u111 Z3245 111),Z6248,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4281 u90 90),(R Z7322 u28 28),(R u65 Z840 65)⟩,⟨Z1821,(R (R Z5103 u20 20) u84 84),Z1821,Z1821⟩,⟨Z2620,Z5625,Z2620,Z2620⟩,⟨Z3456,Z6508,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3718,Z6757,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1127,Z4627,(R Z7765 u28 28),Z1127⟩,⟨Z1956,Z5247,Z1956,Z1956⟩,⟨Z2842,(R Z5784 u106 106),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z341 7),Z3884,Z6926,(R u7 Z341 7)⟩,⟨Z1461,(R (R (R Z4803 u76 76) u91 91) u106 106),Z1461,Z1461⟩,⟨(R Z2159 u46 46),(R (R Z5375 u90 90) u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6030,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z621,(R (R Z4140 u20 20) u84 84),Z7172,Z621⟩,⟨(R u65 Z1692 65),Z4989,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,(R Z5481 u91 91),Z2454,Z2454⟩,⟨Z3319,Z6368,Z3319,Z3319⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4332 u91 91) u106 106),(R Z7512 u28 28),(R Z887 u20 20)⟩,⟨Z1837,(R (R Z5123 u20 20) u84 84),Z1837,Z1837⟩,⟨Z2649,Z5657,Z2649,Z2649⟩,⟨Z3527,(R Z6549 u28 28),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,Z6622,(R u1 Z16 1)⟩,⟨(R Z969 u91 91),Z4399,(R Z7596 u28 28),(R Z969 u91 91)⟩,⟨Z1862,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1862,Z1862⟩,⟨Z2694,Z5692,Z2694,Z2694⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3778,(R Z6844 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),Z4692,Z7848,(R u71 Z1172 71)⟩,⟨(R u7 Z1990 7),Z5296,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z5856,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4000 u76 76),(R Z7043 u28 28),(R u65 Z422 65)⟩,⟨(R u126 Z1542 126),(R Z4858 u76 76),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2255,(R Z5408 u90 90),Z2255,Z2255⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6100,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4183 u20 20) u84 84),Z7244,(R u80 Z680 80)⟩,⟨Z1736,(R (R Z5071 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u121 Z2535 121),Z5519,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3378,Z6418,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,Z6670,(R u65 Z32 65)⟩,⟨Z1072,Z4455,(R Z7696 u28 28),Z1072⟩,⟨Z1897,(R (R Z5178 u20 20) u84 84),Z1897,Z1897⟩,⟨(R (R Z2744 u54 54) u61 61),Z5728,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z292,Z3827,Z6879,Z292⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z4755 u20 20) u76 76) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2041,(R (R Z5325 u90 90) u91 91),Z2041,Z2041⟩,⟨(R u121 Z2953 121),Z5958,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z464,(R Z4058 u90 90),Z7114,Z464⟩,⟨(R (R Z1602 u79 79) u91 91),(R Z4888 u76 76),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z5433 u91 91) u106 106),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨(R u126 Z3208 126),Z6172,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u80 Z804 80),Z4251,Z7274,(R u80 Z804 80)⟩,⟨Z1788,(R (R (R Z5089 u20 20) u84 84) u91 91),Z1788,Z1788⟩,⟨Z2589,Z5587,Z2589,Z2589⟩,⟨Z3427,Z6464,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,Z6725,(R u65 Z65 65)⟩,⟨Z1110,Z4552,(R Z7746 u28 28),Z1110⟩,⟨Z1925,(R Z5202 u90 90),Z1925,Z1925⟩,⟨(R u126 Z2807 126),(R Z5766 u106 106),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z322 71),Z3868,Z6903,(R u71 Z322 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z4783 u76 76),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2081 u120 120),(R Z5357 u90 90),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6002,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),(R (R Z4122 u20 20) u84 84),Z7139,(R (R (R Z545 u79 79) u91 91) u107 107)⟩,⟨(R u80 Z1646 80),Z4935,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u126 Z2390 126),(R Z5456 u91 91),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3255,Z6268,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z849 65),(R Z4291 u90 90),Z7338,(R u65 Z849 65)⟩,⟨Z1825,(R (R Z5109 u20 20) u84 84),Z1825,Z1825⟩,⟨Z2630,Z5630,Z2630,Z2630⟩,⟨Z3491,Z6514,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3733,Z6772,Z141⟩,⟨(R u7 Z1135 7),Z4636,Z7780,(R u7 Z1135 7)⟩,⟨Z1961,Z5257,Z1961,Z1961⟩,⟨Z2864,Z5818,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z363 71),(R Z3974 u76 76),Z6976,(R u71 Z363 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z4811 u76 76) u91 91),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R u43 Z2210 43) u47 47),(R (R Z5380 u90 90) u106 106),(R (R u43 Z2210 43) u47 47),(R (R u43 Z2210 43) u47 47)⟩,⟨(R (R Z3069 u91 91) u107 107),Z6046,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z632,(R (R Z4148 u20 20) u84 84),Z7203,Z632⟩,⟨(R u65 Z1700 65),(R Z5015 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5486 u91 91),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3326,Z6378,Z3326,Z3326⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4342 u91 91),(R Z7524 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨Z1846,(R (R (R Z5128 u20 20) u84 84) u106 106),Z1846,Z1846⟩,⟨Z2660,Z5662,Z2660,Z2660⟩,⟨Z3533,(R Z6562 u28 28),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3611,Z6632,(R u65 Z20 65)⟩,⟨Z1046,Z4408,Z7625,Z1046⟩,⟨Z1866,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1866,Z1866⟩,⟨(R Z2713 u120 120),Z5698,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3784,Z6852,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R (R (R Z4733 u20 20) u76 76) u84 84),Z1182,Z1182⟩,⟨(R u71 Z2010 71),Z5309,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2936 57),Z5864,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4011 u76 76) u106 106),Z7083,(R u65 Z430 65)⟩,⟨Z1557,(R (R Z4863 u76 76) u106 106),Z1557,Z1557⟩,⟨Z2259,(R Z5414 u90 90),Z2259,Z2259⟩,⟨(R u126 Z3195 126),Z6126,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z687,(R Z4195 u91 91),(R Z7252 u28 28),Z687⟩,⟨Z1750,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1750,Z1750⟩,⟨(R u121 Z2544 121),Z5538,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3385,Z6428,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,Z6688,(R u1 Z36 1)⟩,⟨Z1076,Z4490,Z7716,Z1076⟩,⟨Z1903,(R (R Z5183 u20 20) u84 84),Z1903,Z1903⟩,⟨Z2755,Z5737,Z2755,Z2755⟩⟩,⟨⟨Z296,Z3833,Z6888,Z296⟩,⟨(R u57 Z1244 57),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2052,(R Z5340 u90 90),Z2052,Z2052⟩,⟨(R u121 Z2957 121),Z5974,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4067,Z7122,(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1606,(R (R (R Z4905 u20 20) u84 84) u90 90),Z1606,Z1606⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z5439 u91 91),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3229,Z6202,Z3229,Z3229⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z4263 u90 90),Z7279,(R u80 (R Z808 u79 79) 80)⟩,⟨(R Z1813 u107 107),(R (R (R Z5094 u20 20) u84 84) u91 91),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2607,Z5606,Z2607,Z2607⟩,⟨Z3439,Z6486,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3696,(R Z6738 u28 28),(R u65 Z69 65)⟩,⟨Z1115,(R Z4564 u106 106),(R Z7752 u28 28),Z1115⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5212 u91 91) u106 106),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2821 u120 120),(R Z5770 u106 106),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u71 Z329 71),Z3876,Z6909,(R u71 Z329 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z4791 u76 76) u90 90),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u57 Z2089 57),(R (R Z5363 u90 90) u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),Z6010,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z561,(R (R (R Z4127 u20 20) u84 84) u90 90),Z7147,Z561⟩,⟨(R u80 Z1652 80),(R Z4946 u90 90),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u111 Z2430 111),(R Z5462 u91 91),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R u126 Z3293 126),Z6292,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z856 65),(R Z4309 u90 90),(R Z7357 u28 28),(R u65 Z856 65)⟩,⟨Z1829,(R (R Z5114 u20 20) u84 84),Z1829,Z1829⟩,⟨Z2635,Z5643,Z2635,Z2635⟩,⟨Z3501,Z6529,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z163,Z3739,(R Z6796 u28 28),Z163⟩,⟨(R u7 Z1143 7),Z4652,Z7801,(R u7 Z1143 7)⟩,⟨Z1968,Z5267,Z1968,Z1968⟩,⟨(R Z2872 u120 120),Z5824,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z6995 u28 28),(R u71 Z367 71)⟩,⟨Z1484,(R Z4838 u76 76),Z1484,Z1484⟩,⟨(R u43 Z2243 43),(R Z5392 u90 90),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6058,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4159 u20 20) u84 84),Z7210,(R Z647 u79 79)⟩,⟨Z1712,Z5047,Z1712,Z1712⟩,⟨(R u111 (R u80 Z2487 80) 111),(R Z5492 u91 91),(R u111 (R u80 Z2487 80) 111),(R u111 (R u80 Z2487 80) 111)⟩,⟨Z3335,Z6386,Z3335,Z3335⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4364 u91 91),Z7547,(R (R Z916 u84 84) u90 90)⟩,⟨Z1850,(R (R Z5134 u20 20) u84 84),Z1850,Z1850⟩,⟨Z2664,(R Z5667 u106 106),Z2664,Z2664⟩,⟨Z3547,Z6576,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,Z6646,(R u65 Z24 65)⟩,⟨Z1053,Z4428,Z7637,Z1053⟩,⟨Z1870,(R (R Z5168 u20 20) u84 84),Z1870,Z1870⟩,⟨(R (R Z2717 u84 84) u120 120),Z5704,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z268,Z3801,Z6859,Z268⟩,⟨(R Z1203 u20 20),(R Z4743 u76 76),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R (R Z5315 u90 90) u91 91),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u57 Z2945 57),Z5878,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z446,(R Z4022 u76 76),Z7091,Z446⟩,⟨Z1566,(R Z4876 u76 76),Z1566,Z1566⟩,⟨Z2285,(R Z5420 u91 91),Z2285,Z2285⟩,⟨(R u126 Z3200 126),Z6142,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u80 Z693 80),(R Z4215 u106 106),Z7258,(R u80 Z693 80)⟩,⟨(R Z1759 u106 106),(R (R (R Z5080 u20 20) u84 84) u90 90),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u121 Z2551 121),(R Z5549 u106 106),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3412,Z6442,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,Z6710,(R u1 Z40 1)⟩,⟨Z1088,Z4523,(R Z7734 u28 28),Z1088⟩,⟨Z1911,(R (R Z5189 u20 20) u84 84),Z1911,Z1911⟩,⟨Z2764,Z5746,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z306 7),Z3858,Z6892,(R u7 Z306 7)⟩,⟨(R u57 Z1251 57),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2067,(R Z5345 u90 90),Z2067,Z2067⟩,⟨(R u121 Z2961 121),Z5984,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z499,(R Z4083 u106 106),(R Z7129 u28 28),Z499⟩,⟨(R u80 Z1635 80),(R (R Z4913 u20 20) u84 84),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u111 Z2334 111),(R (R Z5444 u91 91) u106 106),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6218,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4272 u90 90),Z7289,(R u1 Z817 1)⟩,⟨(R Z1817 u107 107),(R (R (R Z5098 u20 20) u84 84) u91 91),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2612,(R Z5612 u106 106),Z2612,Z2612⟩,⟨Z3446,(R Z6494 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3712,Z6744,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1123,(R Z4583 u106 106),(R Z7759 u28 28),Z1123⟩,⟨Z1951,(R Z5221 u91 91),Z1951,Z1951⟩,⟨(R u56 Z2828 56),(R Z5777 u106 106),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u7 Z335 7),Z3880,Z6913,(R u7 Z335 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z4795 u76 76) u90 90),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5369 u90 90),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6022,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z606,(R (R Z4135 u20 20) u84 84),Z7158,Z606⟩,⟨(R u1 Z1666 1),(R (R Z4956 u91 91) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 (R (R Z2450 u79 79) u107 107) 111),(R (R Z5468 u91 91) u106 106),(R u111 (R (R Z2450 u79 79) u107 107) 111),(R u111 (R (R Z2450 u79 79) u107 107) 111)⟩,⟨(R u126 Z3306 126),Z6356,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z873,(R Z4319 u91 91),Z7390,Z873⟩,⟨Z1833,(R (R Z5119 u20 20) u84 84),Z1833,Z1833⟩,⟨Z2644,Z5649,Z2644,Z2644⟩,⟨Z3517,(R Z6542 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3759,Z6818,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),Z4668,Z7822,(R u7 Z1149 7)⟩,⟨Z1973,(R Z5275 u106 106),Z1973,Z1973⟩,⟨(R Z2876 u120 120),Z5833,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z387,(R Z3984 u76 76),Z7016,Z387⟩,⟨Z1495,(R Z4845 u76 76),Z1495,Z1495⟩,⟨(R u43 Z2247 43),(R Z5397 u90 90),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3115,Z6074,Z3115,Z3115⟩⟩,⟨⟨Z652,(R (R Z4166 u20 20) u84 84),Z7222,Z652⟩,⟨Z1723,(R (R Z5061 u20 20) u84 84),Z1723,Z1723⟩,⟨(R u80 Z2493 80),(R Z5498 u91 91),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3352,Z6402,Z3352,Z3352⟩⟩,⟨⟨(R Z941 u20 20),Z4379,Z7581,(R Z941 u20 20)⟩,⟨Z1854,(R (R Z5141 u20 20) u84 84),Z1854,Z1854⟩,⟨Z2668,Z5680,Z2668,Z2668⟩,⟨Z3566,Z6596,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,Z6610,(R u1 Z7 1)⟩,⟨(R Z966 u84 84),Z4391,(R Z7592 u28 28),(R Z966 u84 84)⟩,⟨Z1859,(R (R Z5147 u20 20) u84 84),Z1859,Z1859⟩,⟨(R u56 Z2678 56),Z5688,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z194,Z3764,(R Z6840 u28 28),Z194⟩,⟨(R u71 Z1167 71),Z4679,Z7842,(R u71 Z1167 71)⟩,⟨(R u7 Z1981 7),Z5290,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 Z2897 56),Z5848,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3995 u76 76),Z7037,(R u65 Z415 65)⟩,⟨(R u126 Z1535 126),(R Z4852 u76 76),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u43 Z2252 43),(R Z5404 u90 90),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3121,Z6084,Z3121,Z3121⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4174 u20 20) u84 84),(R Z7238 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨Z1732,(R (R Z5067 u20 20) u84 84),Z1732,Z1732⟩,⟨(R u57 Z2512 57),(R Z5508 u91 91),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3372,(R Z6410 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z6656,(R u65 Z29 65)⟩,⟨Z1064,Z4443,(R Z7692 u28 28),Z1064⟩,⟨Z1893,(R (R Z5174 u20 20) u84 84),Z1893,Z1893⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5715 u106 106),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z289,Z3823,Z6869,Z289⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2030,(R (R Z5321 u90 90) u91 91),Z2030,Z2030⟩,⟨(R u121 Z2950 121),Z5930,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z459,(R Z4048 u76 76),Z7105,Z459⟩,⟨Z1588,(R Z4884 u76 76),Z1588,Z1588⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5429 u91 91),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u126 Z3205 126),Z6164,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 Z798 80),Z4232,Z7270,(R u80 Z798 80)⟩,⟨(R Z1764 u106 106),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2582 u54 54),Z5580,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3422,(R Z6454 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3671,Z6720,(R u65 Z62 65)⟩,⟨Z1103,Z4539,(R Z7742 u28 28),Z1103⟩,⟨Z1922,(R (R Z5198 u90 90) u106 106),Z1922,Z1922⟩,⟨Z2771,(R Z5762 u106 106),Z2771,Z2771⟩⟩,⟨⟨(R u71 Z318 71),Z3863,Z6897,(R u71 Z318 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z4774 u76 76) u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2078,(R (R Z5353 u90 90) u106 106),Z2078,Z2078⟩,⟨(R u62 (R u57 Z2970 57) 62),Z5996,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),Z4100,(R Z7135 u28 28),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R u80 Z1642 80),(R (R Z4920 u20 20) u84 84),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u126 Z2382 126),(R Z5450 u91 91),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3246,Z6252,Z3246,Z3246⟩⟩,⟨⟨(R u65 Z843 65),(R Z4283 u90 90),Z7332,(R u65 Z843 65)⟩,⟨Z1822,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1822,Z1822⟩,⟨Z2623,Z5626,Z2623,Z2623⟩,⟨Z3458,Z6509,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3719,Z6759,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1128,Z4628,(R Z7768 u28 28),Z1128⟩,⟨Z1957,(R Z5248 u106 106),Z1957,Z1957⟩,⟨Z2851,(R Z5785 u106 106),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z344 7),Z3885,Z6931,(R u7 Z344 7)⟩,⟨Z1464,(R (R Z4805 u76 76) u91 91),Z1464,Z1464⟩,⟨(R Z2161 u46 46),(R (R Z5376 u90 90) u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3045 121),Z6032,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z623,(R (R Z4142 u20 20) u84 84),Z7181,Z623⟩,⟨(R u65 Z1694 65),Z4996,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5482 u91 91),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3321,Z6370,Z3321,Z3321⟩⟩,⟨⟨Z897,(R Z4338 u91 91),Z7515,Z897⟩,⟨Z1838,(R (R Z5125 u20 20) u84 84),Z1838,Z1838⟩,⟨Z2651,Z5658,Z2651,Z2651⟩,⟨Z3528,(R Z6550 u28 28),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3594,Z6626,(R u1 Z17 1)⟩,⟨Z1023,Z4400,Z7613,Z1023⟩,⟨Z1863,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1863,Z1863⟩,⟨Z2695,Z5693,Z2695,Z2695⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3780,(R Z6846 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),Z4696,Z7851,(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),Z5297,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z5858,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4002 u76 76),Z7049,(R u65 Z424 65)⟩,⟨(R u126 Z1546 126),(R (R Z4860 u76 76) u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2256,(R Z5410 u90 90),Z2256,Z2256⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6118,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z4184 u20 20) u84 84),(R Z7248 u28 28),(R u80 Z681 80)⟩,⟨Z1738,(R (R Z5072 u20 20) u84 84),Z1738,Z1738⟩,⟨(R u121 Z2538 121),Z5527,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3380,Z6422,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,Z6672,(R u65 Z33 65)⟩,⟨Z1073,Z4467,Z7698,Z1073⟩,⟨Z1899,(R (R Z5179 u20 20) u84 84),Z1899,Z1899⟩,⟨Z2746,Z5730,Z2746,Z2746⟩⟩,⟨⟨Z293,Z3829,Z6884,Z293⟩,⟨Z1235,(R (R (R Z4756 u20 20) u76 76) u84 84),Z1235,Z1235⟩,⟨(R u56 Z2042 56),(R (R Z5326 u90 90) u91 91),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2954 121),Z5960,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4059 u90 90),(R Z7118 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1603 u79 79),(R Z4893 u76 76),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z5435 u91 91),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨(R u126 Z3209 126),Z6188,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R (R Z4255 u90 90) u91 91),Z7276,(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1792,(R (R (R Z5090 u20 20) u84 84) u91 91),Z1792,Z1792⟩,⟨Z2596,(R Z5588 u106 106),Z2596,Z2596⟩,⟨Z3428,Z6468,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,Z6726,(R u65 Z66 65)⟩,⟨Z1112,(R Z4559 u106 106),(R Z7747 u28 28),Z1112⟩,⟨Z1928,(R Z5204 u90 90),Z1928,Z1928⟩,⟨(R u126 Z2815 126),(R Z5767 u106 106),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z325 71),Z3873,Z6905,(R u71 Z325 71)⟩,⟨Z1358,(R (R (R Z4784 u76 76) u90 90) u91 91),Z1358,Z1358⟩,⟨(R Z2082 u120 120),(R Z5359 u90 90),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6004,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z548,(R (R Z4123 u20 20) u84 84),Z7140,Z548⟩,⟨(R u80 Z1649 80),(R (R Z4937 u90 90) u91 91),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u126 Z2394 126),(R Z5457 u91 91),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u111 Z3257 111),Z6269,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4300 u90 90),Z7342,(R u65 Z851 65)⟩,⟨Z1826,(R (R Z5110 u20 20) u84 84),Z1826,Z1826⟩,⟨Z2631,Z5631,Z2631,Z2631⟩,⟨Z3495,Z6516,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z156,Z3735,Z6775,Z156⟩,⟨(R u7 Z1137 7),Z4644,Z7796,(R u7 Z1137 7)⟩,⟨Z1962,(R Z5258 u106 106),Z1962,Z1962⟩,⟨Z2865,Z5819,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z364 71),(R Z3975 u76 76),(R Z6982 u28 28),(R u71 Z364 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z4812 u76 76) u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R u43 Z2212 43) u47 47),(R (R Z5381 u90 90) u106 106),(R (R u43 Z2212 43) u47 47),(R (R u43 Z2212 43) u47 47)⟩,⟨Z3071,Z6048,Z3071,Z3071⟩⟩,⟨⟨Z635,(R (R (R Z4150 u20 20) u84 84) u106 106),Z7204,Z635⟩,⟨(R u65 Z1701 65),(R Z5016 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u111 Z2482 111),(R Z5487 u91 91),(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3327,Z6380,Z3327,Z3327⟩⟩,⟨⟨(R Z913 u84 84),(R Z4343 u91 91),(R Z7527 u28 28),(R Z913 u84 84)⟩,⟨Z1847,(R (R Z5131 u20 20) u84 84),Z1847,Z1847⟩,⟨Z2661,(R Z5664 u106 106),Z2661,Z2661⟩,⟨Z3534,(R Z6566 u28 28),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z6634,(R u65 Z21 65)⟩,⟨Z1047,Z4416,Z7626,Z1047⟩,⟨Z1867,(R (R Z5165 u20 20) u84 84),Z1867,Z1867⟩,⟨(R (R Z2714 u84 84) u120 120),Z5700,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3789,Z6856,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u56 Z1191 56),(R Z4734 u76 76),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5312,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u57 Z2939 57),Z5865,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4012 u76 76) u106 106),Z7084,(R u65 Z431 65)⟩,⟨Z1560,(R (R Z4864 u76 76) u106 106),Z1560,Z1560⟩,⟨Z2260,(R Z5417 u90 90),Z2260,Z2260⟩,⟨(R u126 Z3197 126),(R Z6130 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 Z689 80),Z4199,(R Z7253 u28 28),(R u80 Z689 80)⟩,⟨Z1751,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1751,Z1751⟩,⟨(R u121 Z2547 121),Z5540,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3386,Z6430,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,Z6694,(R u1 Z37 1)⟩,⟨Z1077,Z4494,Z7726,Z1077⟩,⟨Z1905,(R (R Z5185 u20 20) u84 84),Z1905,Z1905⟩,⟨Z2757,Z5739,Z2757,Z2757⟩⟩,⟨⟨Z297,Z3835,Z6889,Z297⟩,⟨(R u57 Z1245 57),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2057,(R Z5341 u90 90),Z2057,Z2057⟩,⟨(R u121 Z2958 121),Z5976,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4071,Z7123,(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z4909 u20 20) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u111 Z2322 111),(R Z5441 u91 91),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6208,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R Z4266 u90 90),Z7283,(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨Z1814,(R (R (R Z5095 u20 20) u84 84) u91 91),Z1814,Z1814⟩,⟨Z2608,Z5607,Z2608,Z2608⟩,⟨Z3441,Z6488,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,Z6739,(R u65 Z70 65)⟩,⟨Z1118,(R Z4567 u106 106),(R Z7753 u28 28),Z1118⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5214 u91 91),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2825,(R Z5772 u106 106),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),Z3877,Z6910,(R u71 Z332 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z4792 u76 76) u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z5365 u90 90),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6012,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z4128 u20 20) u84 84) u90 90),Z7148,(R (R Z569 u16 16) u28 28)⟩,⟨Z1654,(R Z4947 u90 90),Z1654,Z1654⟩,⟨(R u111 Z2435 111),(R Z5463 u91 91),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R u126 Z3294 126),Z6350,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z859,(R Z4311 u90 90),(R Z7358 u28 28),Z859⟩,⟨Z1830,(R (R Z5115 u20 20) u84 84),Z1830,Z1830⟩,⟨Z2640,Z5645,Z2640,Z2640⟩,⟨Z3503,Z6530,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3741,Z6799,(R Z164 u20 20)⟩,⟨(R u7 Z1145 7),Z4654,Z7808,(R u7 Z1145 7)⟩,⟨Z1969,(R Z5269 u106 106),Z1969,Z1969⟩,⟨(R Z2873 u120 120),Z5828,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z6996 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1485,(R (R Z4839 u76 76) u106 106),Z1485,Z1485⟩,⟨(R u43 Z2244 43),(R Z5393 u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6060,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z649 u79 79),(R (R Z4160 u20 20) u84 84),Z7211,(R Z649 u79 79)⟩,⟨Z1713,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1713,Z1713⟩,⟨(R u111 Z2488 111),(R Z5493 u91 91),(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3337,Z6394,Z3337,Z3337⟩⟩,⟨⟨Z917,(R Z4368 u91 91),Z7548,Z917⟩,⟨Z1851,(R (R Z5136 u20 20) u84 84),Z1851,Z1851⟩,⟨Z2665,(R Z5668 u106 106),Z2665,Z2665⟩,⟨Z3550,Z6580,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,Z6650,(R u65 Z25 65)⟩,⟨Z1054,(R Z4431 u106 106),(R Z7650 u28 28),Z1054⟩,⟨Z1871,(R (R Z5170 u20 20) u84 84),Z1871,Z1871⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z5709 u106 106),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z269,Z3803,Z6861,Z269⟩,⟨Z1210,(R Z4745 u76 76),Z1210,Z1210⟩,⟨(R u71 Z2019 71),(R (R Z5316 u90 90) u91 91),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),Z5898,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z450,(R Z4023 u76 76),Z7093,Z450⟩,⟨Z1572,(R Z4877 u76 76),Z1572,Z1572⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R Z5421 u91 91) u106 106),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3201 126),Z6148,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z703,(R Z4216 u106 106),Z7261,Z703⟩,⟨(R Z1760 u106 106),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2556,Z5561,Z2556,Z2556⟩,⟨Z3413,Z6446,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,Z6712,(R u1 Z41 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4527,(R Z7737 u28 28),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1914,(R (R Z5192 u20 20) u84 84),Z1914,Z1914⟩,⟨Z2766,Z5748,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z314 7),Z3859,Z6893,(R u7 Z314 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2069,(R Z5348 u90 90),Z2069,Z2069⟩,⟨(R u121 Z2962 121),Z5986,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u43 Z500 43),(R Z4084 u106 106),(R Z7130 u28 28),(R u43 Z500 43)⟩,⟨Z1637,(R (R Z4914 u20 20) u84 84),Z1637,Z1637⟩,⟨(R u111 Z2336 111),(R Z5446 u91 91),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3242,Z6220,Z3242,Z3242⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4274 u90 90) u106 106),Z7292,(R u1 Z823 1)⟩,⟨Z1818,(R (R (R Z5100 u20 20) u84 84) u91 91),Z1818,Z1818⟩,⟨Z2613,(R Z5613 u106 106),Z2613,Z2613⟩,⟨Z3451,Z6500,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3713,Z6746,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1124,(R Z4584 u106 106),(R Z7761 u28 28),Z1124⟩,⟨Z1953,Z5236,Z1953,Z1953⟩,⟨(R u56 Z2830 56),(R Z5778 u106 106),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z337 7),Z3881,Z6919,(R u7 Z337 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z4797 u76 76) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2145,(R Z5371 u90 90),Z2145,Z2145⟩,⟨(R u57 Z3031 57),Z6024,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z609,(R (R Z4136 u20 20) u84 84),Z7162,Z609⟩,⟨(R u1 Z1672 1),(R Z4961 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u111 (R Z2451 u79 79) 111),(R (R Z5469 u91 91) u106 106),(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,⟨(R Z3315 u120 120),Z6358,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z882,(R Z4322 u91 91),Z7391,Z882⟩,⟨Z1834,(R (R Z5120 u20 20) u84 84),Z1834,Z1834⟩,⟨Z2645,Z5652,Z2645,Z2645⟩,⟨Z3519,(R Z6544 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3760,Z6822,(R Z189 u76 76)⟩,⟨(R u71 Z1158 71),Z4670,Z7823,(R u71 Z1158 71)⟩,⟨Z1974,(R Z5276 u106 106),Z1974,Z1974⟩,⟨Z2877,Z5834,Z2877,Z2877⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3986 u76 76) u90 90),Z7017,(R u1 Z389 1)⟩,⟨Z1496,(R Z4847 u76 76),Z1496,Z1496⟩,⟨(R u43 Z2248 43),(R Z5398 u90 90),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3117,Z6076,Z3117,Z3117⟩⟩,⟨⟨Z657,(R (R Z4168 u20 20) u84 84),Z7225,Z657⟩,⟨Z1724,(R (R Z5062 u20 20) u84 84),Z1724,Z1724⟩,⟨(R u80 Z2498 80),(R Z5499 u91 91),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3353,Z6404,Z3353,Z3353⟩⟩,⟨⟨(R Z942 u20 20),Z4380,(R Z7588 u28 28),(R Z942 u20 20)⟩,⟨Z1855,(R (R Z5142 u20 20) u84 84),Z1855,Z1855⟩,⟨Z2669,Z5683,Z2669,Z2669⟩,⟨Z3568,Z6598,Z3568,Z3568⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38841 ok38841)
