import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s37294 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9059926027) (lf 7305658340891777351716) (lf 90117)) (node (lf 87045020344130017658339344) (lf 9371927857734559154200) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98530627489893313900199942) (lf 9371954901322555981888) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 111830139851395718072385586) (lf 972865489837752332) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 79791760605869319544422404) (lf 9060401192) (lf 999900284157935664) (lf 79791760605869319544422404)) (node (lf 1433771) (lf 126450682986524) (lf 1433771) (lf 1433771)) (node (lf 14966972615) (lf 1144040757645852758) (lf 14966972615) (lf 14966972615)) (node (lf 17249067201) (lf 6125039689778361270292) (lf 17249067201) (lf 17249067201))) (node (node (lf 14027071633) (lf 9060401224) (lf 1044953874094161990) (lf 14027071633)) (node (lf 12416606375) (lf 139646433132584) (lf 12416606375) (lf 12416606375)) (node (lf 69825498701911) (lf 6493929528659879837704) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227941) (lf 828747003898052630) (lf 3227941) (lf 3227941))) (node (node (lf 101715631349897) (lf 83566373699608) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819325103) (lf 1144050653250650164) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118569510) (lf 1071957875511640072) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3424597) (lf 828753601236353050) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204359) (lf 83571943997464) (lf 118761215787044) (lf 1204359)) (node (lf 1008911880453030032) (lf 139646432772124) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1477237857281671176) (lf 123151745466440) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16712130791) (lf 7305703363693911605260) (lf 16712130791) (lf 16712130791))) (node (node (lf 1155085) (lf 112155286732811) (lf 999917876343980080) (lf 1155085)) (node (lf 96768433094796) (lf 1144040757645852700) (lf 96768433094796) (lf 96768433094796)) (node (lf 14698569875) (lf 765696607303057434) (lf 14698569875) (lf 14698569875)) (node (lf 3383707) (lf 6494001592850987663380) (lf 3383707) (lf 3383707))) (node (node (lf 14161240211) (lf 119852807913483) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974287270054) (lf 1008908577555300404) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9371954918371161129118) (lf 6272613635771236352008) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375413) (lf 972867689532129302) (lf 3375413) (lf 3375413))) (node (node (lf 85232590957989897410068490) (lf 83568521281560) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389105) (lf 918836584202731578) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047274537) (lf 999913475613114376) (lf 7047274537) (lf 7047274537)) (node (lf 3375457) (lf 8560181047596826542106) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483134469) (lf 9060122652) (lf 999900283486847014) (lf 2483134469)) (node (lf 29139809902627) (lf 102260353220636) (lf 29139809902627) (lf 29139809902627)) (node (lf 1495254455082893380) (lf 1117004865827668044) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1153058410315186392) (lf 936857583540027404) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 647215) (lf 139647305891892) (lf 118760544862278) (lf 647215)) (node (lf 11879702695) (lf 102260219002920) (lf 11879702695) (lf 11879702695)) (node (lf 16644776088) (lf 122060287156318) (lf 16644776088) (lf 16644776088)) (node (lf 3293455) (lf 8560081965106489327636) (lf 3293455) (lf 3293455))) (node (node (lf 10000416900) (lf 139647037456470) (lf 10000416900) (lf 10000416900)) (node (lf 105016045559979) (lf 119852807815220) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025113761) (lf 936838891573641224) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309887) (lf 114361558548502) (lf 3309887) (lf 3309887))) (node (node (lf 1279039888305586188) (lf 9371783742546483036184) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 9445602263833815416992) (lf 9150566947541339553850) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8523735143) (lf 7305577262904345001996) (lf 8523735143) (lf 8523735143)) (node (lf 3482023) (lf 7231916398394055458848) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 119856096296988) (lf 999917875672891430) (lf 188423)) (node (lf 26940786663461) (lf 5771952156) (lf 26940786663461) (lf 26940786663461)) (node (lf 990904631520952460) (lf 1035947767908483156) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 14093884496544902529086) (lf 7305586274501646270484) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7600842271574581133446) (lf 1144016568389681163) (lf 972886383914434622) (lf 7600842271574581133446)) (node (lf 12953460881) (lf 5771952168) (lf 12953460881) (lf 12953460881)) (node (lf 122610245066907) (lf 5903624711100845686792) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 936857584076898324) (lf 3195163) (lf 3195163))) (node (node (lf 18143619768329) (lf 1144040757645852683) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 136347495596084) (lf 1564735) (lf 1564735)) (node (lf 6913024035) (lf 828759097586614280) (lf 6913024035) (lf 6913024035)) (node (lf 3260743) (lf 118761215672342) (lf 3260743) (lf 3260743))) (node (node (lf 10671579287) (lf 918817892505059352) (lf 10671579287) (lf 10671579287)) (node (lf 46734143692867) (lf 8043699256020504772672) (lf 46734143692867) (lf 46734143692867)) (node (lf 202317522370664) (lf 6051225687487578062860) (lf 202317522370664) (lf 202317522370664)) (node (lf 3219847) (lf 936856485370560544) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 9060401163) (lf 828759099465662500) (lf 155659)) (node (lf 106113677910169) (lf 9371981900930087698456) (lf 106113677910169) (lf 106113677910169)) (node (lf 98531217821735768159698950) (lf 981896874993221704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16510501042) (lf 936838891842076684) (lf 16510501042) (lf 16510501042))) (node (node (lf 79174032212100) (lf 126452897726504) (lf 972881984928333872) (lf 79174032212100)) (node (lf 12550758563) (lf 123151745466396) (lf 12550758563) (lf 12550758563)) (node (lf 123709085556881) (lf 9150621008329054142554) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162371) (lf 7231844334202947633172) (lf 3162371) (lf 3162371))) (node (node (lf 1543675923) (lf 126450682888203) (lf 122060287901790) (lf 1543675923)) (node (lf 16577454265) (lf 1035947767908483112) (lf 16577454265) (lf 16577454265)) (node (lf 69825364418639) (lf 7453160220494521352200) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260711) (lf 6051252714582900473878) (lf 3260711) (lf 3260711))) (node (node (lf 6789122479188201341064) (lf 918817891967893528) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 140200551866527) (lf 8043645209526441345082) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108608413863) (lf 8560145008904202862600) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359063) (lf 7305703371390492999706) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335435) (lf 83568521052171) (lf 828755801064947750) (lf 1335435)) (node (lf 3422855203) (lf 112155286732828) (lf 3422855203) (lf 3422855203)) (node (lf 12175256455500821782538) (lf 1008926169741606984) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2023655) (lf 855785093665898508) (lf 2023655) (lf 2023655))) (node (node (lf 9887797105876965343236) (lf 5771788299) (lf 891817192172601406) (lf 9887797105876965343236)) (node (lf 1433647) (lf 4832264232) (lf 1433647) (lf 1433647)) (node (lf 12544308434414017740820) (lf 114359947665440) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260681) (lf 936839991890591764) (lf 3260681) (lf 3260681))) (node (node (lf 46732801122323) (lf 126450682986507) (lf 46732801122323) (lf 46732801122323)) (node (lf 1107989973884518550) (lf 105557948629044) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 23623114846) (lf 7231844327605877866504) (lf 23623114846) (lf 23623114846)) (node (lf 3506485) (lf 936839992024809494) (lf 3506485) (lf 3506485))) (node (node (lf 981871590588432522) (lf 1035911484024455192) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115557171377) (lf 102260353433658) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121032745) (lf 1044953869933412360) (lf 8121032745) (lf 8121032745)) (node (lf 3490145) (lf 6493992592248802672672) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9463472261) (lf 102263909990428) (lf 936856485773213734) (lf 9463472261)) (node (lf 1351843) (lf 1144016568389681180) (lf 1351843) (lf 1351843)) (node (lf 114912724082885) (lf 1144026463994560588) (lf 114912724082885) (lf 114912724082885)) (node (lf 1040507) (lf 118761215590412) (lf 1040507) (lf 1040507))) (node (node (lf 1302673) (lf 102263910105146) (lf 114362766786634) (lf 1302673)) (node (lf 12819226795) (lf 1035930175722176552) (lf 12819226795) (lf 12819226795)) (node (lf 52232909905995) (lf 5903588682303826657288) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162391) (lf 909828289731313684) (lf 3162391) (lf 3162391))) (node (node (lf 47830836387863) (lf 1117012562409111563) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916399583387) (lf 139646433034292) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890896033) (lf 828753600028393480) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440961) (lf 1071957876451164182) (lf 3440961) (lf 3440961))) (node (node (lf 4228128799) (lf 8043645190834743672856) (lf 4228128799) (lf 4228128799)) (node (lf 6644342851) (lf 9371954898024021098554) (lf 6644342851) (lf 6644342851)) (node (lf 69826438291535) (lf 8191020978444014092300) (lf 69826438291535) (lf 69826438291535)) (node (lf 3391859) (lf 8560081971703559094304) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1237127) (lf 126450682527755) (lf 7305703380186586021930) (lf 1237127)) (node (lf 57727649128487) (lf 136347495497756) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989323) (lf 1117015860944044116) (lf 6375989323) (lf 6375989323)) (node (lf 141304358887647) (lf 8559964871516177481748) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3288473613) (lf 105558753935371) (lf 972886384317087812) (lf 3288473613)) (node (lf 3557187619) (lf 139646433034280) (lf 3557187619) (lf 3557187619)) (node (lf 999920078253867162) (lf 828743704423596040) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326235) (lf 936859783100186644) (lf 3326235) (lf 3326235))) (node (node (lf 1261025489527685128) (lf 83566373601304) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 69823350956063) (lf 126450683002932) (lf 69823350956063) (lf 69823350956063)) (node (lf 1900708) (lf 7453277314084833198088) (lf 1900708) (lf 1900708)) (node (lf 3457353) (lf 1044953870872936470) (lf 3457353) (lf 3457353))) (node (node (lf 14966579351) (lf 9371864807339775852568) (lf 14966579351) (lf 14966579351)) (node (lf 11953832472922519257092) (lf 981890277923520576) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 958547) (lf 7231817308207136849932) (lf 958547) (lf 958547)) (node (lf 3441021) (lf 972886381901168672) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548883) (lf 83571943735320) (lf 972874287541518372) (lf 548883)) (node (lf 123705863905425) (lf 105557411561500) (lf 123705863905425) (lf 123705863905425)) (node (lf 126457663250566) (lf 1144026463994478664) (lf 126457663250566) (lf 126457663250566)) (node (lf 2023543) (lf 7305658327697637818380) (lf 2023543) (lf 2023543))) (node (node (lf 106507) (lf 139647305891880) (lf 936857585955946544) (lf 106507)) (node (lf 12684976293) (lf 1008926169741606940) (lf 12684976293) (lf 12684976293)) (node (lf 1008921229322190992) (lf 9371981940512506298464) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3252619) (lf 8191075026037589147668) (lf 3252619) (lf 3252619))) (node (node (lf 10134659219) (lf 139647037456456) (lf 1071984268622545000) (lf 10134659219)) (node (lf 12819259559) (lf 1144037459110920232) (lf 12819259559) (lf 12819259559)) (node (lf 123710025195727) (lf 8559964864919107715080) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424553) (lf 7010483406417541988374) (lf 3424553) (lf 3424553))) (node (node (lf 7969822190145161576584) (lf 1008889885857480728) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1581121) (lf 918836583665827898) (lf 1581121) (lf 1581121)) (node (lf 1108016365787996326) (lf 8191237149027105013768) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3359067) (lf 114361558581274) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597603) (lf 981868290979348504) (lf 972874287675736102) (lf 1597603)) (node (lf 6644097059) (lf 123151745187868) (lf 6644097059) (lf 6644097059)) (node (lf 120410282221763) (lf 1035951066443415624) (lf 120410282221763) (lf 120410282221763)) (node (lf 206716307161204) (lf 118759604977676) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 918813498284261508) (lf 123154631229492) (lf 909834889216999492) (lf 918813498284261508)) (node (lf 7449485359) (lf 119852807651368) (lf 7449485359) (lf 7449485359)) (node (lf 65426780905495) (lf 14497022075) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244301) (lf 8191120062033862934548) (lf 3244301) (lf 3244301))) (node (node (lf 46732801187861) (lf 139646433132555) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184537) (lf 981890277923356724) (lf 136902151184537) (lf 136902151184537)) (node (lf 23623114784) (lf 972865489569316872) (lf 23623114784) (lf 23623114784)) (node (lf 3440955) (lf 936845489583030294) (lf 3440955) (lf 3440955))) (node (node (lf 18143888236565) (lf 837753098406936600) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695665) (lf 1116994970223018042) (lf 141300197695665) (lf 141300197695665)) (node (lf 16644907238) (lf 5903624713299868942348) (lf 16644907238) (lf 16644907238)) (node (lf 3359079) (lf 828753601639006240) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10000375941) (lf 112159246352412) (lf 972886382303821862) (lf 10000375941)) (node (lf 10846892702916925472774) (lf 105558888153116) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 112713566560397) (lf 9150621000632472748108) (lf 112713566560397) (lf 112713566560397)) (node (lf 208915397509228) (lf 999917873928060940) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1433739) (lf 102263641784378) (lf 122059750834270) (lf 1433739)) (node (lf 16040583343) (lf 918839882200645672) (lf 16040583343) (lf 16040583343)) (node (lf 12765696389844702937114) (lf 828739306377019400) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293463) (lf 1044936278552674324) (lf 3293463) (lf 3293463))) (node (node (lf 10256777031044682629126) (lf 1035951066443415563) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855787295844221098) (lf 1008918473160097844) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 141302345375905) (lf 7453232278088559411208) (lf 141302345375905) (lf 141302345375905)) (node (lf 3547567) (lf 936856484699471894) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 918817891968155672) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 105558754000960) (lf 13624713411) (lf 13624713411)) (node (lf 17114718415) (lf 6124994649384040972300) (lf 17114718415) (lf 17114718415)) (node (lf 3375481) (lf 114361558630432) (lf 3375481) (lf 3375481)))) (node (node (node (lf 22541666164741) (lf 139647037456412) (lf 1044936280029069354) (lf 22541666164741)) (node (lf 57727112224777) (lf 981896874993221660) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449862223) (lf 1144050653250650196) (lf 7449862223) (lf 7449862223)) (node (lf 140203773386943) (lf 7010456383720266088468) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 9731940489) (lf 105562445103168) (lf 999913479639646276) (lf 9731940489)) (node (lf 1466515) (lf 1035940071326973992) (lf 1466515) (lf 1466515)) (node (lf 15101305051) (lf 7453151213295266594824) (lf 15101305051) (lf 15101305051)) (node (lf 3473693) (lf 999913476418420756) (lf 3473693) (lf 3473693))) (node (node (lf 119307817394327) (lf 918817891967795224) (lf 119307817394327) (lf 119307817394327)) (node (lf 11732696719620923834398) (lf 1035947767908483124) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1892455) (lf 855785093397463048) (lf 1892455) (lf 1892455)) (node (lf 3260747) (lf 6125039693076896153626) (lf 3260747) (lf 3260747))) (node (node (lf 53328528793629) (lf 1035911484024717336) (lf 53328528793629) (lf 53328528793629)) (node (lf 1630279) (lf 1144019866924777536) (lf 1630279) (lf 1630279)) (node (lf 974931) (lf 6051252709085342334988) (lf 974931) (lf 974931)) (node (lf 3359103) (lf 118761215754272) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138821) (lf 837753102634795032) (lf 118759605174308) (lf 1138821)) (node (lf 1008894837821472912) (lf 119852807553052) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57729259986953) (lf 126450682986568) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523800679) (lf 8560036924712169029644) (lf 8523800679) (lf 8523800679))) (node (node (lf 1155211) (lf 105562444922932) (lf 936859784979234864) (lf 1155211)) (node (lf 11879620749) (lf 1035951066443415580) (lf 11879620749) (lf 11879620749)) (node (lf 5839167571) (lf 891789700288266252) (lf 5839167571) (lf 5839167571)) (node (lf 3326211) (lf 828752501322055700) (lf 3326211) (lf 3326211))) (node (node (lf 10403111059) (lf 1035940071326973963) (lf 10403111059) (lf 10403111059)) (node (lf 16577454247) (lf 918836583665713204) (lf 16577454247) (lf 16577454247)) (node (lf 140202833862815) (lf 936833394015420424) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244331) (lf 972865490508840982) (lf 3244331) (lf 3244331))) (node (node (lf 50031738740763) (lf 837753097467363352) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926222913568) (lf 1008908577555415098) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108016365720617126) (lf 8560181037701221892104) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490139) (lf 936856484967907354) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409359877) (lf 1116976278524854283) (lf 891813892429758502) (lf 1409359877)) (node (lf 11476983971) (lf 864793387331960860) (lf 11476983971) (lf 11476983971)) (node (lf 14698504387) (lf 1144050653250650184) (lf 14698504387) (lf 14698504387)) (node (lf 141303956185305) (lf 936853185493450764) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 647185) (lf 136347495333899) (lf 1044942878038360132) (lf 647185)) (node (lf 4228243495) (lf 139646432870440) (lf 4228243495) (lf 4228243495)) (node (lf 136904298930329) (lf 114362766237770) (lf 136904298930329) (lf 136904298930329)) (node (lf 3162383) (lf 7305703368091958116372) (lf 3162383) (lf 3162383))) (node (node (lf 83572884127876) (lf 126450683002891) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104751532957909034) (lf 1144019866924613684) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025179345) (lf 6493992579054663139336) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162431) (lf 8781442895090918227990) (lf 3162431) (lf 3162431))) (node (node (lf 10477894764999764770828) (lf 8043618169236979400728) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9445602264933595545776) (lf 1035930175722405946) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15973564586) (lf 6493920523659648335884) (lf 15973564586) (lf 15973564586)) (node (lf 3375473) (lf 8191102054232423186464) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221666949) (lf 9060401180) (lf 118761215803430) (lf 13221666949)) (node (lf 11745419427) (lf 1116998268757737500) (lf 11745419427) (lf 11745419427)) (node (lf 121509793800333) (lf 126450683002964) (lf 121509793800333) (lf 121509793800333)) (node (lf 17181671612) (lf 6124994653782087483412) (lf 17181671612) (lf 17181671612))) (node (node (lf 1695879) (lf 1035930175722176523) (lf 130856380727406) (lf 1695879)) (node (lf 4362477609) (lf 1035933474257109032) (lf 4362477609) (lf 4362477609)) (node (lf 122610379350171) (lf 8190984947447971807240) (lf 122610379350171) (lf 122610379350171)) (node (lf 3473689) (lf 936856484565254164) (lf 3473689) (lf 3473689))) (node (node (lf 711652314142883974) (lf 1144037459983581280) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 855786745484361882) (lf 5772050484) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9445746397716005126304) (lf 6494019600652427411464) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3227973) (lf 972886381230080022) (lf 3227973) (lf 3227973))) (node (node (lf 10805829787) (lf 1008889885857742872) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 1035933474257174592) (lf 14161633475) (lf 14161633475)) (node (lf 1144045712428351662) (lf 7453160222693544607756) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3473785) (lf 7305766425083811184672) (lf 3473785) (lf 3473785)))) (node (node (node (lf 40134926082057) (lf 102258474024971) (lf 882806693846089776) (lf 40134926082057)) (node (lf 10920940892388331913224) (lf 1144026463994478620) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 16040730831) (lf 1144034160575987798) (lf 16040730831) (lf 16040730831)) (node (lf 1153061708313116862) (lf 972862191839690772) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 10805715081) (lf 1116998269764829248) (lf 118761216065606) (lf 10805715081)) (node (lf 1387172460461703188) (lf 119852807913512) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1826911) (lf 8559955857719852957704) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 1044953870738718740) (lf 3211553) (lf 3211553))) (node (node (lf 119307817394325) (lf 1008889885857382424) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953575583) (lf 1117015860944044084) (lf 12953575583) (lf 12953575583)) (node (lf 56631493189671) (lf 114361558433800) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457357) (lf 7305631313796454940698) (lf 3457357) (lf 3457357))) (node (node (lf 53328528777233) (lf 1116976278525362200) (lf 53328528777233) (lf 53328528777233)) (node (lf 56630151028807) (lf 9150566950839874437184) (lf 56630151028807) (lf 56630151028807)) (node (lf 1007667) (lf 7010483400919983849484) (lf 1007667) (lf 1007667)) (node (lf 3473791) (lf 1044953871544025120) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 155653) (lf 9060024331) (lf 936839992964333604) (lf 155653)) (node (lf 87046200935750735069642768) (lf 8486511163792654336024) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217785703672605851654) (lf 9150620994035402981440) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023635) (lf 8191075021639542636556) (lf 2023635) (lf 2023635))) (node (node (lf 79791760605869320014209030) (lf 119856096297000) (lf 1044936280431722544) (lf 79791760605869320014209030)) (node (lf 12550758563) (lf 136347495596060) (lf 12550758563) (lf 12550758563)) (node (lf 16040714439) (lf 1144050653250650198) (lf 16040714439) (lf 16040714439)) (node (lf 17249018081) (lf 6493974571253223391252) (lf 17249018081) (lf 17249018081))) (node (node (lf 14027202705) (lf 9328836680) (lf 118761216098378) (lf 14027202705)) (node (lf 12416606359) (lf 119852807929896) (lf 12416606359) (lf 12416606359)) (node (lf 52232909938767) (lf 828744803935240200) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162407) (lf 7231817313704694988822) (lf 3162407) (lf 3162407))) (node (node (lf 119307817394313) (lf 837753097467265048) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819325087) (lf 864793387868880954) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777095) (lf 7453340364479616499720) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473749) (lf 7305658335394219212826) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335431) (lf 83567715745803) (lf 1044949473765949476) (lf 1335431)) (node (lf 1335331) (lf 102258474123292) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 126450683002952) (lf 1663051) (lf 1663051)) (node (lf 2040055) (lf 972874285930905612) (lf 2040055) (lf 2040055))) (node (node (lf 42333143965709) (lf 9060384820) (lf 1044953872617766960) (lf 42333143965709)) (node (lf 103365905563788) (lf 1144050653250650140) (lf 103365905563788) (lf 103365905563788)) (node (lf 119860928987282) (lf 909811794976522266) (lf 119860928987282) (lf 119860928987282)) (node (lf 3178761) (lf 828753600833699860) (lf 3178761) (lf 3178761))) (node (node (lf 7748434236364146507923) (lf 119856096297044) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974287270038) (lf 1035930175722176564) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1144037465621381278) (lf 6493974564656153624584) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3391797) (lf 8191093041535610290198) (lf 3391797) (lf 3391797))) (node (node (lf 120407194820755) (lf 83568655499288) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691389089) (lf 918836584336949306) (lf 106115691389089) (lf 106115691389089)) (node (lf 66527500754985) (lf 1044949471886901256) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408225) (lf 118761215705114) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630618117) (lf 3489890315) (lf 1044936279760633894) (lf 4630618117)) (node (lf 29139809902597) (lf 981886979388424220) (lf 29139809902597) (lf 29139809902597)) (node (lf 1495237412451287052) (lf 1144026463994544204) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1153058410315186360) (lf 972886380558991372) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 81605370723245044590002182) (lf 864793387331960843) (lf 999907981276201030) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 102260353220648) (lf 12819243183) (lf 12819243183)) (node (lf 136354476007576) (lf 5460866824533992112136) (lf 136354476007576) (lf 136354476007576)) (node (lf 3326223) (lf 855785094202769428) (lf 3326223) (lf 3326223))) (node (node (lf 10201768068) (lf 139646433148939) (lf 10201768068) (lf 10201768068)) (node (lf 105016045559963) (lf 123151745351732) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345490593) (lf 972867688592605192) (lf 141302345490593) (lf 141302345490593)) (node (lf 3350935) (lf 118759605059606) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 864774696171208728) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 9371927876426256826426) (lf 1597507) (lf 1597507)) (node (lf 7449927727) (lf 7453151215494289850380) (lf 7449927727) (lf 7449927727)) (node (lf 3506545) (lf 7305703374689027883040) (lf 3506545) (lf 3506545)))) (node (node (node (lf 319495) (lf 123151744991239) (lf 1044953871946678310) (lf 319495)) (node (lf 22542605918217) (lf 119852807815196) (lf 22542605918217) (lf 22542605918217)) (node (lf 990906280989720716) (lf 1117012562409111636) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 14093884496544902398014) (lf 936831195797438484) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1187857) (lf 105562176553024) (lf 118761216000062) (lf 1187857)) (node (lf 105564995960976) (lf 119852807815208) (lf 105564995960976) (lf 105564995960976)) (node (lf 122610245001371) (lf 6051198663690790535176) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 972886381095862292) (lf 3244315) (lf 3244315))) (node (node (lf 18143619751945) (lf 1144050653854679160) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356244527) (lf 139646433132596) (lf 35738356244527) (lf 35738356244527)) (node (lf 1594330349826490402) (lf 7010555456314998652936) (lf 1594330349826490402) (lf 1594330349826490402)) (node (lf 3293511) (lf 999913476552638486) (lf 3293511) (lf 3293511))) (node (node (lf 12819095707) (lf 8043699234030272217112) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 9150503900445091135552) (lf 46734412161093) (lf 46734412161093)) (node (lf 1657385143260479536) (lf 6125012663782550487052) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3375485) (lf 8191237162221244547104) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 286731) (lf 136348502523915) (lf 7231916400593078714404) (lf 286731)) (node (lf 123705863954585) (lf 9372062965723380514840) (lf 123705863954585) (lf 123705863954585)) (node (lf 113263053914246) (lf 1008918473160097864) (lf 113263053914246) (lf 113263053914246)) (node (lf 991349) (lf 6494001588452941152268) (lf 991349) (lf 991349))) (node (node (lf 83572078723204) (lf 126450682626059) (lf 936856486444302384) (lf 83572078723204)) (node (lf 11879669925) (lf 126450683002908) (lf 11879669925) (lf 11879669925)) (node (lf 123159329751244) (lf 9371981937213971415130) (lf 123159329751244) (lf 123159329751244)) (node (lf 3187075) (lf 7305631310497920057364) (lf 3187075) (lf 3187075))) (node (node (lf 1812111379) (lf 126453166161992) (lf 127557846040680) (lf 1812111379)) (node (lf 12416508055) (lf 1117012562409111592) (lf 12416508055) (lf 12416508055)) (node (lf 105784551419033653416149022) (lf 936831194992132104) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309863) (lf 6125039690877872898070) (lf 3309863) (lf 3309863))) (node (node (lf 7969714099905612644488) (lf 83568521183256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17114325167) (lf 8265006138411358617658) (lf 17114325167) (lf 17114325167)) (node (lf 135805726941351) (lf 7453367386077380771848) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408215) (lf 8560081968405024210970) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597579) (lf 83572212531224) (lf 828759099599880230) (lf 1597579)) (node (lf 6644080675) (lf 5637570588) (lf 6644080675) (lf 6644080675)) (node (lf 12175256455500754599946) (lf 1035947767908483144) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2039929) (lf 882806691430170636) (lf 2039929) (lf 2039929))) (node (node (lf 9731940485) (lf 9328836660) (lf 114361961480254) (lf 9731940485)) (node (lf 3288719403) (lf 112155286732840) (lf 3288719403) (lf 3288719403)) (node (lf 1531287650685190164) (lf 118757994176544) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3293449) (lf 972868788909555732) (lf 3293449) (lf 3293449))) (node (node (lf 29139004497941) (lf 136348502523988) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526425) (lf 918839882200645684) (lf 12953526425) (lf 12953526425)) (node (lf 193520556818464) (lf 7305631303900850290696) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522869) (lf 972868789043773462) (lf 3522869) (lf 3522869))) (node (node (lf 981886983952621706) (lf 1116976278525083672) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115557171361) (lf 981886979388637242) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047028777) (lf 1071975467697684488) (lf 7047028777) (lf 7047028777)) (node (lf 3514795) (lf 7305649331493499338784) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 105557411463179) (lf 972885282792177702) (lf 10000343173)) (node (lf 1351813) (lf 105557948629020) (lf 1351813) (lf 1351813)) (node (lf 121510062301387) (lf 9150566957436944203852) (lf 121510062301387) (lf 121510062301387)) (node (lf 1007707) (lf 999913475881549836) (lf 1007707) (lf 1007707))) (node (node (lf 1433745) (lf 918836583665713163) (lf 999910180299456586) (lf 1433745)) (node (lf 16040452267) (lf 1116994970222805032) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 6124949611188743929864) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 114361558532116) (lf 3211543) (lf 3211543))) (node (node (lf 10256524826167014998022) (lf 1117012563684425818) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911276699) (lf 112155823800372) (lf 105015911276699) (lf 105015911276699)) (node (lf 141302345441489) (lf 7010510420318724866056) (lf 141302345441489) (lf 141302345441489)) (node (lf 3473729) (lf 7305766419586253045782) (lf 3473729) (lf 3473729))) (node (node (lf 6375612447) (lf 8486367048604578218008) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 9150620990736868098106) (lf 5033746499) (lf 5033746499)) (node (lf 17114718439) (lf 8559955859918876213260) (lf 17114718439) (lf 17114718439)) (node (lf 3473779) (lf 855785095008075808) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1368199) (lf 136348502523932) (lf 114361558712362) (lf 1368199)) (node (lf 57727112241161) (lf 139646433034268) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731147) (lf 1144037459110920276) (lf 7449731147) (lf 7449731147)) (node (lf 141304358756543) (lf 6051225691885624573972) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 2214731785) (lf 105562445086784) (lf 936859786321412164) (lf 2214731785)) (node (lf 3557187603) (lf 112155823800360) (lf 3557187603) (lf 3557187603)) (node (lf 999920078253801626) (lf 7010429355525432049672) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3375389) (lf 8191264177221939052564) (lf 3375389) (lf 3375389))) (node (node (lf 1261025489527668744) (lf 837753097467166744) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 69823216705583) (lf 136347495612468) (lf 69823216705583) (lf 69823216705583)) (node (lf 15570862244) (lf 936845488643506184) (lf 15570862244) (lf 15570862244)) (node (lf 3162443) (lf 1071975468637208598) (lf 3162443) (lf 3162443))) (node (node (lf 14966841503) (lf 83568655761432) (lf 14966841503) (lf 14966841503)) (node (lf 13758931139) (lf 1008911876090396736) (lf 13758931139) (lf 13758931139)) (node (lf 958515) (lf 7305604284502109274124) (lf 958515) (lf 958515)) (node (lf 3473789) (lf 8191246169420499304480) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548899) (lf 83571943833624) (lf 8560081973902582349860) (lf 548899)) (node (lf 123708011454617) (lf 4832165916) (lf 123708011454617) (lf 123708011454617)) (node (lf 1035941177349128326) (lf 5772050504) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8523817079) (lf 7453232280287582666764) (lf 8523817079) (lf 8523817079))) (node (node (lf 221195) (lf 102258474123275) (lf 972886382974910512) (lf 221195)) (node (lf 11476967565) (lf 1035947767908483100) (lf 11476967565) (lf 11476967565)) (node (lf 123159329751184) (lf 9372063008604333998182) (lf 123159329751184) (lf 123159329751184)) (node (lf 3260675) (lf 8560009907512451268628) (lf 3260675) (lf 3260675))) (node (node (lf 10403094675) (lf 139647305891912) (lf 1044957173837004894) (lf 10403094675)) (node (lf 12819259543) (lf 1144040757645852712) (lf 12819259543) (lf 12819259543)) (node (lf 140202833862875) (lf 5903651732698609958920) (lf 140202833862875) (lf 140202833862875)) (node (lf 3457321) (lf 7231844335302459260950) (lf 3457321) (lf 3457321))) (node (node (lf 7969822190145161560200) (lf 1035911484024356888) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35738356162593) (lf 102260219117626) (lf 35738356162593) (lf 35738356162593)) (node (lf 1071984270166769830) (lf 936857583271591944) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3391835) (lf 118759605092378) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 1035911486239457304) (lf 8560081975002093977638) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 126450682724380) (lf 11208532131) (lf 11208532131)) (node (lf 13758980291) (lf 1117015860944044104) (lf 13758980291) (lf 13758980291)) (node (lf 206716307144808) (lf 999900281742016524) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 139275) (lf 126452897726516) (lf 114362364133444) (lf 139275)) (node (lf 3154468903) (lf 123151745187880) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248672326) (lf 114362363633732) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3260685) (lf 828759098391920660) (lf 3260685) (lf 3260685))) (node (node (lf 46732801122309) (lf 119852807929867) (lf 46732801122309) (lf 46732801122309)) (node (lf 136352328261784) (lf 1008911876090232884) (lf 136352328261784) (lf 136352328261784)) (node (lf 123710025212121) (lf 8191075019440519381000) (lf 123710025212121) (lf 123710025212121)) (node (lf 3473723) (lf 972874286601994262) (lf 3473723) (lf 3473723))) (node (node (lf 18143888236557) (lf 7527109335172172431384) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695649) (lf 1144016568389894202) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040681643) (lf 6051198665889813790732) (lf 16040681643) (lf 16040681643)) (node (lf 3424615) (lf 7231871362397781671968) (lf 3424615) (lf 3424615)))) (node (node (node (lf 11074117765) (lf 112155286536203) (lf 8191246172719034187814) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 981890277923356700) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301381) (lf 9372062994310682837068) (lf 121510062301381) (lf 121510062301381)) (node (lf 2105565) (lf 1044953870201847820) (lf 2105565) (lf 2105565))) (node (node (lf 1695883) (lf 102260353220619) (lf 127557308973160) (lf 1695883)) (node (lf 1450033) (lf 105558753935400) (lf 1450033) (lf 1450033)) (node (lf 12765696388194831515674) (lf 7453115184498247565320) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326231) (lf 1071957876316946452) (lf 3326231) (lf 3326231))) (node (node (lf 10268893331) (lf 1117015861950873696) (lf 10268893331) (lf 10268893331)) (node (lf 855787295844221082) (lf 1035940071326974004) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9445746397716005191888) (lf 936839991085285384) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3359043) (lf 972885281718435862) (lf 3359043) (lf 3359043))) (node (node (lf 4228112407) (lf 83568521445400) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 105558888218688) (lf 14161584323) (lf 14161584323)) (node (lf 17114718383) (lf 6493929530858903093260) (lf 17114718383) (lf 17114718383)) (node (lf 3408249) (lf 118759605141536) (lf 3408249) (lf 3408249)))) (node (node (node (lf 40133852209157) (lf 139646432673803) (lf 936857585553293354) (lf 40133852209157)) (node (lf 57727649128457) (lf 1008918473160097820) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027448523) (lf 1008926169741606998) (lf 14027448523) (lf 14027448523)) (node (lf 1153061708850118878) (lf 7231817312605183361044) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10805715085) (lf 981890277923356683) (lf 1044949475913433156) (lf 10805715085)) (node (lf 12550824099) (lf 1117004865827602472) (lf 12550824099) (lf 12550824099)) (node (lf 14832853197) (lf 936830095480487944) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 1044949472692207636) (lf 3490077) (lf 3490077))) (node (node (lf 119307280507017) (lf 83568521084952) (lf 119307280507017) (lf 119307280507017)) (node (lf 11732696719070832476190) (lf 1117012562409111604) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 61029942616135) (lf 882806691161735176) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342667) (lf 828750302701420570) (lf 3342667) (lf 3342667))) (node (node (lf 35736342732825) (lf 1116976278525345816) (lf 35736342732825) (lf 35736342732825)) (node (lf 47833655337027) (lf 981890277923536960) (lf 47833655337027) (lf 47833655337027)) (node (lf 974899) (lf 6125039685380314759180) (lf 974899) (lf 974899)) (node (lf 3383707) (lf 999913477223727136) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 837753097467133963) (lf 1044936279626416164) (lf 1204357)) (node (lf 1008911880453079192) (lf 123151745089564) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57729259970569) (lf 136347495596104) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523800663) (lf 828759097855049740) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269899) (lf 9060286516) (lf 972888581998198832) (lf 1269899)) (node (lf 12685025421) (lf 1117015860944044060) (lf 12685025421) (lf 12685025421)) (node (lf 6107603027) (lf 114358605537292) (lf 6107603027) (lf 6107603027)) (node (lf 3449251) (lf 936838892378947604) (lf 3449251) (lf 3449251))) (node (node (lf 12013723795) (lf 1144026463994478599) (lf 12013723795) (lf 12013723795)) (node (lf 16577454231) (lf 102260219002932) (lf 16577454231) (lf 16577454231)) (node (lf 1144037465621479630) (lf 972862191034384392) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3309867) (lf 8191075027137100775446) (lf 3309867) (lf 3309867))) (node (node (lf 85231410240267290920763402) (lf 864774695634239512) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691421881) (lf 1035930175722291258) (lf 106115691421881) (lf 106115691421881)) (node (lf 1908841) (lf 936859782294880264) (lf 1908841) (lf 1908841)) (node (lf 3539291) (lf 7453376403172240179226) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483101701) (lf 1116976279800709144) (lf 909828290939273254) (lf 2483101701)) (node (lf 12013854883) (lf 102259413696540) (lf 12013854883) (lf 12013854883)) (node (lf 8043708269824413548682) (lf 981896874993287244) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 141303956185273) (lf 8191210129628363997196) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 253963) (lf 136348770959412) (lf 1071964475802632260) (lf 253963)) (node (lf 7449468967) (lf 864793387331960872) (lf 7449468967) (lf 7449468967)) (node (lf 16644833497) (lf 114362766286922) (lf 16644833497) (lf 16644833497)) (node (lf 3211535) (lf 7453277320681902964756) (lf 3211535) (lf 3211535))) (node (node (lf 83572884127876) (lf 126453166162006) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104751532957909018) (lf 112155286896692) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345490649) (lf 828752500516749320) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211583) (lf 855785094336987158) (lf 3211583) (lf 3211583))) (node (node (lf 1279039888305635348) (lf 8264979098121896673304) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9445602264933595545760) (lf 1116994970223034426) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1654954) (lf 828743704692031500) (lf 1654954) (lf 1654954)) (node (lf 3408241) (lf 8560036935707285307424) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221798021) (lf 5771591691) (lf 999913477626380326) (lf 13221798021)) (node (lf 15503515811) (lf 1144019866924613660) (lf 15503515811) (lf 15503515811)) (node (lf 990906280989769924) (lf 136347495612500) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2089087) (lf 6493929535256949604372) (lf 2089087) (lf 2089087))) (node (node (lf 1433759) (lf 1116994971229945914) (lf 1044957171689521246) (lf 1433759)) (node (lf 4362477585) (lf 1144019866924613672) (lf 4362477585) (lf 4362477585)) (node (lf 121510733439179) (lf 8559919828922833928200) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490073) (lf 972885281584218132) (lf 3490073) (lf 3490073))) (node (node (lf 1253401) (lf 1117019160485757030) (lf 1253401) (lf 1253401)) (node (lf 12953559227) (lf 119852807913524) (lf 12953559227) (lf 12953559227)) (node (lf 9445746397715736690848) (lf 7453250292487068925960) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3162439) (lf 8191246163922941165590) (lf 3162439) (lf 3162439))) (node (node (lf 10805829783) (lf 1035911484024619032) (lf 10805829783) (lf 10805829783)) (node (lf 945866985711370435) (lf 1116998268757803072) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 7449976937) (lf 936831195260567564) (lf 7449976937) (lf 7449976937)) (node (lf 3506553) (lf 936853186835628064) (lf 3506553) (lf 3506553)))) (node (node (node (lf 79790579942186610048679940) (lf 102263909990440) (lf 891813893100847152) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 5772050460) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 1035951066443415638) (lf 13893198023) (lf 13893198023)) (node (lf 1148553160883421374) (lf 8191048004439824875540) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 11879456905) (lf 1144019867529101376) (lf 1044949476047650886) (lf 11879456905)) (node (lf 11363716796102272647188) (lf 123151745450024) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332690034775) (lf 5682272789415183171592) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244321) (lf 1071975468502990868) (lf 3244321) (lf 3244321))) (node (node (lf 101715094446217) (lf 1035911484024258584) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114341567) (lf 1144037459110920244) (lf 17114341567) (lf 17114341567)) (node (lf 61029808136231) (lf 118759604944904) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490125) (lf 936836693758312474) (lf 3490125) (lf 3490125))) (node (node (lf 53330676293661) (lf 1143997876692238360) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687899719) (lf 9371927879724791709760) (lf 56630687899719) (lf 56630687899719)) (node (lf 811091) (lf 7231844329804901122060) (lf 811091) (lf 811091)) (node (lf 3506559) (lf 8560289137286418513952) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 286725) (lf 105562176487435) (lf 972868789983297572) (lf 286725)) (node (lf 87046201075363972919820304) (lf 9150593950447406153752) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217821732469624815622) (lf 112155823800392) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023603) (lf 6125057699778824273932) (lf 2023603) (lf 2023603))) (node (node (lf 684626317392527492) (lf 123154362794024) (lf 1071957878195994672) (lf 684626317392527492)) (node (lf 1400995) (lf 139646433132572) (lf 1400995) (lf 1400995)) (node (lf 16040845519) (lf 9150593986731289870426) (lf 16040845519) (lf 16040845519)) (node (lf 17249018049) (lf 828750302298767380) (lf 17249018049) (lf 17249018049))) (node (node (lf 7674638256168252833928) (lf 123154362794056) (lf 1044949476316086346) (lf 7674638256168252833928)) (node (lf 12819308711) (lf 126450683002920) (lf 12819308711) (lf 12819308711)) (node (lf 69825364451415) (lf 7231799291609604079624) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211559) (lf 7305604289999667413014) (lf 3211559) (lf 3211559))) (node (node (lf 119309428072601) (lf 864774695634141208) (lf 119309428072601) (lf 119309428072601)) (node (lf 17114325179) (lf 864793388674187322) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777063) (lf 936853185225015304) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490133) (lf 936839992293244954) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597575) (lf 83572212432920) (lf 999917875538673700) (lf 1597575)) (node (lf 2617548835) (lf 105557411659804) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 136347495612488) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114783975) (lf 8191147079233580695564) (lf 17114783975) (lf 17114783975))) (node (node (lf 9887580933094851559428) (lf 5637570571) (lf 1071975470382039088) (lf 9887580933094851559428)) (node (lf 103365502861452) (lf 102258474123304) (lf 103365502861452) (lf 103365502861452)) (node (lf 1531287650685304900) (lf 909811795379175450) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3211529) (lf 7231871355800711905300) (lf 3211529) (lf 3211529))) (node (node (lf 1220629) (lf 123154631229524) (lf 1220629) (lf 1220629)) (node (lf 1107986675349635222) (lf 1116994970222805044) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1144036915530023070) (lf 828750301493461000) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3424565) (lf 828753600967917590) (lf 3424565) (lf 3424565))) (node (node (lf 120409073868947) (lf 981868287690702872) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691323553) (lf 9150503897146556252218) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273269289) (lf 1071971069651173384) (lf 57731273269289) (lf 57731273269289)) (node (lf 3440993) (lf 1044949473094860826) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483200005) (lf 102258473926663) (lf 1071957877524906022) (lf 2483200005)) (node (lf 10773132748219717271556) (lf 1008908577555300380) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1495254455082893324) (lf 1035940071327055948) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1153058410315055288) (lf 8560181039900245147660) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1187979) (lf 102263641669690) (lf 1044943977549987910) (lf 1187979)) (node (lf 16040468655) (lf 981886979388424232) (lf 16040468655) (lf 16040468655)) (node (lf 136354476007576) (lf 5534653800828964536328) (lf 136354476007576) (lf 136354476007576)) (node (lf 3195157) (lf 882806691967041556) (lf 3195157) (lf 3195157))) (node (node (lf 1237015) (lf 1008926169741606923) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 126450682888244) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890961617) (lf 8560027915313891016712) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375425) (lf 999900282413105174) (lf 3375425) (lf 3375425))) (node (node (lf 2214846491) (lf 7527136356769936703512) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 8486511182484352008250) (lf 4765294659) (lf 4765294659)) (node (lf 8523735119) (lf 936830095748923404) (lf 8523735119) (lf 8523735119)) (node (lf 3539313) (lf 936845490254118944) (lf 3539313) (lf 3539313)))) (node (node (node (lf 581639) (lf 123151744991243) (lf 1071975469710950438) (lf 581639)) (node (lf 57727112241189) (lf 123151745351708) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 1144034160575987796) (lf 1695823) (lf 1695823)) (node (lf 14093884496544365527102) (lf 972859992816402452) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1140957193) (lf 105562444988480) (lf 1071975471321563198) (lf 1140957193)) (node (lf 1466419) (lf 123151745351720) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 6124985639985762959368) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 8191246162823429537812) (lf 3277083) (lf 3277083))) (node (node (lf 1261025489527685140) (lf 1144050653250650123) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 69823350956091) (lf 119852807929908) (lf 69823350956091) (lf 69823350956091)) (node (lf 15637979301) (lf 7231916385199915925512) (lf 15637979301) (lf 15637979301)) (node (lf 3342663) (lf 1044949472826425366) (lf 3342663) (lf 3342663))) (node (node (lf 14966579355) (lf 8486421091800106762264) (lf 14966579355) (lf 14966579355)) (node (lf 46734143692805) (lf 9371864829330008408128) (lf 46734143692805) (lf 46734143692805)) (node (lf 202317522337840) (lf 828747003226963980) (lf 202317522337840) (lf 202317522337840)) (node (lf 3391869) (lf 7453376406470775062560) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548875) (lf 83571943637016) (lf 7305703376888051138596) (lf 548875)) (node (lf 123708011454623) (lf 3489988636) (lf 123708011454623) (lf 123708011454623)) (node (lf 1035941177349128326) (lf 1035940071326974024) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 958549) (lf 828753600296828940) (lf 958549) (lf 958549))) (node (node (lf 83572548509830) (lf 136348502523944) (lf 972885283463266352) (lf 83572548509830)) (node (lf 12685025451) (lf 136347495612444) (lf 12685025451) (lf 12685025451)) (node (lf 1008921229322190992) (lf 9372063002007264231514) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195139) (lf 936836693355659284) (lf 3195139) (lf 3195139))) (node (node (lf 1812127763) (lf 136348502523976) (lf 130856380924014) (lf 1812127763)) (node (lf 16577405095) (lf 1144034160575987752) (lf 16577405095) (lf 16577405095)) (node (lf 105785658228184424664121374) (lf 972859992011096072) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326247) (lf 6493974572352735019030) (lf 3326247) (lf 3326247))) (node (node (lf 7969822190145161576596) (lf 83568655400984) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114325151) (lf 9150449853951027707962) (lf 17114325151) (lf 17114325151)) (node (lf 131407143297191) (lf 936856483759947784) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424599) (lf 882806692369694746) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335443) (lf 83571944112152) (lf 7305703377987562766374) (lf 1335443)) (node (lf 2886000675) (lf 5771788316) (lf 2886000675) (lf 2886000675)) (node (lf 120410416455883) (lf 1117012562409111624) (lf 120410416455883) (lf 120410416455883)) (node (lf 1693419988264583272) (lf 891813890684928012) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 13758505101) (lf 119852807651339) (lf 118760007991358) (lf 13758505101)) (node (lf 3288719399) (lf 5637570600) (lf 3288719399) (lf 3288719399)) (node (lf 47834326425623) (lf 13960151157) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178765) (lf 8191102047635353419796) (lf 3178765) (lf 3178765))) (node (node (lf 46731190542357) (lf 136347495596043) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711688377) (lf 105558753935412) (lf 16711688377) (lf 16711688377)) (node (lf 193520556818464) (lf 7453205256490795139080) (lf 193520556818464) (lf 193520556818464)) (node (lf 3359035) (lf 8191102048734865047574) (lf 3359035) (lf 3359035))) (node (node (lf 981886983751221386) (lf 1143997876691959832) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115557105825) (lf 1008908577555513402) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500509225) (lf 5534689831825006821388) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539297) (lf 936838893184253984) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074084997) (lf 9060286492) (lf 8191237165519779430438) (lf 11074084997)) (node (lf 1368103) (lf 918839882200645660) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 9150593979034708475980) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007675) (lf 1044949472155336716) (lf 1007675) (lf 1007675))) (node (node (lf 1695889) (lf 102260219002891) (lf 1044946176573243466) (lf 1695889)) (node (lf 12819226791) (lf 1144016568389681192) (lf 12819226791) (lf 12819226791)) (node (lf 12765696389844703002698) (lf 6272523563778688778248) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227927) (lf 118759605043220) (lf 3227927) (lf 3227927))) (node (node (lf 84023517438318590189256710) (lf 1144034160575987723) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911211163) (lf 112155958018100) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622460577) (lf 7231871349203642138632) (lf 123709622460577) (lf 123709622460577)) (node (lf 3506497) (lf 936853186164539414) (lf 3506497) (lf 3506497))) (node (node (lf 2080595991) (lf 9150449835259330035736) (lf 2080595991) (lf 2080595991)) (node (lf 97322144410151951708749891) (lf 9372062984415078187066) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16040911055) (lf 8781316788803793485836) (lf 16040911055) (lf 16040911055)) (node (lf 3539315) (lf 882806692772347936) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1630343) (lf 136347495137291) (lf 118759605223466) (lf 1630343)) (node (lf 26940786647049) (lf 112155823800348) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 1117019159478976596) (lf 6375989319) (lf 6375989319)) (node (lf 140204310388959) (lf 6125012668180596998164) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3288473609) (lf 105562176667712) (lf 972888583340376132) (lf 3288473609)) (node (lf 1532083) (lf 981896874993221672) (lf 1532083) (lf 1532083)) (node (lf 990912328639266970) (lf 7231790284410349322248) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391773) (lf 8560199058696801173524) (lf 3391773) (lf 3391773))) (node (node (lf 119307280507029) (lf 864774695634042904) (lf 119307280507029) (lf 119307280507029)) (node (lf 69823216705567) (lf 139646433148980) (lf 69823216705567) (lf 69823216705567)) (node (lf 1605796) (lf 972874285662470152) (lf 1605796) (lf 1605796)) (node (lf 3195211) (lf 8560289131788860375062) (lf 3195211) (lf 3195211))) (node (node (lf 1318945) (lf 981868287690965016) (lf 1318945) (lf 1318945)) (node (lf 13758931077) (lf 1035933474257272896) (lf 13758931077) (lf 13758931077)) (node (lf 1007735) (lf 936833394283855884) (lf 1007735) (lf 1007735)) (node (lf 3506557) (lf 8560181050895361425440) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 77978150488493595035746308) (lf 83572212269080) (lf 891813892295540772) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 5637472284) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729259987013) (lf 119852807913544) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121147495) (lf 936839991353720844) (lf 8121147495) (lf 8121147495))) (node (node (lf 352267) (lf 102263909990452) (lf 8191246178216592326704) (lf 352267)) (node (lf 12684976269) (lf 1117012562409111580) (lf 12684976269) (lf 12684976269)) (node (lf 123159329734800) (lf 747674511809495052) (lf 123159329734800) (lf 123159329734800)) (node (lf 3293443) (lf 6125057704176870785044) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 112155823800331) (lf 12013707411) (lf 12013707411)) (node (lf 12013854871) (lf 864793387331960884) (lf 12013854871) (lf 12013854871)) (node (lf 123710025195679) (lf 828747002958528520) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162411) (lf 7305631311597431685142) (lf 3162411) (lf 3162411))) (node (node (lf 1269787) (lf 1116976278524985368) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 102260353335354) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108013067185733798) (lf 972886380290555912) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3440987) (lf 999900282681540634) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1089541) (lf 1035911484024225803) (lf 855785095410728998) (lf 1089541)) (node (lf 11476967587) (lf 136347495333916) (lf 11476967587) (lf 11476967587)) (node (lf 14698520779) (lf 1144037459110920264) (lf 14698520779) (lf 14698520779)) (node (lf 136905775456473) (lf 1044936278015803404) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 253969) (lf 126450682724363) (lf 118760410644548) (lf 253969)) (node (lf 4228243499) (lf 126450682724392) (lf 4228243499) (lf 4228243499)) (node (lf 12618104422856248672278) (lf 114362497802310) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293453) (lf 7010555462912068419604) (lf 3293453) (lf 3293453))) (node (node (lf 83417800140907063963435012) (lf 123154362794070) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 1035933474257109044) (lf 1531963) (lf 1531963)) (node (lf 123710025212113) (lf 8560009900915381501960) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506491) (lf 8191147084731138834454) (lf 3506491) (lf 3506491))) (node (node (lf 15944730714125) (lf 837753099212242968) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197630113) (lf 981886979388653626) (lf 141300197630113) (lf 141300197630113)) (node (lf 1949898) (lf 6124985642184786214924) (lf 1949898) (lf 1949898)) (node (lf 3457383) (lf 7305658338692754096160) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221601413) (lf 9060384796) (lf 8560181054193896308774) (lf 13221601413)) (node (lf 10847144907794660253702) (lf 1008911876090232860) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 114912724033677) (lf 119852807929940) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105533) (lf 5903633724897170210836) (lf 2105533) (lf 2105533))) (node (node (lf 1302663) (lf 981886979388424203) (lf 122060287705182) (lf 1302663)) (node (lf 35737416622121) (lf 981890277923356712) (lf 35737416622121) (lf 35737416622121)) (node (lf 104576584825607806998102042) (lf 936825697433911304) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3408153) (lf 7305766418486741418004) (lf 3408153) (lf 3408153))) (node (node (lf 10671562903) (lf 1117015860944044043) (lf 10671562903) (lf 10671562903)) (node (lf 855787295844155546) (lf 1117004865827602484) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8302034753247350751392) (lf 972868788104249352) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178821) (lf 8191237156723686408214) (lf 3178821) (lf 3178821))) (node (node (lf 6375596055) (lf 83568655663128) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 981890277923422272) (lf 13624729795) (lf 13624729795)) (node (lf 140203773452495) (lf 828744804203675660) (lf 140203773452495) (lf 140203773452495)) (node (lf 3424633) (lf 999900283084193824) (lf 3424633) (lf 3424633)))) (node (node (node (lf 40133852274697) (lf 9060122664) (lf 972888581595545642) (lf 40133852274697)) (node (lf 10920940892388331929636) (lf 1035940071326973980) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14027448519) (lf 1035947767908483158) (lf 14027448519) (lf 14027448519)) (node (lf 1153061708850118846) (lf 7305604288900155785236) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 11879456909) (lf 1008911876090232843) (lf 999917877686157380) (lf 11879456909)) (node (lf 12550824083) (lf 1144026463994478632) (lf 12550824083) (lf 12550824083)) (node (lf 15101305037) (lf 972858892499451912) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 1071971070456479764) (lf 3522845) (lf 3522845))) (node (node (lf 119309428007063) (lf 83568655302680) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575611) (lf 1144034160575987764) (lf 12953575611) (lf 12953575611)) (node (lf 61029942616103) (lf 891813890416492552) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391821) (lf 7010483408616565243930) (lf 3391821) (lf 3391821))) (node (node (lf 53328528777241) (lf 1143997876692221976) (lf 53328528777241) (lf 53328528777241)) (node (lf 56629748359235) (lf 1035933474257289280) (lf 56629748359235) (lf 56629748359235)) (node (lf 1007715) (lf 6493974566855176880140) (lf 1007715) (lf 1007715)) (node (lf 3408255) (lf 1044949473497514016) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335429) (lf 864774700399067160) (lf 936857585150640164) (lf 1335429)) (node (lf 1008911880453079184) (lf 126450682626076) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1477237857281687620) (lf 139646433132616) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7986798679) (lf 7010555458514021908492) (lf 7986798679) (lf 7986798679))) (node (node (lf 1400971) (lf 4832264203) (lf 118761215885360) (lf 1400971)) (node (lf 12684927117) (lf 1144037459110920220) (lf 12684927117) (lf 12684927117)) (node (lf 6107619411) (lf 118757188919316) (lf 6107619411) (lf 6107619411)) (node (lf 3482023) (lf 972867689397911572) (lf 3482023) (lf 3482023))) (node (node (lf 14161207443) (lf 9060401236) (lf 14161207443) (lf 14161207443)) (node (lf 16577257623) (lf 102260353220660) (lf 16577257623) (lf 16577257623)) (node (lf 1008928926708908190) (lf 6051252706886319079432) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178801) (lf 8560009908611962896406) (lf 3178801) (lf 3178801))) (node (node (lf 85232590831888008332066826) (lf 83567715975192) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691421873) (lf 1116994970222919738) (lf 106115691421873) (lf 106115691421873)) (node (lf 8121032807) (lf 972888579313844232) (lf 8121032807) (lf 8121032807)) (node (lf 3318163) (lf 936857584479551514) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 1143997877296545816) (lf 114361558679590) (lf 4630585349)) (node (lf 801734203301724323) (lf 918836583665713180) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1679437) (lf 1008918473160163404) (lf 1679437) (lf 1679437)) (node (lf 141303956054201) (lf 936856484028383244) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 385055) (lf 139647037456436) (lf 909835988728627270) (lf 385055)) (node (lf 7449600047) (lf 102259413696552) (lf 7449600047) (lf 7449600047)) (node (lf 15034163352) (lf 14497218683) (lf 15034163352) (lf 15034163352)) (node (lf 3244303) (lf 936845489448812564) (lf 3244303) (lf 3244303))) (node (node (lf 10201768082) (lf 136348502523990) (lf 10201768082) (lf 10201768082)) (node (lf 11585104751532957843482) (lf 5637734452) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123710025179297) (lf 7305649318299359805448) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244351) (lf 882806692101259286) (lf 3244351) (lf 3244351))) (node (node (lf 1279039888305635340) (lf 8486340027006813945880) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9445602264933595480224) (lf 8265123232001670463546) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 893005) (lf 7010429357724455305228) (lf 893005) (lf 893005)) (node (lf 3441009) (lf 7305676353091263610912) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1105927) (lf 9328836636) (lf 1044949473900167206) (lf 1105927)) (node (lf 15503581351) (lf 112155286896668) (lf 15503581351) (lf 15503581351)) (node (lf 936861435992506508) (lf 139646433149012) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826438225983) (lf 828744804740546580) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695903) (lf 1116994970222805003) (lf 1071984267011932264) (lf 1695903)) (node (lf 11215908654132681310224) (lf 112155286896680) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 121510733439131) (lf 5534689829625983565832) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522841) (lf 8191237155624174780436) (lf 3522841) (lf 3522841))) (node (node (lf 18143619768341) (lf 1117019159478976523) (lf 18143619768341) (lf 18143619768341)) (node (lf 1548475) (lf 123151745450036) (lf 1548475) (lf 1548475)) (node (lf 9445746396616225063072) (lf 936842190108573704) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3211591) (lf 8560181045397803286550) (lf 3211591) (lf 3211591))) (node (node (lf 12819112095) (lf 1116976278525247512) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 918839882737614912) (lf 1613893) (lf 1613893)) (node (lf 7449976881) (lf 972859992279531532) (lf 7449976881) (lf 7449976881)) (node (lf 3539321) (lf 8560145022098342395936) (lf 3539321) (lf 3539321)))) (node (node (node (lf 79791760533807327459983364) (lf 9060286504) (lf 114361558761520) (lf 79791760533807327459983364)) (node (lf 10994520702000933650442) (lf 119852807913500) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966972619) (lf 1117015860944044118) (lf 14966972619) (lf 14966972619)) (node (lf 17249067257) (lf 8559982885914686996500) (lf 17249067257) (lf 17249067257))) (node (node (lf 14026940553) (lf 1144019866924613643) (lf 1071971073811923014) (lf 14026940553)) (node (lf 1387172460461588500) (lf 126450682986536) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825498701915) (lf 5903633718300100444168) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277089) (lf 8560289130689348747284) (lf 3277089) (lf 3277089))) (node (node (lf 119307280490633) (lf 1116976278524887064) (lf 119307280490633) (lf 119307280490633)) (node (lf 140200686117039) (lf 1117019159478976564) (lf 140200686117039) (lf 140200686117039)) (node (lf 108203214782563847118798918) (lf 999900281473581064) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375445) (lf 972865490777276442) (lf 3375445) (lf 3375445))) (node (node (lf 53330676293657) (lf 8486484142194890063896) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630687883331) (lf 8486511185782886891584) (lf 56630687883331) (lf 56630687883331)) (node (lf 811059) (lf 7305631306099873546252) (lf 811059) (lf 811059)) (node (lf 3539327) (lf 6494001601647080685604) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 548869) (lf 112159246352395) (lf 8560036937906308562980) (lf 548869)) (node (lf 87046201075363972919787536) (lf 9371954879332323426328) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 98531217821735768226848774) (lf 112155958018120) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1728691) (lf 6493992581253686394892) (lf 1728691) (lf 1728691))) (node (node (lf 684626317392527492) (lf 123154631229480) (lf 7305766433879904206896) (lf 684626317392527492)) (node (lf 1532075) (lf 119852807929884) (lf 1532075) (lf 1532075)) (node (lf 123709085573325) (lf 9371954915616207143002) (lf 123709085573325) (lf 123709085573325)) (node (lf 17248821441) (lf 7010483405318030360596) (lf 17248821441) (lf 17248821441))) (node (node (lf 1204243) (lf 126452897726536) (lf 999917878088810570) (lf 1204243)) (node (lf 12819308695) (lf 139646433148968) (lf 12819308695) (lf 12819308695)) (node (lf 69825364451407) (lf 7305586267904576503816) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227943) (lf 936833394954944534) (lf 3227943) (lf 3227943))) (node (node (lf 119309428007049) (lf 83567715876888) (lf 119309428007049) (lf 119309428007049)) (node (lf 140200551866543) (lf 864793388808405050) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805324288167) (lf 972881982243979272) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539285) (lf 7305676349792728727578) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1204363) (lf 83571944095768) (lf 1071975469576732708) (lf 1204363)) (node (lf 2885984291) (lf 4832264220) (lf 2885984291) (lf 2885984291)) (node (lf 12175202411205714526218) (lf 139646433149000) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2089207) (lf 8560081960708442816524) (lf 2089207) (lf 2089207))) (node (node (lf 81000833945388945089052676) (lf 9060401204) (lf 8560289146082511536176) (lf 81000833945388945089052676)) (node (lf 103365905514636) (lf 105557411659816) (lf 103365905514636) (lf 103365905514636)) (node (lf 1531287650685304852) (lf 114359545012250) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3227913) (lf 7305658332095684329492) (lf 3227913) (lf 3227913))) (node (node (lf 29139004465171) (lf 126452897726548) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107989974287171734) (lf 1144016568389681204) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1843297) (lf 7010483398720960593928) (lf 1843297) (lf 1843297)) (node (lf 3473717) (lf 7231871356900223533078) (lf 3473717) (lf 3473717))) (node (node (lf 837756402512576650) (lf 1008889885857579032) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 141300197744801) (lf 9371864826031473524794) (lf 141300197744801) (lf 141300197744801)) (node (lf 8121032777) (lf 999917873659625480) (lf 8121032777) (lf 8121032777)) (node (lf 3473761) (lf 6125057710773940551712) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630683653) (lf 102258473926667) (lf 8191210143922015158310) (lf 4630683653)) (node (lf 1315073083908046852) (lf 1116994970222805020) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 12249124496039062568972) (lf 1117004865827684428) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1121531562716496056) (lf 972888579582279692) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1187975) (lf 102259413696523) (lf 1071965575314260038) (lf 1187975)) (node (lf 11745452199) (lf 1008908577555300392) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 5682227753418909384712) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 891813891221798932) (lf 3227925) (lf 3227925))) (node (node (lf 47830433718291) (lf 1035947767908483083) (lf 47830433718291) (lf 47830433718291)) (node (lf 103916399648923) (lf 136347495497780) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890961569) (lf 6494001586253917896712) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408193) (lf 1044936278686892054) (lf 3408193) (lf 3408193))) (node (node (lf 2214846487) (lf 864774696976515096) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 9150593969139103825978) (lf 5033730115) (lf 5033730115)) (node (lf 8523735087) (lf 972858892767887372) (lf 8523735087) (lf 8523735087)) (node (lf 3359091) (lf 972874287273082912) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122439) (lf 123154631229468) (lf 8560289140584953397286) (lf 1122439)) (node (lf 26940786663433) (lf 126450682888220) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 1035951066443415636) (lf 5302214727) (lf 5302214727)) (node (lf 141304358953199) (lf 8191029990041315360788) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2214731789) (lf 918839882200645643) (lf 936857587298123844) (lf 2214731789)) (node (lf 3959857203) (lf 136347495497768) (lf 3959857203) (lf 3959857203)) (node (lf 999920078253867210) (lf 6493920521460625080328) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293467) (lf 8560181044298291658772) (lf 3293467) (lf 3293467))) (node (node (lf 1261021641035644936) (lf 83565568294936) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 69823350956079) (lf 123151745466420) (lf 69823350956079) (lf 69823350956079)) (node (lf 1900740) (lf 7305703361494888349704) (lf 1900740) (lf 1900740)) (node (lf 3408201) (lf 999917874599149590) (lf 3408201) (lf 3408201))) (node (node (lf 12819095703) (lf 9150503878454858579992) (lf 12819095703) (lf 12819095703)) (node (lf 97926090784102505085681668) (lf 105558888316992) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 202317388120112) (lf 7010456379322219577356) (lf 202317388120112) (lf 202317388120112)) (node (lf 3416479) (lf 936857584882204704) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286739) (lf 83564762955787) (lf 936845490522554404) (lf 286739)) (node (lf 106113677861009) (lf 102258474024988) (lf 106113677861009) (lf 106113677861009)) (node (lf 126457193447558) (lf 1117004865827602504) (lf 126457193447558) (lf 126457193447558)) (node (lf 958517) (lf 7231871351402665394188) (lf 958517) (lf 958517))) (node (node (lf 1138699) (lf 139647037456424) (lf 8191237171017337569328) (lf 1138699)) (node (lf 11879669901) (lf 139646433148956) (lf 11879669901) (lf 11879669901)) (node (lf 114912791199888) (lf 9150621011627589025888) (lf 114912791199888) (lf 114912791199888)) (node (lf 3227907) (lf 972865490374623252) (lf 3227907) (lf 3227907))) (node (node (lf 5570224147) (lf 136348770959432) (lf 1044957173300133982) (lf 5570224147)) (node (lf 16577405079) (lf 1035951066443415592) (lf 16577405079) (lf 16577405079)) (node (lf 105785658228184424395685918) (lf 8191029983444245594120) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3408169) (lf 828750302432985110) (lf 3408169) (lf 3408169))) (node (node (lf 7969822186296669536392) (lf 981868287690604568) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9371810785588751483038) (lf 9371810782835944980538) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1108016365787996358) (lf 972885280778911752) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3490135) (lf 891813891624452122) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597587) (lf 981868287690473483) (lf 936845490656772134) (lf 1597587)) (node (lf 3422871587) (lf 119852807651356) (lf 3422871587) (lf 3422871587)) (node (lf 13893214411) (lf 1144034160575987784) (lf 13893214411) (lf 13893214411)) (node (lf 1693419988264583272) (lf 114361558466572) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 13758472325) (lf 119856096297012) (lf 891820490707484740) (lf 13758472325)) (node (lf 4228259887) (lf 5771788328) (lf 4228259887) (lf 4228259887)) (node (lf 52232641372183) (lf 13960151163) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 8560036929110215540756) (lf 3195149) (lf 3195149))) (node (node (lf 46732801155093) (lf 139647037456468) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622809) (lf 105558888153140) (lf 16711622809) (lf 16711622809)) (node (lf 193520556818464) (lf 936836692550352904) (lf 193520556818464) (lf 193520556818464)) (node (lf 3391803) (lf 7231916392896497319958) (lf 3391803) (lf 3391803))) (node (node (lf 8043618172539877081226) (lf 7084387477402337886232) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115288670369) (lf 1035930175722389562) (lf 106115288670369) (lf 106115288670369)) (node (lf 16712016103) (lf 5682263784414951669772) (lf 16712016103) (lf 16712016103)) (node (lf 3309923) (lf 6494001599448057430048) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13221568645) (lf 4832067595) (lf 936857585284857894) (lf 13221568645)) (node (lf 56627600613411) (lf 105558753935388) (lf 56627600613411) (lf 56627600613411)) (node (lf 121509793849541) (lf 9371954907919625748556) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007725) (lf 1071971069919608844) (lf 1007725) (lf 1007725))) (node (node (lf 1302667) (lf 102263910203450) (lf 14497218744) (lf 1302667)) (node (lf 16040452263) (lf 105557948629032) (lf 16040452263) (lf 16040452263)) (node (lf 12765696389844703002650) (lf 6493884492663606050824) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277079) (lf 999900282278887444) (lf 3277079) (lf 3277079))) (node (node (lf 10256777031044749778950) (lf 1144034161448697946) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 102816351084699) (lf 981896874993221684) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345441441) (lf 7305658325498614562824) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522881) (lf 7453367393773962166294) (lf 3522881) (lf 3522881))) (node (node (lf 4228112411) (lf 9371810764144247308312) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 918839882200711232) (lf 13356277955) (lf 13356277955)) (node (lf 16040911023) (lf 5903633720499123699724) (lf 16040911023) (lf 16040911023)) (node (lf 3252619) (lf 891813892027105312) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 136348770959388) (lf 999900283755282474) (lf 1122313)) (node (lf 57727649128485) (lf 112155958018076) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731143) (lf 1144040757645852756) (lf 7449731143) (lf 7449731143)) (node (lf 140204310257855) (lf 828747003763834900) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 3288604689) (lf 105558888153099) (lf 118761216049220) (lf 3288604689)) (node (lf 1466531) (lf 1008918473160097832) (lf 1466531) (lf 1466531)) (node (lf 999919527894007962) (lf 7305577260705321746440) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3440925) (lf 118761215655956) (lf 3440925) (lf 3440925))) (node (node (lf 101715631349911) (lf 83567715778584) (lf 101715631349911) (lf 101715631349911)) (node (lf 11732417495893935505438) (lf 1008926169741606964) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15570862244) (lf 8560081958509419560968) (lf 15570862244) (lf 15570862244)) (node (lf 3244363) (lf 6051252716781923729434) (lf 3244363) (lf 3244363))) (node (node (lf 35736342749213) (lf 1008889885857841176) (lf 35736342749213) (lf 35736342749213)) (node (lf 112163408068740) (lf 1116998268757901376) (lf 112163408068740) (lf 112163408068740)) (node (lf 974947) (lf 972862191302819852) (lf 974947) (lf 974947)) (node (lf 3539325) (lf 936859783905493024) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1106053) (lf 837753097467133959) (lf 114361558663204) (lf 1106053)) (node (lf 864779649745617040) (lf 5771690012) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 40136939708425) (lf 123151745450056) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147479) (lf 8191102043237306908684) (lf 8121147479) (lf 8121147479))) (node (node (lf 614411) (lf 105557411659787) (lf 8560181059691454447664) (lf 614411)) (node (lf 12685025445) (lf 1144034160575987740) (lf 12685025445) (lf 12685025445)) (node (lf 1728595) (lf 747674512212148236) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 6493992585651732906004) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 981896874993221643) (lf 14161191059) (lf 14161191059)) (node (lf 12819161239) (lf 102259413696564) (lf 12819161239) (lf 12819161239)) (node (lf 140202833862863) (lf 7453178234893030866952) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195179) (lf 936836693489877014) (lf 3195179) (lf 3195179))) (node (node (lf 50031738724379) (lf 1143997876691861528) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028256) (lf 981886979388538938) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076870068535266164902) (lf 8191246156226359771144) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473755) (lf 7305793443383040573466) (lf 3473755) (lf 3473755)))) (node (node (node (lf 872488965) (lf 1116976279532273688) (lf 882806693175001126) (lf 872488965)) (node (lf 12013838499) (lf 139646432870428) (lf 12013838499) (lf 12013838499)) (node (lf 14698537163) (lf 1144040757645852744) (lf 14698537163) (lf 14698537163)) (node (lf 136905775325369) (lf 1071957875780075532) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 385041) (lf 136348502523956) (lf 999906881764573252) (lf 385041)) (node (lf 7449468971) (lf 136347495333928) (lf 7449468971) (lf 7449468971)) (node (lf 12618104419007622332438) (lf 114362497851462) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3326221) (lf 7231916391796985692180) (lf 3326221) (lf 3326221))) (node (node (lf 83418980732527781374738436) (lf 123151745466379) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576050203) (lf 1116998268757737524) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025212065) (lf 6125057697579801018376) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522875) (lf 8560081966206000955414) (lf 3522875) (lf 3522875))) (node (node (lf 18143888187405) (lf 837753099346460696) (lf 18143888187405) (lf 18143888187405)) (node (lf 7121298999747529801888) (lf 1008908577555529786) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1949866) (lf 6272559594774731063308) (lf 1949866) (lf 1949866)) (node (lf 3285391) (lf 936839992695898144) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 5637373963) (lf 936859784308146214) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 1035933474257109020) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121510062301325) (lf 123151745466452) (lf 121510062301325) (lf 121510062301325)) (node (lf 1810621) (lf 6051207677487115059220) (lf 1810621) (lf 1810621))) (node (node (lf 1433735) (lf 1008908580172857402) (lf 127557845844072) (lf 1433735)) (node (lf 4362477615) (lf 1008911876090232872) (lf 4362477615) (lf 4362477615)) (node (lf 122610379350219) (lf 972854494452875272) (lf 122610379350219) (lf 122610379350219)) (node (lf 3424537) (lf 8560145015501272629268) (lf 3424537) (lf 3424537))) (node (node (lf 10671546515) (lf 1144037459110920203) (lf 10671546515) (lf 10671546515)) (node (lf 846779546229620890) (lf 1144026463994478644) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9445746397716005191840) (lf 8560036922513145774088) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195205) (lf 936857584211116054) (lf 3195205) (lf 3195205))) (node (node (lf 6375858207) (lf 981868287690866712) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 1008911876090298432) (lf 14161600707) (lf 14161600707)) (node (lf 140203773452463) (lf 7231799293808627335180) (lf 140203773452463) (lf 140203773452463)) (node (lf 3449251) (lf 1044936279357980704) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40134926016521) (lf 9328558120) (lf 118761215836202) (lf 40134926016521)) (node (lf 10920940892388331929608) (lf 1117004865827602460) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14966989007) (lf 1117012562409111638) (lf 14966989007) (lf 14966989007)) (node (lf 1153061708849987774) (lf 936833394820726804) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 14026940557) (lf 1035933474257109003) (lf 972888583474593862) (lf 14026940557)) (node (lf 1387172460461703204) (lf 5772050472) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123160135155916) (lf 8191020976244990836744) (lf 123160135155916) (lf 123160135155916)) (node (lf 3178785) (lf 999917874464931860) (lf 3178785) (lf 3178785))) (node (node (lf 101715631349909) (lf 981868287690506264) (lf 101715631349909) (lf 101715631349909)) (node (lf 140200686117051) (lf 1035951066443415604) (lf 140200686117051) (lf 140200686117051)) (node (lf 57731273252903) (lf 909828288926007304) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440973) (lf 7231844337501482516506) (lf 3440973) (lf 3440973))) (node (node (lf 35736342732817) (lf 981868287690981400) (lf 35736342732817) (lf 35736342732817)) (node (lf 47834058006599) (lf 8486484164185122619456) (lf 47834058006599) (lf 47834058006599)) (node (lf 1007699) (lf 828750301761896460) (lf 1007699) (lf 1007699)) (node (lf 3441023) (lf 1071971071261786144) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597573) (lf 864774700667502616) (lf 972886382169604132) (lf 1597573)) (node (lf 8265006124671624741008) (lf 136347495235612) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1477237857281687560) (lf 119852807929928) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 17114800375) (lf 7231916387398939181068) (lf 17114800375) (lf 17114800375))) (node (node (lf 1663115) (lf 9328721972) (lf 1044949474571255856) (lf 1663115)) (node (lf 103365905563812) (lf 1117019159478976540) (lf 103365905563812) (lf 103365905563812)) (node (lf 14698569923) (lf 114359276576790) (lf 14698569923) (lf 14698569923)) (node (lf 3514795) (lf 8191093040436098662420) (lf 3514795) (lf 3514795))) (node (node (lf 12013756563) (lf 5772050443) (lf 12013756563) (lf 12013756563)) (node (lf 855785096216887446) (lf 981886979388424244) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1144037465621479582) (lf 6125039683181291503624) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3309873) (lf 936838892513165334) (lf 3309873) (lf 3309873))) (node (node (lf 85232590957989897477251082) (lf 918817891967991832) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691421857) (lf 1144016568389795898) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047274569) (lf 118761215557640) (lf 7047274569) (lf 7047274569)) (node (lf 3342687) (lf 972886381498515482) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1409392645) (lf 1143997877564981272) (lf 118759605190694) (lf 1409392645)) (node (lf 1351717) (lf 102260219002908) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 1035940071327039564) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835801273) (lf 972885281047347212) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 647199) (lf 139646432870411) (lf 114362498351174) (lf 647199)) (node (lf 11879702699) (lf 918836583665713192) (lf 11879702699) (lf 11879702699)) (node (lf 136354476007576) (lf 122059750285406) (lf 136354476007576) (lf 136354476007576)) (node (lf 3260687) (lf 972874286467776532) (lf 3260687) (lf 3260687))) (node (node (lf 83572884127876) (lf 136347495612427) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104749883086422042) (lf 5771952180) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 141302345490641) (lf 7453223270889304653832) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277119) (lf 891813891356016662) (lf 3277119) (lf 3277119))) (node (node (lf 1279038238836817932) (lf 9150422813661565763608) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9445602264933327044768) (lf 8486484160886587736122) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999)) (node (lf 3457393) (lf 7010555469509138186272) (lf 3457393) (lf 3457393)))) (node (node (node (lf 73735) (lf 119852807454731) (lf 1071971071664439334) (lf 73735)) (node (lf 1035923583015338118) (lf 5637734428) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 990906280989769868) (lf 1008926169741606996) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 14093884496544902529118) (lf 7231799298206673846292) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1695919) (lf 1116994971498381370) (lf 8191237178713918963774) (lf 1695919)) (node (lf 12953460911) (lf 5637734440) (lf 12953460911) (lf 12953460911)) (node (lf 122610245066955) (lf 5682263782215928414216) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162395) (lf 8560172037099036901396) (lf 3162395) (lf 3162395))) (node (node (lf 13745439023113) (lf 1117019160754192486) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581245) (lf 126450682986548) (lf 1581245) (lf 1581245)) (node (lf 6913024067) (lf 972870987127537672) (lf 6913024067) (lf 6913024067)) (node (lf 3227975) (lf 936859783234404374) (lf 3227975) (lf 3227975))) (node (node (lf 14966595743) (lf 1143997876692123672) (lf 14966595743) (lf 14966595743)) (node (lf 42336097181763) (lf 918839882871832640) (lf 42336097181763) (lf 42336097181763)) (node (lf 7449944113) (lf 8191029985643268849676) (lf 7449944113) (lf 7449944113)) (node (lf 3187075) (lf 7305793446681575456800) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760605864921497911300) (lf 9060384808) (lf 118759605272624) (lf 79791760605864921497911300)) (node (lf 1342097980609806346) (lf 123151745450012) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 16040714443) (lf 1117019159478976598) (lf 16040714443) (lf 16040714443)) (node (lf 17249067233) (lf 6051252713483388846100) (lf 17249067233) (lf 17249067233))) (node (node (lf 11879587985) (lf 9060384840) (lf 999917877820375110) (lf 11879587985)) (node (lf 12819308723) (lf 136347495596072) (lf 12819308723) (lf 12819308723)) (node (lf 53332690001999) (lf 6124994647185017716744) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195173) (lf 5903651740395191353366) (lf 3195173) (lf 3195173))) (node (node (lf 119309428007061) (lf 1143997876691763224) (lf 119309428007061) (lf 119309428007061)) (node (lf 140200686117023) (lf 1144040757645852724) (lf 140200686117023) (lf 140200686117023)) (node (lf 108203214782563847118798886) (lf 1044936277747367944) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391829) (lf 7305649328194964455450) (lf 3391829) (lf 3391829))) (node (node (lf 53330676293649) (lf 9150566928849641881624) (lf 53330676293649) (lf 53330676293649)) (node (lf 56630687948871) (lf 9150593972437638709312) (lf 56630687948871) (lf 56630687948871)) (node (lf 679987) (lf 936836692818788364) (lf 679987) (lf 679987)) (node (lf 83571943604235) (lf 828753601907441700) (lf 83571943604235) (lf 83571943604235)))))))
set_option maxRecDepth 524288 in
private def p37294 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10f4247528d879610aa8e4c2b323914a2e08191e8a5131d743b6c7e10ed947a604e82bf01c11ae602f80c30d721f7c351807f000a49b23afc0c323d2053235ec0c30d721af43ef87cf0d461d7c03e800708014a1e03582c101c1486e0e7809324354a1601b80a8a3cf479c0615283819a0b8a940c6a70e3149de076846724ed49fe076846d0aee49da93ec0c30d7a1a9c03f46c38d86030a93dc179097949e602f8161029949de13984190d23017c348473f81861afc3db873f06dd49d606186bf0f6e1cfc1b95273895e483291bc161246d49c635c80c2a4df0cdc1b9526da396094a3e4c7e70f921802935c361065149a62a68492a4cf0f3c1f7526582fe04e2931c05f04c600ec03d526182c203ac13382ad0e15497e02f803d083601f28eac1c30192036c32e837107220b8a385c05f23ea1e743858251001e00148ea51f580be1aac36891f4a3cf479c12a525d8cba0dc292dc7b70e7d475e06191d7040d496606d82e2a4af1b3437151db802a030c8ed868c8e371e7438d525580d205640f38320a4a70444927525181be124a927c06903d20562926c12d02562c6a3acc7cf0eb11d963a18764a4970e841715249822204fa34bc69701851aee35d80c2a48f48a41cc52458d4e1ac213ec33704f9490e24e84fb099d4906161838ea46b036c91a523f812a09f291ec2750e261f62912c60b244948ee1b28394a4731fd4397c7e70e5d48de02f80eb038e08040a586cd0df548d606482e2a46718fc199523181fe0b8a205c06d08ea0f3c205522f80ae04fa916c2c105c548ae30984fd237148a63ea87488c5f18bc913c6510fa61f9c3f247138f821c4a34fc69f0f094896309862ea4471fd43c9c7e70f25488616c83948fab1f5c3ea46c18d82030a90fc78f0f561fea3bfc7e70efd468630782e705f11cb68d0872c8cc7186c2808662a43b0b9c17b521b821a483290cc47901c1482e307920a830306041d180f9042d482e173920a8b93018c35f87090186172412b47158fbe1c5290bc04d01154856116857b04ad484e3e78706a4231bec353c7cf0d4d480e03182672405483e030814aa41b018406191e902a1482e17b9191067548263f9872ca40f04042a6821ea40b183c17b91af0c5d480e01c807a8d5f1f8435751fb8e0a1c5e3f08716a3cf479c38351e380c647ea381c1c50366030c05386978d721f7c356468b8e061c2c34586970d461d8c8f152018d7a030a348c0c30d721af434586910d461d7c8f1d1e300fd47fe3e7875ea3fb1c2c3ce8762a3f708b412951f9879612bc20451f7821a47aa8fac07b0006052a8f9c04d227547c604f91ef88e603828f6d1e9018547ae8f280c28d9b1f3c36651e98d9a479e3e786bca3cb1afc8ad814a8e3f1a5c38f51e3800e100a364c7df0d91478603d91c78186471c35146e58f6e1b928e7d1cf018547468e88702a3bf07340a551dd8fbe1c0a042c06701091b863f086e08eb71f7c3ad51db8fc21aea3b8c6e50f6e1dc28ecc6f70405473e8e786c0a3af471c37b41ab813606aa367c6cf0f6e1c228eac14b00f6474e36491d18fbe1a8a362c7e10d89473e12891cd8d2e1c2a8e5c70b01861a5c36051c9845a09428e3c7df0d71471603582cd0466097a8e1c7f90f7f178c34ec69d0f7d47063098661237f448431651bd80da0f3c207512d809e44b23f8c6610d431fc435087e38fc619420d7c09b035d46ee06e838ea373169c8bb5191a3221cb28dbc23b0c111a7e34f87daa36b07d429551b3832e06ea8d8c613232546068c0872ca35f1f4c391c7e70e451a6e3ea869b0e920e528d6c2d3072946ae3068499094d46a630e83fb0965469e06f8522a32f194429691970fc946963118685065a19128d1c7a90d3e1d341cb51a18d421d128cfc1fd072d467616c9126a33714a48ccc77f232f1f9c3d1519583f60e5a8c9c6490cc51c9639283970d361d228c8c7f30e41463e17c91578ca2455c39246318c1618c28c6c6ef0f031f5c3c047918f221fcc375518b8c3e19d236dc69f0db546263cc87ab0e69461e3be91858fe61e428c1c79123031fcc3e8517f89661df43c4c7f30f1145f6377917b8fae1c928bcc4f3086a116a8bbc62d22eb14a424ac7d50fae1e92245c48b019a12528b9c67d0c8545c63068499094945be00d802f07dd45b61bb8352a2d7019c07d80848117019c045513387aa44ca8b4c35d06ad459e06480cd0a391ce63ef8738a2cb1a048b1c35f0cb1458606680dd0431457e036840aa2bb1d848adc7b70d9d456606980d90065455e3eb87e8846f08dc304515580da11ec205515382ee04e28a8c63f030a13128a7c48501c1453627a845ea297077c28e51498c42191a8a3c35d177545160178140810f03e40338183010d450e27a84628443031c06a821c84370884064821aa283187c322513f8a8244f623b84928113019c07d8088a277019c044513981fe44de1d782e2a26b0b142ec5133813e11ec21d51318aa2152432c512f8a7e14d432c512b813e0f44895451f88ea103603683cf0819146e28f80dd0a3544b603380fd011144ae2248473087544a623a840aa24f19441ca87e50fce1d1a892c4f50cb1448e30586130c9216542cc859b0b7e18bc33091218fa2447e3f987f0a23b182c30b8630a23704840d451198c9613ec24e84cca22f16f4220462d8c1618b288ac3fb0839) (ReplayFast.packedGroup 6 0x7b41dd53698faa18c29b3c49b09a51d8e031876323fe47349b2d2010016094a9b1c09708d61daa9b0c09901e603829afc4f309d91d4e3cf8752a5f7080497d80a4a6bb0154058530b82024c2a9adc3cb08324d66201929500fd387615882bd1c394d5e0ef810125394d5603084af0fae45740a85353807e0184073934f02964d4636486aca69f06dc052436f855e0e4c1b7534d807a03b4139841b00fd1cfe15783930e7d4d2e074843f008602a29a4c0e9087e010c3f75347807a105c2019345a52a01f29a1d0932683105c846533f809202c299ec1e10232069a2adc4e1223515562ad86530aa94cee05292fb04054ce607d9337809e44ea99ac1d3241d4cce0d381ab0242139a998c4c70a394cbe23b8522a65b189c3395259a4b2085a995c3d70c1147468e88252a6531534245532785860e8498d5325a4ee0fba991c3b5075a1962990c47508254c7e24d84cca63b05d492752d3844a4b4c931531b82060b8a98cc1b304014c5e03481e701c14c562a0821ea6270ea432c5311a48a029a987c5d10ce5476636491d8a61b0e941619230a617150410e5309830a153495a5307858607ac94f514f83d6453a380c22704fe1c041235305878a1002981c05b07dd4afe0f38069257d4c060ac92ff805e457a97ec203014e4bee35786f8a5db1214976431b86360c4c30452f98902104a8a7c2d1229d4bde2408410a5eb1b1c35852f383ce482a908d21104054bc61e792ef8902457a976c67125ad4bae1738338a5d30bdc391874707294b9e36782568d27456c34952e5853a1962971c63f25c315c42d852df879e457a96ec63f09814b6e2578150a5b31dac8ec52d785a2176296ac5390925495e0a6925703394b4e35191dd04a14b4624180e0a59f19c42915237872248da966c2032597149c25d52a18d9247e294dc6b10d9a483a946c71b04fd4a16328927f8e9e0e5a93cc4f5043949de1e98608a4e301ec8e991dea28319f48a047018e021c62350c6a10cbd49b60258084a4c31f3490dc7a90a5148563bd87cca41704440ac51f982c2477a8f3c63f0b6147068988492864f0144924431f863e18141935145a3fa100a283c1d70a0d1fce00f91448fdf024494d47ed80c649b23f5c06323cd172615d85c88e07039c38147e9812e49da3f3c2ad24fd1a2e032868a84fb025413e47e5812e4a323f0c2b924351f7e03292148faf11a48fc414b838e052a3e7c06d25411f2e0e392788f83071c93047b781224a123dac64d24151ece32491c080ff017c03f407b80be01ea040c05f010101f602f807c8107017c04144d58c961352268c64b09a1133632584cc84a3018c12840a9812202a213fc09504fd0676049819c8343024c0d0440580ca1012201c0650805029604880a4884f025c213440180ca1002204c0650811101e0328406833f024c0cf425780c6095a129c06304a50956031825482a301840a8414d80c205320a7c061029d109604b84248853025c21440a78122029a17dc60f05f50be630782f885fb183c17e44ab8c1a12aa254c60d0951129e30684a685ef183c17b442b812e10aa32fc6490cbd0ce6326833889a7192c26944cf8c96133a19fc64d067d0cf6326833c8677193419d46338c1618ca252c60d0949198632486608ccb192433247b18fae1eca3c6c7d70f191c463eb87108daf1f5c36b47ab8fce1f2a3bac7e70ee91bb63f386ec8d1f1f3c34747018f9e1c02363c7cf0d8d1dae3ef92708d131f7c34447518fbe1daa3a7c7510e9d1cde3a887368e571d4439546f58ea21bd236ec7510db91ea63d587a88f331eac3cc478f8f561e3a3c2c7ab0f091dee3d5877a8de71eac379479f8f821ed23bcc7c10ef11da63e087688d331fcc34c43cd8fe60f323cec7f30f611d0e3a1879e8ac71e742b146fd8f6e1bf2346c7e10d191d5e3f087568dff1f8437f46518fde19423e6c7ed0ca11f2e3f286508f8f1fac32847af8fd21942300c7cd0c011d4e3e586008d331f1c30045638f5e158a1e6c7530799005634c80148d2b1a5400a46938d260052347c68f00291a3634680148d131a2400a52c9866e073c15a836ea393018c8e451df821a01848ef515380ae454a0cdc1c503354b1e078804901094b1623a9290a43b183c90e52438c96490a331c6490cc506060ee8180a25301b4894513f820244fa21dc09f0875097e035825e811b019c04640b1813202c20acc06902b1446e04d911a8353026c0d441a78136069a0d6c09b0359103e036840e882301b4208515587aa4552044c04d01114b0e07e91f2a58319fc32c52bf85a248620cdc093021606c40cd520381da480a95ec2af01de0e4c16e52758a9a086a283c503241a054428386d10e0e0dca281c5050a0649d295dc05102854ae60ef853d04314ade29e821a882701b420952b58c7e130a959c53d2563077c2915161a2c2148a3a0d1f50e0f1e743a043bf8e0e1f3c39e43b7877e19541db52af83a61c2a3b9c7430ee545ae026916a8dbf1f7c36f52ad88f2117a955c09101d20104052414b821205740a552a9854a4a9e07a82e2a54b0cac17152a38136079494f46bf8192033429240c38d7e030a950c10308ea038294fc103253b11dc070529b8d2e02a294cc2c505c5479602f80c300be479294bc095241949ce0839272a52b1d6c35152938f8a1d443a78398a52301ac2c48410a51f)) (q (ReplayFast.packedGroup 6 0x4e7c3d753f38eee1292738c6570781379e73881b71bcd4fc60d881b31b7938060da8e009f273b347c981b51c614fbe163823904bd4fb692f93eba3a6483a9f4c2c127cd17ee2f785fb09654f9e119825ea7cb148c0648490a513119c1e58409251210aa9f1c063044a1a229f0c46b079615ec20453df821a1d7a9eec09708d21daa9edc27320854f6615c81d724014f5e07480ef19914f560f193d3869a069a9e8c6190cc14f3e07f93cd83ba03829e5c0ff03be03829e4c54d09794f1e2418410a78b11d424753c38936133a9e0d37701c2026c1ab53bf8bc64ef634e87d8a68b4d142005223a446133a9d9c10101e637129d3c4cb08494e6e37286b3014d4e463a7879aa6f71ea43e65377813a0b24070536da256370a9b5c109021a36ba940c68d0d491d7e030875ea3db4a0491f5103845a48fa876c05b0065426e33f8672a0eb18a43044e3f85c20d7c05682a2844f0aac113827e994b11bc2b9840292c3037c066895d84be007489d48d988f623624a8c1c723da053a4a3c5290f461e943bf87d50956129c20a85f10c5924e68bd874892530dd4176835091ef447c32f486986c24daa2f5c4990bd520d628086630a561fde3d487fa8bd7198c25387810fed050e3428658827b050c00d813c888724a42218869194a257404980910bd6254425c8835127204b424c81bf231a129a2f5c869012602449d985eb12c21bd43d688f69233140429449098f264e9a3cbc60d0f8d111e1988644888724243cb8125088e110c32989292746251c71f87a30efe12ac1f189190ada10d4723c461052616ea71fcca512ba110c34189510bd6258447bd39b0a5123661ea8412916b1bd40df44439212110c45a86588887110c49448b58f2e049445a88d90e4248249bb48d9a3420d7446c44479252111c3cb81252746391c21a89469117183c3e3444792320f7404b809112524e442de84468f2f1e5c9bd809111164e5472484490915222e3cb937b012e391c24591028f2f24244948797088632944ae8097012a38fc1f1891921da41d42308659051e1a1484d88f705b2222a876c9091252110c9bd89510f2e38fc1f18919194a257404890ed08c61964239868511ee124c0808e0103f621a2876c44d10d24db47774e3fa6f6025c04890ed1c7e43bc9ddc44d09154ede3e3869d0bcd391e04b80911c8e1154881539580aa11449c9c3d107dd4dee4848929088632944ae86830cb21e5e0498091272a4dda3bbc7850f99110e221895126f613d427887951232251c434878107c6126c9b684a88887024c04b80910f2e4d9c4a3886909e624641f184430eee1e049b684aa8f2f025c04887970ef24e4c4a384f312320f8c22153938f261e8c2f5896109fa14a28bcc4fd0a55135628284d4994b17ac4b093930fa61f443bf8793223e4edc48c8ca5128e24a49d88435092e16ec2da82cb0bb211e425283dd22f14ee61b2833ca76f4e4c3ea85eb12c2182c32493b58b7a1eba9b9c5bd26e54ece9b681bea76313cc309843509ce16d42df84f90cbd4ebe2b4856700b60f4c1f753ad8e6245ec8d053ab850e45a29d2d3a5094d4e3e279938ea7531dfc28093a78f4614a2268c4fd09a14e963c287db0c614e8e049809726ce4e8624d8795273f1e04253539d8bfe0cfa9cdc50112714e663098630a6ff0b241c7536983fa14c2222c5bd088932860f685308bd717ac33e895d0cfe254434088f71272185c9b486ef19414da62f5867d26d22572650d36f10d117ae2f5895126fe251c2788ca0a72f180c273537fa72e192c9bf87990bd6254427a8919125216f430687cca72f4dfc3cd87370cb24dde049809506ba4dda9c8c7770f0245c449c538d8c2e18c49148396a6ff17ac4a8937b194a251c650c513125218349c689191942139c30186770b7a16ec32c834111b219349bf4ca1a71a24642de89290c1a17ac4a88513272219dc33985b30cb232849bf53958e6a22d443486f3270f04c40df4ca181260254326938719414e4e9c9862d0c2e24e29c9c5a911154e462de80970122184430f895d0c621f4c3ba8444a71b17ac4a88513271a4e3e21a84e6a71b10d42f589510a2613ac301867703c619649c5c34326654e1e1a188d8994b024c04b8ca4a6f7024c04b84f1271517ae04980970bd64e1c9bd87350f324e329bdc869270e17ac049809726f623dc9b786eb230a4e362de891909e64e2e6528946a7130d841cb537ba70e17ac3138093012e4dec33b84f927161bac8c284d1128e13cc9c4538b812602440df88b5026224a29c4c5bd12314e1e9c188d910d2024c04a9165116a23dc173936f067e4e1690486eaa6f30a1c2db45eb8bd64de446c938386ba19629c0c6510bda18c29bcd3790c9a024c04a88b50fc60b9c904833ea6fb0d6c32c537b812602541b0833d06ee2362652d3671251328e14383508bd721a42f588f70126025c9b786f10dd61bd43bc918526fa251c32584d30bd219422f5c6270126025c2f588d906ee19dc27c937b128e13cc26c84d712323294651937fa42a4dca9bdc093012e192c268879926f21f322f5c64d0c4e024c04b809526f60cf419f83610bd619dc3e387e309f21de48c284d1128e4df69b984f312314dee39b865126f31834494537791b222d49bac2e7067d4dce04b809108894dc69138630a6df024c04881fb03794db609888b4a6d7) (q (ReplayFast.packedGroup 6 0x364063806b0926416487785652042098c44654fd81b2031c03694fea9ef21fca7880d9018e01b4a7b94fd29ff124c87c54fd8b2e5372a7bc41910fe53c42cb80d9018e5374249910a90ff0364063887f29ee1064a7dc4931de553e639182fca9ef0364063806d29ed21fe06c80c700da21fca7bc4931dc1537e06a80c729bd21fe20b947d1db201ac75485970aca3a6c131887e9ff706147fd54f5a182106486b54f39e8605847e954f181b2031ca708493219d53bea77841b082e4312a77d0af083242e2a76d0bf2923105c8594947a91e524243fc88d128e21faa75c021002e050297ac0372536029a7bcc1b725e937ae6f58f79036a37f26f5c1b7036237aaa74c06d00d23c540af8e8aa9cf184c32f54e5886a16d2a71c2b912a153862cb84baa9bf061410f54dd82fe130aa6dc3cb08494f7e0e693de86c7035401081a88337126c252877d230a482426781b1033608041b18338a9b31f4c39182f6a847508c31954d7a9aa338466181b319bd5356a6a8cc9036a344aa6ac1b70362331aa69c0d5018e056c10f94baa5eb029c97a81368e4b1c948d05359802600149ac54d187f636628b9c61f22e5533e24c91a8909b23fc098884ca96352c447f54cd838e1daaa5dc06900ce52eaa18c623065a50c274eceab04c63a72a65c12f0955532616c8d6ca98f1c8ca61c747268f0b641cc506b878a4d1a800d00104da40b2801c06b00ce354c801826d205d165e835832f0b2d530613082631ad9165ea608597298e019ca61881101ae031ca64826728fa0b8c84e54c980d651f482c54c781aa5304063821f0b2e5314a63947d1fe1531e034816128fa3d82a62c067298751f46cf50a1a6364282a60c32d20d552fe0338da6a0d7165c86a80d901aa41ac33e8522a0d7036406a86450c3e148a2cbc0d901aa41ac2918596a97752e4a5d8ce900d2019ca5ec15d1a0552ee03494b900ce3492a5cd4b902c2058c72e54b99d0a057c78754b784ae1b3c0a8547f8042005c09f484182be3d022cbc59702b60354063947f108252ce196821e9083165ca3f863f00ce2104a3e8da0908301ac034884129663cb2420c06d10813fee06a80c7043121060b088411ff63fac20c887ca96b057c0b08e90a96701b40348f6d1eb61064135887ca95b247409788a68b2f165c31f906b01b20354291947e8b2f165c19794ac91ef23dc3d054ada0d652b2a58c84d0262226aa57c06d2185165e8358597295b035c06a806b00d20c7c311832528620bb41c754aba436464aa54c5c10cbd165e835883d0c6e165a90dd21b0ff520ce1ca881d8e9e1ff22cbc597065a207240cc2611add165e408806b00d2165c1b0836506520bb440c459780da01ac16c83950e8a447c8c986650c3216fc2cb8832a94f05840b18e62a94b0fec44054a3a90220caa50cd1f04d2348aa4fc0d7018e0b8aa4ec26b04e63eba420c06b00ce3ee4699826b1ff5209e4208826a93701ac0338e931d0209ac6705499825e51eca4bd40b234152560358069070a0bb41945493906620841fd882ca0d741ac25e549180d6019c6a4902b04da3ffaa47c26704c64022a46c2671021522603480671e8235e40b08fd0a0d70cbc835947ea90301b40358594a0d7036406a851d0cfa187c063806d22e6522424990bf20d6520444083fb10f941ae0338d7900da42fc0348f4101ae031c02e8025002e099c131907d202e0b8c145829906be41ac7178659056600dc07284f309ae13641f790c91f2242cc233843f039a1fbaa45cd7504ce41eaa44c0d9018e01ac249903ca90f1264a42d1a9290714a43c487a0a90316bc444547fa1a251f606c80c7092551ee09791aaa8f316cc2c7436f83920dbaa3bc0672276023400c820b01c151d615687ec8d171a2c129547385da0d741a95471844a51be15d8252a8db013c045546b8906104aa34c58927cd519e7e482671f755196228946387a210eaa30c6270ce9517e15880e92401517627081aea8b707340868150a8b3138c89954578566095a92bc1cd021a06c40ae9256a8ab03c489d54538f021d22a28c5f30be216d42db842304f613348c4833892530d6c49448a380d2019c109818a904f20344138131102521064518841025e2152451c12d0256228aa27c06b04be00a4070544d8f2206f2a25c6250ce5512630a862ca88f1a1c8b154458096022aa21c5f10be6503aa03c62706f6501aa20c1dd26ed50fe14885baa87b10d423053938ad2159c02d9392a8770a042db543989fa133290ad215222d50de1dc82d30bc5455e3079156a86b352481b8417207150ce31094318d0a190a8e8d1d100fd50be09691aaa3b70f2c8ed542d8d26052aa15c213078150a688f8660a84f16fc33054259d0a39bc0d98dbaa82f13c4a0b54238fa6508639191a0a83f0be4a0ec72b0fba18c2a0dce7f036636ca45ac8b50ca1455e8ab921ca8331f4c391921ca82b182ca0a5417813e026c28984eaa82b489ca09c5a90c59504624d84a6a81f129ca06c2f928171cac3c35409806e01eaa03c6810ced50163e3869d0bc14fc6151935b81a203141714f7588ce4d6a743c09f013a16ea6fcc64d0f55379e6f393f11d0e06d46fc4de79bce3dd2a01c5bd0f9950061e59280a7ff124c22f53fd85ce463a9fdc4fd099d4fe601b807d248a1eda9fbc69f094d4fd609888949bdb06dc0d88deca73f) (ReplayFast.packedGroup 6 0x3ba272bc06b00ba37146da8db9089215346e18db1012e0584a8d43f9887a13d472a81d50c7e4c4c72b84490a9a039401b8091095e0754236806b00ba16c42b285711cb2398c03c81611d020fe473f4e6380d60174a8d8e9504da220272cc06b00ba3a847418ebb1d2e05843eb929524c5395e74d8ebc9cab13d421e80d700d2398c22a854d0a9636b472a86590396395c97a8e5a9caf01a40338cdd01ca00dc20c8e6900d6396402e826707f2159472b5151aa1621fc0349151095e51f4731515190fe542c23682db032201ac03494f7083253eca3e8e631d5207548a88dc508b2114477493131d7a473e04b82ad04ce03b48e7800f24194546a3e843d1d363af48a89313a93e0ec61d89312a2a301a4731843d01aa0084279915103523a341d48e769d37039401b806b1d52017413383f91d3553ee06c80c729f553de03380d9018e53daa85c06d2a16546477055238c7e06142604ed580d601b475382ad05723ae476a95218742527aa8cc2db1d3e0642a8bc5c10af91a7e34f8632aa170b6c0c8887f28fa3a7c2a2806d0a9619642a68025002e3a2c1f7806700da33bc0348e6103aa13e406a843d089211546e083a91cea0d7499943a982c203ac1d442db80da0b6ca44d4eb1d8d51d639582fca49753ac67442dba9d60b6c033819110fe036406380691cba12bc249854d031252ec4165063899639ba16dc067032221fc035806920c63b2c6bc8f41207a10640ea84af21a6159416d901729123f4401d826301d601ec35186c9029d418e03690be85b705e4a3f419183220094010801705b613d41f7814120c50b6e16d819101b2031c246845329d6418e036806719ea3b8c20b8eda9b5307ec29843a9821a492a16dc87f00da43e4a8a806b00d251d420b90ef20b23d842b284af2042098c440419190fe019c0c882db1b3e542c035806908da543420b90ef20b23d8484e856503aa12bc07682672042202411291ce85b7064443f84f901b2031c034805d05b636a4a3e9521082e106483183a91cca3ccc7a98f692a2e03b4133856522623c842478f19007610f422a81cb07f237721d4c87f03220b6c6d4947d2a42105c20c906309f20ea477c90a32a2e547489881611ff10ea643f9521095e064416d8da928fa105c20c90632a320ea475f5519895e13e406c80c72a2e123ca8c83a92681418e27c80d9018e01ac755904b20c6545ca91552180da01ac828806d00d23d640c8806d2a42424aa91d519091d548643f82db1b5251f427c806d2a4205847718fe92a2e44c2a90c2ad05b6099c076887f03aa1c2aa8fc62d235e0be2a8ec46d00ba075425788092a3703b413382ad0ed61d7c351800300f536a616d806d032221fc035806921823d0c81f907f095e0ea6133888085b7019c6bd947d0752064443f84f900da01a403395171ada3654686846d03aa12bc6d480670b3620240358d5500d234340368d9500ba1964a7991310c7619fc4768d31127a250416d83932a061eca6d4c87f00da019c6ca80691a1a12bc0358d55032235b46d48269110154662b28455054d545e32a81770aad53ce34386590756155a1d4c06719e9064643f819129e6433c1d4949eaa2712bc44054f38caa13e406c80d7018e124c2ab93232635064643f80672a2635ec86780d9018e01b424990c1219e01a40338f43095e44c40c894f310595456a869474aa2719641d8949ea1d343a420d9100aa2312bc49a550f80da019c6ca550d8832442aa82c0d72a0a42d2a85c06d21f154261128246aa0f0acc8f15505a5ea1962a7ec26325a552d63db924500f514fe34380d7214214fca4f909ca1434284884454380d2150c29f8ff10f823d82a4ac06d00d23d62a3ac0671b3d05de0bb947ea83b009400b84f507dd1fbe1ae81a687f30ab411287ef01520fe4358921304a54bd61d4931aa1bf0984a3a508f8c3e1902778c76908413bae31394948bf717ec2be487fa9d621fa772d41d23413b7686f9327211d3a7e0bf947e9d3b008400b815b027d39ee8598539216d33de131901690ff21fc0368cf71dc1399e012801707dd33de036887f1dca51f429c8ee290ff03640638cf7083221fc77c8ef325aa3bf243fccf710fe399ca3e84171db239ec74dc5651d3539ee0358ea904c62212733ccf7082e01ac0348e671cf63aa476c8eef0a7a3a3407594a70aca3a6c01d8e91844a098c93186a50dfe091a73dc06900ce14e42a08edb1cca3a3c0c5816100d6159474e88109ccf01ac0348ef71de23ab47338edd0a9a3a44a5a80eb298a10f422492f51dd639ec23383cb06c6131c212876f0aca1a9c9318e9ea98b0364063848ea5eb04340e380eb087a11546e4924b83664bd267bc06719ee53f49258597098633d2925c067298a33d2675c06700d6339406b80c705720ab4675924b19cd08c6118822f0d31540e2bd82bb240247fc2048011241953f60338ce929fa33840c28cf4a9fb019c67b806903da062ca7094c58a7233ca43fc0d9018e019c293887f298a53de2498cf2a9e31d848ff915b240200240a654c58a4e5312a6ec4151b195316a62859710fe036406380670926130c6cf54c590fe03640638067298a124c6bc54c582fe21fca6248199032355a8e7c2ad00ba473a43fc87f29ee165ca6e94f0a9ef53dc2cd94fd22ea18caa80c76d0e0953fe15c870aa9fb53f420b94f70b2e)))) (q (q (ReplayFast.packedGroup 6 0x1ac7da92030d461a9437f91dd055a099c01c80c7002e02c43628fed08363f9c22a8fde8d8b01ac0368fb529d2019c03495091f560a4c4088fbd03164b8c8f144ff80da01a478a8109024a53a40358fb524061a8c35286c50d5e03b401c805d026e3f9c27f8fdf07c60f840538e611bfa3ef41498fab27c6025c403844d1fc913fe0368025002e0fbc21e8455014e37f21cdc39b1c42390c0c8817702c601b40358069209e3d5c848920304ce0ab487c880309fd390e710839b032205dc03680691eae042491b949e89ff071c084816301d6017435186a90d921dac37e87cb0406149c27f94e09c430e6c0c8817702c603ac06a806d00d601a401081b70362413c7ab8e411f3a071c0d383351c420a64147901d20e6498c11282b323d93886034806d1eae01ac82790911d6e01b401082ad05720acc84393d520d1200690182ad238d1fbe06a80210fdd0e6e06c80d701aa031c03680691002071c0e281c903963cfc7828f4b1eb638841b1839b06860e3c28984929c4320040e3806900da072c7ad912f28f9200606c80c71002124a708d245240533ae131900c900306440bb80c7002e3aa44008ceb0162115414e856c99d73a7c0b18067024a01a464c818b101932662a28cea900306440bb816301d600e437d86a700f61be4357812500da01ac034806700ba3884721880d1002062c25c885510b221ac30684990c2e16b431687d90fa21da43c4841d096e0f8c1f081091a0e1a347088c99046138860c8817702c603ac01c86fb0d4e1be435780d9018e3abc710928f014d388632b806d01ae01ac7168e112406398c7104eaf81aa01b401087ef1bd53aa6293819102ee058c07580d500da00841018e9f1bd6069c1ae8e4381aa0084036817703223a7c6f581a909e206dc03686590a96390a74fc0c7002e02c422a844d1d3e031c00b80b109ea0494034806719d63a960c588269d3f06c40b180eb00720354036806b00d201740108295053a0d740d38f9b1efe3e1c7cb8f831e0a0f1c93181091cc21a92683c1b71a0d398604a822d0d1934ae01f8d0781ce029a677c6c70dc533b606a8021083f0d0c0d3419180ce01b40c88d9287531a0c89242db836e4bf20c8c19100ce01b40348d0702ee0b6c695815d0752543c20f84b900da019c6cc85a700da019c6cc85ab1119107e033806d1b3235d420f88370c6e167ca51441f80da019c2d38d988753019c036819105b634ac6ca859b02ee019c03680691a0e05746ba80d70c7e107c3b487d90c6620dc195888d263623e416c8d6685b7019c036854d1b290646033806d28fa364a0bbc0d9018e05dc24983a900ce35e416d83a9032221fa66ec0671a5d21fe03680671b2653746d141919d4a06440bf92b502ef0ea416d819110fe01b40338e6119ba3aa46768d2b02ee33ba676c0671d3e33b40bb8d289d3f019c757854d1d3e3382757c3c508da149c06c80d700ce01747528ea71a5e05fc0ea84af2576335489c8d6b1d5e1d943a184090a1e15c42bd865b0bb23692757c091055a03a43614ea999ba0ea40c880671a4a15346bc4cdd8752019c92583a9032201b40338cdd1d3e33ba675c54b0cb133760c883a919ba008400b854524ca3a9266ec87f03220b6c1d48cdd0cb2152c75384af19d53a9e03480671a1533ae16d83a9032221fc66e86590a963a943438cea9d4b019c6794ceb91da05fc41681f310b1337603480671d4a33aca758cdc9d4b019c20a8e9f19d933ae257846d0396019c2b6829d19d63a7c67c4ceb8cae019c02e863f1d3e330c675809101ce511c061833322b6056c0a74e6387624c6a730c3a9032201ac0338d491d3e33921d4c19100da01ac1d48e6120723a7c7534e618752064443f806d1cc63a942a68ea9039652242a2806d00d23a7c7308ebb07623aba75dc06d00d239840b08ed501d6035c98d8eb91d6f099c3854eaf8f823ae2754c06d1d163a7c7e74ea5a8fa398e1d4819100da42fc74f8ee09cbf0584908807a9cb31534a3e43a9875201e420b887f05b601a472c95131ea1396672c83a9082e0b6c0c880690a9a398c72f81611d11398e74e83a88e070ab43814e598752056c20b82db28fe398a1d4c419082e21fc16d819101b2031c0368e59075253b4249806b206e12bc0ea846d00ba15344168fcd097203ac404951d127a540c31993bd0bc90ea643f819105b6105c1d48e5900d63aa40bf8ea51cc613d4989951d1d6d3aa643f819105b6105c72c8e9b895e20b2731d47d1db139660348021002e3cf49328e5e8753105c16d887f01b2031c03483a91cb220b42578e629cb30b6c20b80d9018e01a472c8e63891e3d4272cc0792a2621fa72ac54d1f990ea60c882db082e0ea40bf82db01b2031c036848f29d90ea606c80c7091e3b6216dc025002e0fbc16d81910042005c93283a899e301a403381cb03aa33f21fcc74f07290ea621e887f2a1611b416d819109f20354035805d22a213d472a81d5095e0fe467884191de63abc22484550a9a152c7768dcb1d26196404b80e502c20ea4a718e7d27163b5a678c43d08da01ac033805d19e6339467c84490aee33c43eb83cb0eba395e3b6842687f321fca85819105b6454472a84af07ba166c31f83f908421da43ec863312790fe60c882db10fe542c8a88e55095e075427a846d00d64c4c1fc8e5708aa11447548ebd239e) (ReplayFast.packedGroup 6 0x5dc0af8109044215242a085071cc6388425894f3105a12bc297450787be15042a4855102ee1ffc0af8191082e01ac82590f52a0a54749a044b182ee04941ef88a30a8207b429381910ffe057c20c8109044201747318e210a5e075423684af1cf612c440488ed0da61d0c319850b0a1e1f743a7839707320d9c1b280ed0a0d14be0c8841902ee00e406b806b222641847289107214202441e592030d464f8c2b29024896312bc66b43df82ee1ffc0af8191044212c41ef84af19ae20b21efc191096222143ff841702ee057c0848221024a01ac03480670b2e20dc0c581ed0a5e1eb43a7947d20b243bc44688f907be4c4c84e92030d461b2499a8396911b01ac82c83af213a099c44643df804a005c1ef83ee910b254ca88859689630364063849303221ffc20b90ef00d64164a8a8419126a12bc258862d0fb61ea42b2902104c614a4442493582ee1ffc0af8191083204940348067126a20b4319818b0fb607b4676c7a90a61335e197893c900f04c448e47ff82ee0644092806900ce201c676818b0ffe0fdc41647ff900e019c0bb812500d233b40c58d31044206443ff81c700ce01ac6aa810900ba052c3658d8723d6039c0778d9f19ae35b47108d8f078a011c730828f1abd361e03580671aaa0ab415c8d6d2a42361a676c0671b3e201c0c8817701b2031c67684929b3b0e642988d1b8f521d32676c10901aa031c0338021002e149c2a08da703aa11b42578e7b0da61d0c42c850b098e06a468d81b50996335c6ce8841889a02c2403c067032205dc06a80c702b605746988d9f100e087c2a08da7095e52b2403c80728f90e9e3018607065108860bb806704420e9c420815f1af521061d380691e850e9e0bb8125044252ec0338069074e340c72c8840874f019c110817702be0494a5d8e591af1088603382211af2036406383a709250ed601f8109038e4a6c68343a7874e0884033854d1af50e9e03380690442340c0c88177024a06244168d7b095e14e46be4221844203b40728191082e0e9c83e90791c42386a1d3c22101d603940c8841701b2031c1d3848f09260ed422a8e5521690ed66fb854d1c610e9e03694ed0442039471780eb074e3f421d6c025002e11641f743a781ae031c00b82e3076a0eb405884590cb108860c8841900da01ac11083a729da40f486992631ba90e9e0bb82210322105c06c80d7018e01ac1d390b5206e480c83c8947a636124c2a29446874f05dc01c822100f60e9c3628565128d1b1606c80d7018e4c6c247849308a6511a1d3c1910832036406383a7219a130e224848e874f064420c822102ee01ac82192032106498c80d80691e8e042403694f5007201741e583a70d9639640a58fd6874f01ac821805d1cc20a2c83842218322106406c80c700da1a8c3a8822129de53d486984c30a9a123421e8449219a0e6e23383cb084d088635186c90d4a06440bb80690d8a130c67690cf1e82042499a90ab1d3e088429e8e7b21a108860bb86af0072009400b83ef01aa008421e844f08a238bc05381b504423e441d3839a9d3f05dc0c880691e820424035903d0d4600e4864809707964f8c6eac565202d33b636284c301b2031c0348ced24d23d0a676c0d9018e49a4033819102ee0494034818f28fa150474d90d489871a8c364817700d2017467684c31fa6052c7a14ced82ee01a435186c900ba3f440a58f408987019c0bb812500d2062435286af007203640638e9f091a10f422a8dd519da13e42cb84c29bab3c3c6838dd49d3f1aa437e817700d2149c2a585450a7219646768f0f1e8a072c10181b10fde3c02676c1770d461b240c8810919da3f5473dc1d51c8712bc0a64ced82ee1a8c364805d02951b1635186c90322105c0bb8069216a42cc79e81090d8a153473d8fcd095e1f2a362c191082e51f4859439ba6fa069a0c8c6c500da06441cd8e59217d1c661b0831e8d8b01b48608191873601b427f8ced212633b4362839b02ee0644a4a806d21f2398c0af80ed01aa01b4035805d20a21c6487b82ad24060e8c351930b1c8643fa731c025002e11241f74e4383aa4f72710c0c7002e11540584ced82ee06441cd806d00d23964676815f1ead37f60ea920e99db06441cd806d1cb2061427f806b209e523484846c58736064403686c521d2396435a46c5832201b40bb839b0d8a548c87c48078426209a362d47d0a82152472c94f30d891c66076806d00d601a47ac905121c2099c15692ae8d8b13fc036806b00d21b149a18f5920a2057c08492030d461b2499a90e128fa44c467691df1f3d1b162a694de8d6b439c20d90fa89ff0ebca4f43df81aa031c93c439b832205dc036839b1f9e13fc7e183df0d6a031c00b80b08d6b01b498984571fcd0f7e03680391bfa03941ef86b50d62029235ac06d00d23c54084812529d21b3499a8fd9264e3f9a1efc06d1bfa03940348f15021201ac7da812529d200e406a80211bd6069c19a86b51fb2074c15c870b04c63eac14583de8d6b008406a81a7066a01b49ea83df9f7a01ac0368fb5045a0acc072809100ba48fc38c871b0d4e1a3c35a807b24c61edc1358fab07be3fb42b28fde89ff05dc036806907363c54084806b1f6a04940c894e901aa008490182ad0d461c5436493351fb213fc3628deb27aa069c7de833522051b160bb8191073601b47e7812529d2)) (q (ReplayFast.packedGroup 6 0x19c0108549198e33341a481a68a93024c04b80c700ce005c3f780b1089a345a27fc22900ce152427f80930fde346227fc549032208a427f80670a7e35ac15683df0442061466e80ef038e056c0bb810900ba0fdc6c68551078a011c730455180ce01746c68d5d078a011c3468225052235021fbc6cb07ee1aea2a4c1910452019c29f8d6b07be08840bb855109fe0ab40c28cdd01de071c0ad810901aa019c0108549266a1b4436687070df60dbc10083350362069c68c454980ce363402383c5030a337427f815b1b0a0cac0e3810900ce01744028543040e080429387cb0a92357473086ba8aa3019c114853f032235ac1ef8221030a33741c9855108da36146d085490a7614cc32c455180ce08a429f81911ad60f7c1108177030a33741c984ff055a03bc43f863f038e056c084806700ba36346c283c5008e15442a186bb1cc2357496687cb80ce00840d893d51a31154616c88028a93019c06c80d508de11b46d292cf1b41150e37d86f70d9a1dac1fbc3f7029914fe11483df044206140ad817700ce08ac66e81c7293e15b41c8829919aa00fc0db80e725f514be8ae840889ff01ac0338d528457036406b80c7128d08a61ef8221030a056c0c8817701b2031c20b84ff045214fc710852f1f8208ac989452f80d638847d9810901b2031c297453f845213fc0c88419082e05dc01c83df044206140ad806b0a7e3eec7d98df30aca399c0728fa7087a1b147d7826d296914fe27f83df0442036406b80c70a7e4c6c2498545076114fe11484ff07be08840c2819102ee150c29f80e501da37d229fce67087a06140ad810901b2031c29f92030d461b2473d854925aa380a2a4d2030d4a1abc01c80a88a7f106401c810900ba37d47e4853f0aca3ea22a1c22909fe064420b817707be08840c2815b021203640638fc10a5f480c35186c91cf64b547f1422989fe0f7c06c80c7045208ae2a28492845313fc0c88419082e05dc0ad83df04420364063805d0452221424981c701d600e40ad810901ae009400b85270a72152c297822b07de10f416d85431cf64cd471d93271c49150e07580d7018e1b348ad86fb0d52081c931839105c6389c2b28e068457071c084822b0d9a1bec1018207036e0e4498d8e1e8a5f149c0e380eb01ae031c710822b0d9a456c37d86a9040e498c1c882e325ca402a115ce7b266a3b72114c0eb09fe064420c841702ee00e40ad83df28fa152c25c8229018e005c058845525ca15b2114c3df0a72149c0e381770212064403582291c1e41340db91d91cf508a61ef85390a4e071c0bb8109032201ac02e8025002e0fbc21e84490a5e150c2b282db192e32547098e171c0a119c1e584af1cf624f436586d30c661db434687650fa6109411582290fae132430a87c88a87042470c90671a0e4d4473d452f8122025c70944ff8322106420b817700720f7c110818502b601ac27f852f0a8603ac2a8854920ba41243e5807b2626159480147cb882e01ac824810901b2035435186c90ea239ec3e58e6720b60fcc1fb843d08a2147482b84c708491526075841700ba22144048549111a4c4c8454549a4c61522446c05d110a00e408486a30d921f2c73383f308a24c4c84c900f012e4f8a404c05d110a10644048299213d22160e380eb0212480c13382ad0d461a9c36491dd0f960fec1fb93649013071c0758417021201742b293132116480c13382ad0d461a9c40192010d920fdc3e54551882e10642a888091c7a15947264809836e03ac01c805d02961b2c3ffc6af01491546075841900720424035805d0aa2141c82e853f2045154607580d901aa01ac70a8e0904c6498c35186c923ba39ec3e593351c960fec71c852328e219c47274549a626403a29fc0910a7d150e20b841900720424035805d1fc23edc7fa85431bfe024407285651f5a14fe112853f24c60fcc94045438a8615947d6454380d63edc01c805d044a399c22893131fde3f1404b83cb2502480a29fc22504c6024407292630d461b248ee93e3029a0fd405e82528a5f05dc0c8822107be13fc20c8417007206140ad810900d6017401280170a5e3f847db8ff5075a15941f78dff1f5a113c04880e524c60894a008fee8a5f064420c83df02ee042429783ad0a7e39eca70453f804a005c1f7843d01d600e403586cb22b61abc3548d0700f6385472682630aca3822297c3df0442064420b841921e6141e31f84ba89ff105c0c280d901aa009401084ff09e213d4a0e8533035210ec7f090f11f3243ac25784cb24ad13fe20b8419030a056c27f832b293e00e40358fc5213e422c81780eb0aca3a4480744ff8832105c27f82d300d6099c82e90030aca412227fc419030a01ac27f905d0f823fd227fc0ed02b600e403d86a3082e0614035805d09fe1594401888120923f841fb82ad299913fe08480ed007201ec35186c91cf6149c03584ff1f6e416c0e38e5f0a7606c432c87ef1f0913fe07682ad0f824b4c7d644b1894618221efc1770322049403587ff082e057c1ef84b12a2a416487784ff1146527c84e80ed04ce0ab42b292d3204113fe1ef81910ffe105c25890ef283a01ac82c817702be088474d91090a0e157429784ff213914be035905902be5232283c5430a7d12c60bb84b10a0d143e19a81a68a1706dc0d88dee8a0f019c09280691d4912c61ef81910ffe) (q (ReplayFast.packedGroup 6 0x8ae06a80c700d208ac78b8185043108ae0348e5908a63c4a0cdc2db048a01a40508221032205dc03583490072105c20c816307ea10f41d6819b28fa3ca46ed93131a0e3844798419b887a01a4035805d09e60d8c0cd845308963c9c6eb8f031e9e08ac04884670e063cba0cdc43d00d601a41da8f291eca376c783844f0aca0244683810b1ebe066c78f43ad87ea107c1d684570769107e06c80c7092610f40b180eb00d2036406a806b00ba0ed47948451262619647af8f31012e119c1e582ad24061a8c3a8876b084a07240e584c71e9a3d8c335852087eb03640638025002e0e6e24683ef07690d2603380a100d20914a3e8d0a85b70914050819101b2031c16d841709263a9a16dc221048a3fec0348067014206440bb80d9018e0b6c67e8d051a161234710843d08923314684803f08ce0f2c68386ad0ea2109a16dcffb0cae01a4092806b00721064a3e83b51eca3ca42b28f1f04c63c5ca5380eb24c61a8c16d93131e610b6e8ee806900d63ca411282ad04a60fd43f78f070126042c9f14245814206440bb839b0692326420c84170a7215340358069048a02f405a82db02c6072c7b68f551e5a08ac2b28f351e46099c96942db80d203540108f1b03a2075c77f841f1e21091620c8417007214e42a6806900d6017416d8f131e163c7478d8e21045611b46e78f0d0122039413382ad0d761dac35786ff0d4601ec2b28f09044a0294095824485b7105c29c806b00d20174075816305b653142a88f551e4e11b411587ef1e5e3c0c15692030126471a2a8c06900d6017471084491ba2377c6ec822b08da025c4008dd285b7058c07580390a4e0b6c21e94c486930e6c29c854d00d2019c050819102ee33f46878cf119321dc41a4855119891dc6236806900ce031c00b8e2101621fbc682843d089a33ec1e28d09021606c426584250ee206722a8c06900ce02841cd81910a9a14e46878cf108da33f40bb803f01ce06dc033806900d633fc02e822b1a020ab43ff86ba873702841cd8ea687bf4774a5282528737064405083b500d208840bb812500d6009400b803908323d9479483df1e2e529c07583ef0aca10f478f92630d461a943a886af1a0e376c9ca839b1ebd0f7ea0e854f030a035406386590756085a1dac0691d4e105c7a840a187be08841da80a08a7f126c25240a181420f7c110819102ee154429f815f100a520431b84c0900b01ac0338805108215dc6a98e591a3d2106493812f116520160338da31cb234d2401c77f0d8f1e8c298455182ee057429fc0a107be08840c8853f0c6e5204a49453f814213041ef44ff8cbe448431843f7807e0b6a1dac63f014213021d9c22521bd08a61d994de81430f7c0bb8221032208a427f853f0141066e35683cb27c502860c2815b00ce009400b83f7014234bc1da843d07dd02861fb83dd030a056c733843d0456028209ad37b0a61028601f8091021201ac033805d0142347c6a38d51038e06dc0738d0708ce0f2c7bc86b10d5a1acc36386cd0d1e1b7c3a8876b0dfa04d473d82e9084a0aac0cd40a18142019c1da8d231a5a4f5c15684670aa20754699853929c1154602e8091021247aa1fbc18502b6042406c80d500d6019c02e85511c42399c6698cc9199610f404b84670796071c1158ccf01de0ab440483f7095e1db466c84250f9714e49984551830a019c6978cd5075a15449898d6a8aa3071c0338d9b08ce025c0358d5302b6042402e80ef10a114fe27f8025002e0fbc27f8221089e4c4c27f84511cc608a4033853f0122335229fc4ff07be398c1148221030a019c69784ff08a210f4731822900ce14fc66a454389c606a229fc1c70452056c0bb8109032201ac033805d036e039c69586af07ee354c1568d6a89ff08a41ef822102ee064429f84ff0a8651f40ad81850f96154408485270a72201402394c5038e019c21e844d100602e423682db19b1200e0338803076a333a401c1c7021201ac03380ef05b6332c4018cd8900b071c03580671a9a35946c882ad01de12bc236875e8aa30424063806b00ce005c68f8d23055a51f429c8d3303aa11b4257875f10824f5a2a1c19107be08a427f87cb0a7e08840c2815b02ee0424035806700ba154440284670796150c6a68d291aca0ab40e380ef23d5150e084806b00ce017402385431a3e348c69382ad03a64cd48f586cb27ae1a3473082251a420a4c68e4543808e0424035806700ba071c2a18d631a8e4cd415c86cb23d61a3473080e7044a356466782931a71150e0e38415021201ac033805d01de21546ab8d4b0c7e0e4c15785432596081a42ac0ef038e042402e8851855a47aa402c06b00ce01746968d511ad2360c0e380ef055a0e4c2a182070a4e51f22a8c19107be08a427f87cb0a7e08840c2815b02ee0424035806700ba15446968d511b1635a40e383c5008e03bc15683f70d5e1a3473082251ab634fc149934f19a51546110819107be08a427f853f030a056c0bb80c700ce017400b84670796154440287ef016210f472b86cb0296477c68948058cae1f2c0c2815b02120364063806b00ce11842468539100a35346b28d91055a12bc6948809838e03bc3af48058cae118406a8021083e019ca6a885507c621422a8c3df0aa213fa401c1d5095e03bc156875e8f970d242a8c0d9018e152664c84928693024c048809501aa) (ReplayFast.packedGroup 6 0xfac2b650698132027c06280d327fd419e0128820a0b70bcc1a84909a48613ec4845057a0ae2dd427d8b6ca0af140427e8b649a43182c690504d86a60d5404e82f2a097026c04e8354a09312148a542f385e60bd4019502f857253f2812c60f231d408e1bb83baa03b1f749c0500f88c2403607b8492a01716fc6ee500381be1472800c68106ee19da7fdc5a70c653fbe27d890922313fb603091f69a47348c2674fe58b5e191a7f1c8330cc1221628288849fc31414a734fdf8b2a16447ecc48322bd3f56282865e9d4f12747534e139c260bea7e4c1951f8b0bb41c283529f870bb41c283509efb192c7be4fc18f561d1c1cc4fbd8b7e178a7ddc5012369345e1fd8d169f6f19f47844fb589fa37ba794c78d0f29350633e8f28926b0d6c6a0868112693ece24e84cc9f5f01e40b54fad8c164dc27d5d03d04ce35e27d4c6130c2e31e27d3c6150c2e3202317c60b0c5d0e06176838106a13e7617686230c111a6e34d862c9f3745d49124f9785da0d627c3c49d18b53e1624c8c769f0718343d54f7f825e129a7bcc72b1ef13df624d8f3e9ef317cc17b4f6d84f60a927b2c12d13593d8e6e08f5f895e372249ac37712693d5ea0684aa9eab140432f4f538932384a7a8c36123593d3e3d489189e9b08fc2b446d78e921b5c0b544e589ca18227a5c0db042d3cfe30693f29e7b04bc4b74f35a81a51ea798c7870dba05aa797c1fb03e6269a794c61f0ce53c9e1ec86089e4751d43284f2186b60bb41ba83529e3f125c2534f1b8262385a78bc05301613c560fd92849c2f510c70b4f13897640fa788c23f05ed3c3e25081a509d13c2e394872b0f0a19442fb84a89e130e1431386769e0f348c2544f0585da41d2781d27f0ff924d649a86769dff460c9b3438387060d4276ed16906a2078c0d44ed5815e0a8a75dc13127453ade8c691aa9d5f11cc2494ea98c4216626ebcdd70c613a9e28284cc82870d7c0a14ea58cfa34ca486c02512193a7e01288e29d37182c30788b69d23065c9ba4d1b9a360e62733c02f003e04fa731d21d28161292730c6830cb1397e16983989cb3491c3184e558f3239463fd865e9c9b1a043394e4ba3224baa71ec64d0c1e4ff271dc365244a46049754e39a34246bc9124e318c4a1662712c3d10acd38862ce94489c3f078408c81a89c3708fc2b64e178c6238563e987230efe349a709d40b094d384611f8e0f87ba15b2704d119230e46aa703c10109253816a6c86329a830ddc6a04ddd8b5e3772701cd4d094d38062d785669beb1ddc2544def8c3252a26efc38306453776310858e9bb713f42808c549bb304c4097897e9baf53e43e94dd189364d9c8c384a49b9f04c4097896c9b4f24e41cc4d8f8932363a6c3c4991b0d35063408d40892b12543194da5a6ea464490e4d91826246aa401c13103f6200c8d54d8f8262361a6c5d11f1ad1361e30b93a49b0b0fb4125856c9b073b0c769865d1d9d35ae305860d16c135a62e093d09acb08fc17e495180c225426b1c12f026225e26afc577076935762ce85c10769356e195831e9ab319243d587d32449355e012889a9aa704c46a8c4ab1a9b502c17e48ff804a23fa6a5c1fd12d135062d986789a7f04c40fd8e8e9a67187c33b4d2d82260502695c1d9043934a691c86609a4f129c691c5ff05f122d630681311169348691386329a3f185c9b84d1d81ce4cea1a4c0eb06910fde07383f69a2f1864a8b4d1381f251da687d49d28cd342e048945e9a13018c9ec4d0788ee4f92682c1d526a933fe15a926e99fb01040544cfb88325372678c4f3287933ae08193c499bb0b0c9e74cd9807e4d3a26ac49d09a909f615a827c99af119c3f247df856e1f7a3ebc0650fad33560c18362848b0794122454383ca150a669c03f1a0d33361629138829701840a547b781ca1eda664c35b22d921fe340887e883f079420f4cc78cfa423a024c04928a9156e0f2855a998b19f48c54c97812602549ba4c95890a0b2c07049538c92192c4a649478c1e19343e349358c0a0d42493c2d30779228e2d78643060a1642446c2ed0641221630d865e90ff0deca3046bd8d7a0004006934490ab0584a7f48518bce4ef4319484181da1a2a408c60706491a2e9ac868a901b12140f586710a4120161169456900319fc33b405780ae0502285c50b1c023df23f7c61d0c2e186c6494771820603fc2aa47038c52163a2a8c5511b3d1b1607d82e28aa3543487c441f824251721fac173258d0f7e11282b904a103c6078933e876b184c8df865e875b160ca35439ba002099c675436381f202321a4c1cd02c247648fc42dba65a0e3a122c47d09c61482115c4330b6908a6143829e84430b0412f419b9d6633a48b58e98832303ec0464177811a022c066801f22bd02862bd946e804b01a405080251ec251f4034802500d602840c881770442066c79580671ec2105c7a986c51e66099c09282291ece15040c58f1902c62042114c0690336105c7a980671ec238846ee81250452062c78c81b702c62032114c19b00d2105c7a9941d09f253cc06a80c7042e01a4035819b1e5610647b484171ea6159479082251ec21b1479982ad04ce056c90183df0d45066e03480671a1900960348067014208840c8824505b6066c0128cfd1cb2342a012c0d9018e009400b839b01b2031c2498417045601a478b82290cb1))))) (q (q (q (ReplayFast.packedGroup 6 0x201c42c48819eb6204ca8c861110b2241406a80c700d601a40338021002e0dd418f832b110220f409c8219025607d46708dd704c63a027f5ce0f22e13d6ea8c8905223a1f4c3bf85011026365e49791ab026221c2459c06900ce008400b950e90eb126425948138c4e241445380d901aa01b4035806900ce148c45e850111663d6c6cb90532a1a204ca5781611fd621d41d7826721295436036832b218522ce48288a7117a140406c80d50a46546431588b32a4201ac0348f2d114e0caca865521920a229c45e850100d6036406a8523097e4182459cd5f0c5222ca27fc5bf09fd357e2bd8d5eaa332414a8c88b7114e165c30f8501117954663139518aa3b01b4035906121fe54747a787faaa372414a8880d901aa148c4958021002e20dc09f84bf025e3bdaa8cc9050c46258ca8880d901aa148c495893d00da01aca8d906121fe54743fa95190efe51ec41b551d8c22197c2bd862912b5546e31184baaa3301a403387f50ff61dfc3d491ab0a5604940f6832b0311545e20b90f2aa2b0094a89483d907a1404416551392021404488551192c6140449e550f8282063aa86c06d00d640e42579040aa17057c0ae8d348d3319341738698aa1335242bd8d74a7ef4fdc316550580da01ac9664ca386ba328a482c0251209540e2c693a499ff073c67f54f182ba540a811c681204508a61ae822899fb03a467e4cd981ce3362699c67d1a6551be324946ea9c3188c341832f29c1475615e91d4a3d701848f5473f83921cfa8fec06129e1228e31088a2a28b15ec9f091fd04a902862bd91450141540e0e38d30a9f71c24354807b000a094a6d3cda7234153e617082df01c152b633f84f1295953de02c916f027553d60f994bca9e70d849104d338c3e19cc1688d32a9df12740cb84cea20316c488054ed80920a82a74c1312341538e33f861f29c312e432254dd80b20fbaa6cc5190ab153560809218a99b46cc8bed17d23415316173812b283d4b3e2ce92cea97b126c09684a7231a46caa5cc3b927970b149e554b586fe0df407054ad8a261562811c35b2045478e8f193fea95307ec2954f439d9a35ec0af8f42a94f026c04f84eca94b054c19254a38c061814091549d8dc61b34a2d54959cca13b2a49c365162d34060b1815d1a01523e37086a4a55f184c957458b8b161822a46c4f90aad4b363148594a4d709242b4469ba4d61a6a3f7c7ef259952262809260861f0c3c3045481a9723494a5e8ce8a8fb0b9ca2f5477955a2aa41f18aaaa8e31934593546f8c9619345e1546784f64baa732c09f1cc91486290824503d60d4aa2fc3650675517629184eaa8af0afc16285b6a8ab07840ac4e6587a200ca6acc60b1ab134366868e8f19ea05847324f1980121daa698c109029934366988d0d02c63c62698c15d02be34c2a24c3d90875495692a8324a87b35ec83f8267207d35ae3078d6aa55f1fbc9575429864250760ba8328a8030b3412f53df895e4f7a9ffc365072d4ff621c85b4a15b42b486a865d21b13e167c38f8518c54fee3018fdea7e718a49c08608a68b4d1469d948f1ffd4f965f7836517614f8e19293d9823a18229ebc0cb01920e3a854c36521514e0617793d6a68b4e049a253d785e200ca9e7c47709194ea6012887ca74b0b3c12f51218c26448227fc61309fd4e2e031951aa69f17c42524ddb9bb64d3a9c0c26d04c235229bdcd7f2106099c8215371893a14148d45365976648745b14d2986ca34a419e5359934a14144d1535586ca0ce29a7cc570a0a317a9a2d02b291e358235ec0650d7948e602c813e8ccb0d9419c92390cc94d065d4850517554cfe3bf87ab094a16f45d0533b822a045c304532d85e20c82965d2cb205609ac6b0530b85b22ce246bc32f0641234646b850111a14bf6a0c92249b17362c39052fb86ca35a2971c2d925a145ae5998b2916622cac59684fd22d5238e01288e305b221f296ac36515494b4e5988505165d4b462de93b6a59f16f43174fa78c5a48947d352cd8c2a3202965c26904e6352295dc5bd282924a61438928a56b185c48052af8c3231fa94dc6290b214a4e24d849917e546068c087e2a4ff186c93f865ea447186c282849d2446197a223c6830972111a7c3c49b1f0d4a3e244848701c1347e3058d1ea5031df4253527fa43e12d293cc5ff099d433627c90cca4df1d44356526589f216fc33d5257a81612a2925d1810e413ca624e8f29099d1ee6a1487b8a48f186c24e85052446464a91bc67d1a66473c28e5227865e190a47bc8f70a55484694985e6a4071b743d64fbd8f560d843dd8fbd198947de0fe8ceca3db0b2c66251e392720be28ecc7230da9473e33e8cc5090a34ca794cf290969471e23e851ca37f01b496851af89f614aa8d6d32b082546460978d50a31f04bc7ab51218c624484330518b8c4a19d28c3c15d0a5546068c284cea2db4ea48b8516b87c645768cd853ea2a3190419884bca26314046f751138f521f0a884c3e31e7d191e1978646a20f0c141a851038ace0f7429f50f78c32308a87ac02d0062128a874c4f91d493cd60978f34a1c3033429150df87c645c2866c5bf0ce51d5609794108d131a243aa83e8a15713e433b50a183fa0e6284cd1750c61424600e803107dd423e2f88f3ea03b407439582f70bf217cc9b8508b89364fea843c5f905ed41ce2d88566a0e3) (ReplayFast.packedGroup 6 0x27404d82ed22d137ce0da8df29bd737ac73654df8c0a1652a69c09d01360e147cb42038366080aa5fc0d3019e148aa5cc09d013652e2a5dc09d01363e5aa5cc35b06a94a76312929ca96b0b8c150504d805e127c9af8d0109cd0a0e1ae904d0506416aa59c18728d9413601981a5209910b6216851109cd0bd6017828705ea4de42dd916908fe069421d54af850e0d7411482a501ea02c2093c2eb024e0be296bd3ef0b6d491623f92d68f6f49143db549b849a15faa41cc5d02622a3aa2ac171064550de271914a845f089411782f69637065c58d5295a52a20d2a16c6a300f5507e22a935ca83b2a6c0988c68a7eb2a0c0978a34a79704c450d5351934625d409889eaa66b18a4194502386ee473c7528cc506b61a04a5c9022a647172c2db53078c9a449a973d33b00654b6e30483110b314a762e5858ea4fb172c43f52158c961eba451c67d114633128f7c5bf10fd46c624293caa067172c6a05013890a11f42da50078c4a172c2c84d45883a12b429f4819a00e20646a25007a00e099c1319012a00f401c1369032a35b35049838cc4a2ff13f4a7351778c2e13ec8bb517589e206a2855c6570545150e8b8849922fd1396272835686a30a1c1aa8351023e150c2dd4f738c1a183c4d04de5a1563dcc6f250ff8226045c27450ab836e37926f1c1b70362378a84ac3af25313dde23a84109d031a04a5a86769bf7154c08085569bd337a40da81b11bf537a66f481b71eed39b67368dc09bef37dc6da48cfa7ea233a73cd129003e44ea73acdc71cf206cc7474e6d9d1606cc73a4df79cda06cc7404de59bee06c46f24f73836a3dca70cc2671c313cc601d8f30a0c309cc0414f2b84ce3caa823c25f061a46da7f5c10d029904e699d81389f73078c1a693329ecf11f4a314f53898e06a2798c26d00f53cb601b807c9def032406e848e9a0307940d347198e3234046734ead82ba36ea74ec0fd01193a6e54c897b03fa295a6cbc9a7134614044d64d5f81fa124c024848b08e611826adc6830ab933b62d78568998303ec9164cb782325152600c76308061fb600680130fd920ce6b482d91065258e4b18c01139e07d452d496392c62a740f98a0692c707f40fd897e92b70b149419134927b10d49af492f89e2144c274492b9e6212aa48ec6dd0f0d24161b087bb286d1d4e3a9857c8a13142406148fb8b7e1eca47cc43909cd23b62658f8091b715ec2ba90c490830ab442048bd83b2026c08091ee916f086410b84f52645229e0ec81a6911f017c93e440d8b121032438c039021606c4075819d291e01f242cc301061a46b241ec0fd00ce07ac94e483781f2157241ac46707961002416c10b038a0672413c1190a85204e0ea92da9017334c9a8814a900f03f429c93ce8f9303dc239844d0162007c21d471982c6058472d469387f632da2f5c8270e8d12b63bf876686d33d4c8d0423186c242aa0ffc23f1fd5017602e81ff120a17ac10fd11d0a0245d20ffc05d114e24744038e1680bb0174256893c80bb241402e88b7117a14042cb405d846207fc0ad805d2a36056c06a8905018e165c2808369043e23eca6981fd0c7e223ca4d812f125d0da60ad80d5018e0cb410c94ba84633a740ffc05d120a01ac034823103fe04940bf86930b2e258c18f836106d11a4ea8a890483ff08c402e81ff120a1a4c01287192a26165a38cc9632a220cac30d94ab11f201ac1b08365283a0bb446d4693846224140348067031207b4256951112c601ac034852b0f42447c38c8662895b2414a8a8596846312b4482405d81b20354291890529d6017411844ad906e20f42cb423180d2019c0c78f43107a435202ed4eb01b20354291890500da01ac03485eb0c920174305861327321f4488f88810a02198ca5f90ff20c23d9c77b82b9095a357c08481d302be483c11892e680bb17aca7580d901aa148c034806700ba24f4197882d1a1a035406394b280bb2414036806b00d2019c02e85010b2e52fc87f90611ece3bdc660880b0072057c0848837031607b449584ad0c361404324852b0f461e843bf911f046245c433183c50d264cd22f5c02512210ffe2de921486d317ac49541ff8c4e33b442c88ed0b2e241430881ff12560c2624c9483096507fe67688ed0b2e2164409887101b2035429187c90c52256c1ff806b00d23cb46ad8963116e202c48280671256546c0ad830906c20d9c1b4831f29be05fc7dc8ead03fe04a48f54309906a17ac82381ed024a0c240c447c999da23b42cb885912c622dc74d890512561264324880b0c220174314895b07fa15ec2bc865f24fe1fd43fd877f0f921ea48d5810f05d214ac099942c9ab7036406a85230b2e258ca8e890499db21644768597127923b63118859120a189ca884871920a23e42cb861f11f614044764859902621646ad890511da140431388fa90b324146ad8ced03f6241442c85010c4e21c2676c611120a18c467687da9ab724143089098928311bc11280a09103009448048278e5e2342409d5190c56220406c80d50c4e148c4138021002e0504409890500d2019c6ad8361065606240f6852b0f461e843bf911f2362365c4a04d5b80d601a46ad48278042005c0a08827097e3bda829c60b1bf13d6e0cb92429103189c440410f821e042425348d185ce0cea440c8132a323d6c4a0888111a20b9c308941f100f)) (q (ReplayFast.packedGroup 6 0x448f582bd2add101666180c901b609cc6dd8db906160c146d68029226e36c2003c0db04be16146e595031b8215c40e180c91b8e001c2028cc3083215ac6e4846d0cde36b4257955b23f915ae0f481eb03be36b40148db0880b0214a36804d0ad5001e6e581551b5a001c2578dc903d6077c6d895350051001e06d81551b5a372c12f85710386053c369915b0eca1aa4a9a8cc3083202040038404aad336cc138826d1ffb372c7fe8db88d73371c0ad86b91b964fb696e8dba90b310446e046b99b764db435c8db510b254aa9b6c46f08d654bc6e046b98aea09ac15d81c326da36b40ed8db101d61ae420c841b1b8236fc2058dc4a6db0aec0e181611b6207640ef81dd1b5e37246de809304aa1fac38480ed24b647568ea8db890b305846d888591b8d47f6257840690b3037406492691b891af60148dcb198603ac6de80dd0d7a36cc1368db91b763ff46e68f651b82162442c4ffd8192036c2c282e327de550a7b2c1c3057a11bc7b284af1b9207946d7936b012647aa7b2d1fd12a202547afc00d1b6e10242b893ee8d7b00a46e58cc301d6036ca3493e71b8215c42c28dcd08de41acab44029998603ac6de81c301aa033c0148dcd1ebe3d941388db31b7608cc9f49575061a0c042b88dc10c12106435e8dc903ca36bc9b591f927da1b4c8ad8dbf0eca1aa4876807d0942001c2018dc508ce4db27b2c0291b9a330c07581c32af236cc01d927100f636bc35181e50d9237247fe84af1eca3702abcc0291b9a330c0758dbd2aea370420c86bd0106372435181e50d9255de8fc8dae9ebf330c0758dbd038636e413991f50e3e4af2014c0292ac93c667988db28053330c0758f5f1b5e07946e484710052070c06a80cf00be55dc1388db31b7608cc18683010c1204848768dbf24be4fb478c86a2aaef36f46e480eb038647d438391d48e8303ac1c982730e820dc2abac0db0b1a4f9a35ec0eb03861064257846d0d7a0abc15a91e59b72453e1458db69ebf00a46618f5f1b8211bc1134f5f8052330c113846b1b860f5406e915e844f043404981c323c900a606e80c901aa330c05b82b7057a0ac46db8dbd1b7251040f381e31b6236b46d78161051636cc01d827124e1008e11c8db7046636cc0148023229e16341138f5f1b81453e0188029004651ac6e084af1b92371c242914f0ce207acaae92b32a9a0412ab9c58d28d555c6743956b2adf13846de556b855e0af4ab5556d85560adcab5cdb91b9a040c23c9286a54b03ec1608dbb254a0642ab4c5651b7d20f618a860924ee0474251452f859a03f4a9f8db1038e3a1c896913b107a36fc00e8dc9078a097c25785710a5e053aab3cd371b8d55962ef8db8aac7106ca5bc413079e36fa007c1d300c2002c900920d2426003c12b400b8012002ca5b556184ae1b3ca2d555f87261b04383830b06de4b246d683351b5e05848f58107034d4f660e395608e2b557c6d64227844e330c07e8dc4844f16346e085851b96038c01d841904e201fc35187152aba089c6dc411b82364f62ab0cdad0392557e18b8dbcaabb040c6e2555b8ec2456c0a755598ae21762aabcdc52aab14e46e3555383920abc3b55551812a0ad4900554f82de36ea945c2ad056636e49458db6aa9b11e433885390a45552e1ea9128aa93098c6dd830b1b6943b693b90ecaa8f01ac798807b1b6600d4119803d006649dc6df5545aa5636eaaa1c35f05495506018825b08253d7e8a78f5eaa6711b4a998dc8aa7f33546e3553d875e36eaa95c30b1b5919be1858dba89c30c146dd423780b6070c0e581c9038e07146e48dbd1b5a36bc23b853900d2026c08c85230a3a19bc2708313046e54aaa16c2550fd64774000942caa77177c6e5553984c2099c6d98cc325863712a9bcdc72a6b061c6dd553388ce370c6e2809f10791ae62ba91d10d7154c68aa8dc0a3a3000400591d08baf01b474385d726af4d5c6e2552fa2aa370a2ebc5d703be120429185411b8954b66dd81751b8d54ae93b8032aa5315ec1e2846f0811549e9d688d0aa4b061c90b54a1a1de105c6cf54259bca50929fccb0106ca2b029bdc35d07054b2e5f78a5902622cda8f1cd3913e93ba6774843f1b893ff60b0814e9ecb120ca81858d0062104a713c09523c5386607293f89c1701640a04dd98cba304235cc2bb04d61ae26a3c981131604c44b34cdba7de4fa4152440180221002667c97b150204bc5194ccb99b6351c66782691995351e13582731c15336e7138e1919b534d6965937a9a1f343ca508d349a7337647b28a3695af34e456b81fd03ea284256bcad703e6286a69cc991130a07ec4b34d37830e3a7240cc11f034d099640c82651ffa34dc40c82651ffa34e2137d33b2471099640c826f04e209946a34d3784d234daa91c6490c9a2e7a87bc61b21ed489e31192269a3707f468d852aaa430cbc18f480b887a202aa8ec0fb030e0232a8dc4b90a35113e22784d71ecd492602c9248aa330d94983551583f646caa89c131204954460f987cd0de606ea73ac49b025a129a285c50b1ce9543e30987f0aa1b13e4a03545d89f64982a0dc0d3019e027c04d945ca3c70ad48f54777a35618343bb4f6fa312134a73fc2e723c51ad62cd84190d6939aea0d8e6a9be337c47b781b51cfd3ff6135827304e23ff28edc46723b553ae24e84cea9cf19340fd8fc09cdb) (q (ReplayFast.packedGroup 6 0x371c17892dd06451aae4ae8dc10d7236b404981cd020e15ac9068dc7095e37248f5815b00c21b04383833725921cfc1c892b71b6116360ca895d1b821ae46d68021004e00042cd858d059e1c7c600846501c237149d986ab01fa36c435192a11985300635c895d032a166c2c682cf0e3e36b40e680931b8201842b581070042009c000876b01861a8c8ad88131b92121435580e08b1b528c2c7414d8b1a05324aed2ff0e3711d46e2425180fe001412846e784d647443f546cf8d9e201213ec6e70e3608b413e4855a64e36ea3f2c4650906121423f8dc11b92370c26587e48e8319b4304471f8042009c00080e301c21af623c8dc48d730c3c6dd46ab9b8a4ecc08180fd1b6236e46618161083241822b5c6b91b9a1af46e086ab020e009c00082f10e3e15c42e585cd0b1604742508dad0a4a37246828dc30b6636dc2b58dc48e3f1aac1548715805a097a35cc2bd0d7236f235ec6ab2ade1aac01782bd2ae6373235cc4e10d5700846da85871b8917263b9842a8b0f0aec6e6800108f24a2a2b5d56d056636d2297c1d503a2072c6d68daf1b620464000954f02b1101e0ea81d70e29101615d84af0af655821eac2c501c20b8c24294068743196c6d881c701c603146dc82cf000201bc0b081051b760c146de956b07261d041b88dcb0e7a161435393e71e310d6608381a726d505be6de81d31b5a073c6d78119039236c4000816f02b10c3e178811d061d08ee1958dba844f0b1490c422384c24b0c6d941c3856e09fa0a6c5df1b9901de8e68804800300046e240639b76479c6e3400d88da088c6e040018002330c003d5671b7500060008db500c6070c0038dcb001a36f40ee81e303d605346d88daf1b9203ac04980771b82088c6dd9327081636e46df82ad04ce00f48f0422388e211a46e683591b8501de0068dbd03c636bc04981dd1b6203ac0f58dc903ce36b49b5814d000236d40e1846d095e39ec9c593df22b636e415986a91b6e498c1458db2801b001c6e580011b6a070c06e80c901b60ae40068dad03c207a40ed8daf1b9236c404980eb044601dc6dc823b07421bdc11343a1800236d403181c327ba1dac6e1847108da37346e0835987aa0eb211dc391263501de111800d1b5a076c6d880eb000236d40e180dd0192099c1c98077044f081c293849280ef088c0068dad03b636c407581e11b5e024c0f48dc9000236d415c806303861bdc37e876b29f611b42b880771b81088e0038dcb02b64fb46e3400d81ba03240068dc702c2053e9348db0801b00046da80dd0192036c0a7800d1b621f046dc81c19b764bd42a48dc6829f00046da82b90386037406d86d122b61c1c8e6814f04c6099c6d98db91b764c6c89c828b072236c46db837101d6025411688050cb617242b891351b99053e0008db5038653fc1ef91c901da47946d94007800e03ac6d880dd0192008e9348dc6800f053c0008db504d6070c0038dc10aee106460082b91b7a053401191d30105001e0008db504d6053c0e191551b86025c00386b91b9a05346de82b90fd615c49e3414d83ba079c6d881611b59001e8aa8dc3000236d4135814d1b92053c06e800724be4b7c6df4007812e00046da86a30d4e1b2468480071b79053e0008db504d602e40a68dc908da3704234952e829b00046da81c303d207ac0ef8dad1b7a21546d8407788d223646e1402981de03b46d8953f1985008e0e181e703c607ac6d6936b1c863722008c0ed1e6100360ed81d91b5a477c6d7400783ba079c0f18db12aee36b2000c66f0002032400383a10019001e6e5800700223732006c0071b9a36b4006814f1b81003606e80db2a82162412f4001800e37346d68cc30d72000401140079b5a003406d8077000e540c6e0814d198605846d881d903be07746d7936b1b9236f40148812829b36b4a9f8db11d5a371c69b8dc480ef032400e80772a6e021203bc077000236b203bc233047203246d88dbb212a0a82014c6cb0da61c5c3b28029044608e413e8db68053097ca8185710b0a37046e5846d083247f2011cdb103ba36f40ef8dc903b236bc0068023000e37348ef8471057a1b44113870701da4752011cdb103ba36f40ec8daf001a08ec11982391b6e0d6419b89830412283c55d81c10de61d3472f82a08003330c00680eb02c200046e68007046636cc01d807b0d461aac364871f004636f401492bd1ff9008e0e181e300464dac0a640019986058407581c326da01dc0008003007647ac6d982b1056e479203bc161001a03ac0e1807700f600249f540778d72017c00681c301d649c48f08daf057a078c6de4011a54a5592006d54501b60044661800d0d72058403c8dcd1b6255a40ec81df04664f9c9b58dc92a0615c46e08813095e11b43698765080d004600880c900ee16142c48dcd1b82053c1d0c15b0119053e23780c92a7e36c406d8dc5011a14bc6de8f6501de36ec6dc832b263501de2b3912d1b89004606480db12b9003606d8cc3001a4f9c6d9826d2a9236e46d6807726363712006c4051b96330c2b885850b12161c6e68dc108de00346d681db1b6203ac8358dbf01aa033c12d9549062a055c8768db2801b10146e585851b9a16246e0846f198600346e481eb03be004203bccc31b7609b46dc83af0742004635e8db0801b37042578dcd0ae2070c0a786d30eca47f42048077001a) (ReplayFast.packedGroup 6 0x2c6e4800f024636bc01083b312ba37041b88db50af6002c6e4800f0442004c35c8dad0ad60084013953904fa071c9ab8db0801f004c1b88db512ba370435c8dad0ad601c403b80851b9a15ec0078dbd05860b246dc8db72a72541c6e2870d0eca4f84a948dc3225636fa03bc01306e236d44ae8dc10d7236b408380b5005236e416282bf02a237346db86d10af601da042c0130d7236b42b5810705a20b2c6de8db703a64a5a038c013001637240918daf0d7236b42b5810709c6370c04b8071010a37341688dbd03a64832042c1231b5e002c6e484e31b86131c00983711b6a25746e0857b251101c6009800b1b921ae46d68107016a0544365876d0d79004e1b88db5001637244ae8dc10002371c0098029044237146dc80df0a720b1415f851d1b9a36dc2bd88052a021af2009c6b91b5a371c0058dc9024636bc01080270026071c0e98db11b7a4d5c29e80cb01be4acc1be8d2a802701c46de800b1b92021412a8dcd080a12143389559002501c64ae8dc10d7236b41b88db500c215ac08382551b9a101490086bb23d61a9c909815b00260fec1fe807107be09443558db280e3056c1b88db50d7236b403081070036093c34680710116330a009c6b91b5a15ac08391eb02b60184900921323fe0dc46da895d1b821fac12b8013044a100c6d980790d57485c6614255810a0dc46da800b1b92048c6d7895d1b8215ac010857b04aa1faca9c83b39b724a8c6e2425592ba37041b88db50af616fc0058dc9024636bc01080270002025c2218dc308fa138c0708e310d7d02161b88db5001637240918daf12ba370400080df010a025404b8db71b860b2c2718dcd0a4a15ec7188442810b0ecc6dc80cb06e236d435c8dad00c215ac083801b240247ac909815b04aa37341658db72392099c0428cc284ab25746e0856b0af654e412a43b386e236d44ae8dc10d7236b4030856b058a0afc6e68db70af602548e5880486e3002c6e483b3058e36dc04a856b058236e401486b91b5a01841668dbd03a61b0c3b986bd0d821c1c06f80010d5636c41c981d30a4a196c1b846bd824636bc4ae8dc1098e138c66b8dc28d570ecc1638db7012a15ac1608db900521ae46d68061059a36f40e986c30ee6037c0058dc9024636bc4ae8dc11b8e14f418c914b1b86131c66b43b3824636bc090802f00360084013802d27e6097a18cc47d286d088601080270002038c07084771b89002e0058db50442048c6d78121023e0c643044221801636d401683b3005236e416082210ae2097a1d9cdbd076625746e081070d7236b40ea84af024636bc08f856b241a10146e683230c4e19744a143b392ba370408386b91b5a204c36987650d9a002c6da81d5095e01842b583b3241a55447af43b3824636bc09080291b720b0482385710441002e1d98db912ba37043558dcd0af61af435c8dad03aa12bc2b581070442002c90646bd92ba370435c8dad020e0afc6db86cf10251aae1d98db90d7236b40ea895d1b8212bc2b58107058a1c7c202920c87671ae46d681d512ba3704257856b020e006c01483b319861aac6e684050ebe056c04546ab80521ae46d681d512ba3704257856b0b1b15eca9c827c876700a435c8dad03aa25746e084af0ad6099c13e857b1b9a0ecc202c095012e36dc2d98dc287671ae46d6856b03aa25749398dc084fb1d8c3f6840882471aac6de8027080a36e413e802100021af407081231b6a1ae44ae8dc11b5a0ecca99858c8767024c0918db50d7236b40e684051b7200a438a8571076636cc2b58dbb0fd6099c6e3952519851aae20286ab1b7110162028dcd0042009c00082c50d7a557407046bd880a1af46e647159b7209f40918db512ba370435c8dad0042009c00086ab1b7a1c5423295330b1a038238acdb90d5636f401484051b9a1ae46d681cd012625746e0856b020e483425792ed1b911aae13e8029080a37340918db50d7236b40e6809312ba3704030856b0042009c00087150d761b043f086ab0eda1c1c2578db71b92371c3f280e10b66370c1e5842b098e1afc28e865b0a7a0dc41c98db08e2b1ae46d68021004e000423280e11b8a03f42c6d3b319861f046d8427d805210146e681231b6a1ae46d681cd12ba3704083800101be0b441658dbd1b6e0cdc13e86ab034211b42638dc90ba61492202c4051b7200a438a44058b1a037c4ae8dc1024636d435c8dad039a041c00082bf058636dc6de822d066e10143ef8dc91b8e1c143708dc50f96068238ac95d1b8211bc35c8dad039a15ac04980610d861d9436091cd024636d42bd810723d61fac12b9539002608946dc84031b6601e40448cc28b1b25746e0846f024636d42bd86b91b5a0734049856b020e00840138001044248343f584af2a7237246dc929f1b8908864ae8dc10d7236b40838021004e000407180e11b8a11dc2398dc91a0a370a091c02d0b1a048c01482211b71048e0ca81230e2a0b1c16682c11b6e36f43558db88e2b163438a4e4388ee14e428e412392ba370435c8dad0042009c000846508de11b46e68dc91b8a0b3ca6a929f01c20bc407e8123198612841d086be8b1b13842c64c018ce21afa2c6c6b9032a528c2c680291b8a36e4160800726360bc41918cc3075e03ac6d8458d8b1a372c2c2895d1b82373423786b9032a528c6d681cd012615ac08391eb02b6)))) (q (q (ReplayFast.packedGroup 6 0x11e46e68573056214bc3f440039b8a36e400080031b96008c23a807f1b6a01b48f48db7045a018c6e68077100a1c1438b81c280ff0b042c4944e804703046e28023024601fa050c123288e124a011c0d91b8a03046e080071986008c6e184c31b7e105c6e08003018237140118dc3098636fc1e280631b9a11bc03b80071986017c20180a123fe215408382e31b7a36c415f80eb02a1041e6e280c1000e330c1318db3052e4702011cdc50182001c661810701d6008c6d840a188de02844a0822d229e36ca083c097000637140318dcd0576370423780071986017c42a82e31b760afc0b78db70d8208b494640d9a45a36d2060cdc101be03041718077020e36d46e28007198654f46d880eb08ca037c06c80d300be002c000929f08e6161c6e48dc30396025c90091ff0fae36b411d8158820f195c0018dcb19b616140ba8dc48183037c171807f876236ea03bc0771b6a15c403f92991b9a15ec6e088d91b8a33ac28f84750246118205ac8d90b7501fe00180771b6a0b7c03f8dc4810311fc2dd407f8ae200040318dcd0af6370423a87cf0056104a03bc57105824fa49f78dc52a864c6a001c00719863a1c001857104aa01dc6da822127d20df46d9803b0e3637042b984191b9a01fc23f84850d46370c6e4875b106a36ec257952a80ef000c74380010aea15dc6e68dc1058a46fa001c0071986000c0358db504d62224001859b2a09000e74380071986002c0008251000609ac1388db51b6636ec94382c104660c34185830508ca0c0406090ed1b7e106c03b8dc120d606bc89c8db080ef36fc6de8dcd090211ec23a8dc90cf611747748dd8800709446e68e870b36001c6618001063a01dc6da8593057602d48f480e11b6e000c16180952a0e36f490991dd0d46041c041815b010236b40e9936d0dcd041e0038cc3083636fc978936d1a12372203bc2511b9a3a1c000928708ca0b246e08dc508e611dcab88dc31b92001c66183cb00ee1d8492d809708320b04203869101d603046d88317020e48c2164c2c11d0e0004164431d9d0e00041ac8db504420b049f48db306fa0dbc18e437d800e330c33780c086e346dc12f436f800e330c20c803b08ca3dd403f8dc30d4611f43ad8dc923fa55121acc2511b9a3a1c0038cc300020aec05a91e901c236dc001950723ba1a8c1ac8dc108de09f21acc0071986558c0038cc300fe00f4a5b40b585763a1c0038cc30002037c23280b504fa0c766e082c98f9e371213ec4190d1502d60038cc3016a0302128ce8704a109560038cc304d609c46da93e91b65094600080271b89089e11381a6800f001c6e242458b122584208422180025574943400d9b7600346dc82c1056a02540d793d901d601ac000830b1b5a371411089511c4e4dac04d92a30f9e3d8a110c103000211947439286801b0ad413d8095035e4f64075806b00be002c00082d3038209cc1368dbb1b9636ccaaf823308ca0884128807d001a36fc02d824484a31194035800b006a00f46df82459cca10346e184671b8108861c986a304421ce4113c33506dd003620b800d1b8237242c492f68443002c00086a30e724b240d38dae838306bc9ec8db90052002c00084e11b7a08840e08dbb06160c341808dad2a8e0d649f542219b7a36dc04d8daf1f2e0cdc43d41c1835e4f64014800b066a0bb41b7873d0e0e1a9c8fa9547063a36b20d7c1612a8905d623985b482a336dc0e4955080c705d407e8cc302a236e46e584791b7606bc0e08db504ce0ab46d880290016000403185710b0637046e382210d16105c6df85651b66089412991dd0d463cc40ad8161044705646d64221801600346e4800f263a36b2031c0631b95070606585850bb20c2c1d08dac82eb11e46e58001044205446dc82ad1b9607046dd81af1b6200a423c800b0002371c31f84930b6214e42b885831b92370400681cb04fa12bc6d6817502b1070623c8001038236d41338223198508866da81c1859e1614a2741af9b8e040423c926882a311e408182c50381048e24784f50925041e6de839124b902d607580b51b6103060758db10182371c0c28dba818303046d68e87005236e46e2800100de000c3e78dc1083203ac6d880e3020e4c546e484af13a9041e0148db901d654f46d840c181d636c40148db91b8a00040ad8dc72a7a481a001ccc301d636c40148db91b8a038c06f82c505820afc6e68db51b6e15d413595070e1a1d940018dc100ee0f2c1e28dc31b7e11246e380b98a9a1232001ccc301d636c400180b5aa9e0206005800102b1000e0758db1005236e46e280011b5a36ec1d7800302b6481c6e34003805236e41608db504d60b146e68575057e36dca8391dd0d461c248ad8dc5016a483c00180810836102c6df4085835e36ba03bc419194901c60e593dc804f040c113400f9b62330c0b08027001e36e40368dc108ce370c05c80c100d636d46dd80c708ca53f46d98297262644bc2258490804f3a1c0008027058a4a7a007c06b001d009e6d88cc31b72004c232800101c21f046da83a12aaa1194000852280270b3c007c7c11b69002e4ae8dc1024636bc08f8121001611bc23684671b9a37246e18dc50c1219b4aaa82448017048c6d786b91b5a15ac0838021004e00040058dc90026003c0388dcd080a12140708dc527664a8c07e8db11b72330c0b0880880e3) (q (ReplayFast.packedGroup 6 0x20748c946c1a9c2056235ec4f525811ae60cb91808d574efc316469183e64ffa0ccc60d03311a2e2ee83948cdf437c1f187830ed244522fdc479001917be0968d868baf48a49ff45d58c361264259878f1ca1164e2898d408b1b16bca1845899bf6123c2a94587826212aa2c0c60705da0bbc0d394948ad704c40dd452f88f2124a287c5cb0b69141e2dd85b509c30b2c2ec44c38f721782248c2e705f512367d88f2502c2352223dc2d9210510a6306939e86b30d6433b441386ee0d64800440d83f648420d7c361035d101e2f794270b6d0186030805f02d110161b286628807009448687b312210ff60b1887087f304ac0978a4e876703fc45b43a1801e15b41498cf086fb189428b85d50ce50dbe30e87890f3a17ea1acc68107760ee48d886748673069c0d681e509cd0c76995915e8633032c7a5430d999e0c34096813113510c364f8812b16bd0b7e9a78630859311b42578408858f45ac59c42bb88d24e9a156c09723b509f602f8267055a4782058c35d050e0bd476e405180a202c2138d32b081d09562cc85950b7e166c1da425389fa23da0cec5bb054a11fca3240438086039c0d9939b033909461a6841e84770a1c1ae82a4846f16f46ac42278c1e449a111c5a928260b6491e422182aa0bb46ef41d783e604ac6d341af84f60ce20bac61718e63ea40ba86170be6184433f867506c20e141bd8bb517e606bc16c83950e8e1cbc19c827b0b6d05d60ba8fa883870a8415386570b66117a0e0c5bd221106be30b8b02833304b49cf41758c2e18542e58c7482df053c53e812b16b5053e096812f145d05367a08ecb02be35e2091c35b0775041e0f291c68183180c3038322817f4e942db408587f61602041c623196e0c8a03fc06b00fd0206081913c80c704c4a4b84aa805316fc2db402385b20fe2009c2870b75003e21a85ba801b0b449e6400b82b604f4a40400781021762002c28f0001000e21785b4800300146dc8001055e36f415684e11b690006000800b1b6a018c6d68003000e330c6e293b3020636c43e08db88017002c6e08003000e330c0068db31b8a4ecc0818db11b7209b40e08239258a372c00795031b99003e0018dc502065592006c0030196002c6e094691b9608cc12f8005029a36e2005c0631b5a000c003846f08da37149d98dcd001e3722002d55d000500060028db509c20002002c0631b5a000c0038cc30026002c0318dad000600a400281c7001900160118db90016018c6d6800301c603340038cc300be1dac90091e127161a8c90980050106094c1fd857110b100a60318dad0006038c0038cc301761c2a011c00b00c636b400180e3000e330c07f8db1038e1c2a005c003000e00a46614001800236f2004c53d063100060018023010a024c6d7800900c636b40e98003000e330c0058001276636c40b0920f0da21c1c113408580c636b40e9800301c6001c661805f24021b340318dad0006038c0038cc300be002c0008dc52766040c6d88db923f21cfc2878dae80ff08cc876402984ce008eaae8db880270584006d3b31b61000e6e280231b82030403f8dc30046370423a800100da00a405f93771b6e00346da822d0026000c15680071986099c00595070e0a1c5c3b6923f066a123c21e8429098e0664042402980fe370c04b802900463704060c5711eed00a60098003001a36d415680071986099c01487ea817f36f40eb81c91b9244fc6d8407f804654c2009cdc700c636b423280231b8201b40018007198600049b68dcd00fe37242348dc51b8647c4009814e80ff4db46e680631b5a008c6e080071b8a003c2eb93c680c7002c000807e8047002c0008063017e008c03fd52d02b1018e0608dc5000e330c0018029001a36d4156826700fe09f40318dcd0d16105c6df8107024645146e1815188e6130a091c15b001600040a48222820f00346da8dc500fe001c661800304ce0ab406080290d16105c6df8dc700160004a7e8db3046e36c406c8dad03aa44fc6e440d982e20562060c00d1b6a371403f8003055a001c66182670052002c000802302b2056ca16407f8af615dc0318dcc80473714001800d1b6a0ab40038cc304ce00a46d68dbb004615c403f8dcd00c609f42368dc9001e371c0c292b880ff000c0068db51b5a3714156802908de16342578dc71b9201de29c913c8047000c0068db5055a001c66182670052008c6e6857b08de110c3f540239b5a3714001800d1b6a0ab40038cc304ce018c23c85770832110c42087e90fce370c6e4800f0a8216cc6db950723ba1a8c9a68dbf08921232006cdc500460b3c6e680032a76001c6618023058e36dc1668dbd001a36c46dd93091b8d008e03580030052001c661805f000237148f88dc3012e01dc6e0802308ce09cc1368dcb00c636cc6dd8dcd27ce0c1418582b10ae236f46d681d3240247fc3eb8dc91b8e555c28340779b8a01ac000847500ed008e6e2806b0002008c6e4847700ef3a1c07040239b8a000c0038cc3004610640318dc71b9a101c15883cb08ce025c01480071986017c90091ff00ee1f5caa24077856200a404b80071986017c361877326c61a8c2b893e71b663cc403b81af1b6101de2a6848b087a109a011c467012e371403580030052001c661802300c6373415884070d22223c2b8803b27ce36ca011c003000e330c0008e8701c2) (ReplayFast.packedGroup 6 0x2f407e8f408dc302f4026913b01fa3d8205ed21700de0c2c0b9873e807f013489d921701fa377c024803f017a0f668868ff71c9e05f49a98ef4817b0ac401f804d2276032c9f39217046618a40448ddf009202f418887030dc20f642da4703809a44ec062823300ce032c9f387030c524b6c188909501fa033402485650b5e12ec8a194490b6902f615882bd1c3a3efc844935302fa3ad201fd217017a022479c82bd056200fc18b8173211100fe026913b01964f9c90b870302b602246ef80491e663c346e9817d1cb616bc01f81b70976149c68e4f3981123d2479c830b21093d2690b82af1ed605cc0c38f489ed73dac18b90e483a7071c0e98fda9fdb024c7f643d9813e18241ec8e26a22b1824711c4df08fa512223dc5a908f533fe0cb92468e7716f498346e19c463f1c9a98ebe839f073c67f83370e761b840cf5101893a2fa286ed3a525ad1496292851ca12b1824830c4a1093e00ca826c2d90d9d1496292867f0ce9407601f8d1c8297052c1005013a636037c4354ffd89f214a27f5c55d03be154a7d7cdaf0a0d17ee33f88010aae17ec2a94a5580ae382c2b64a4da9c229545288a4f149a295c7d4917122da1dfc52d87a30a5213e48194fa987ba3802526d4e114aa29445278a4b07f612642cf8f4b07ba0f8c526948509f60e845294f75802611fc9bc4f6589ca446a7b1c1f5148d0ace108810484ff19243268bcc845b08b4159827e9ebf1faca47807a9e47183c0988f22992b027464a434b83c60d2c40c4f55820611e405092989e63032406e84929e5b2dec2828b669e3313f427d8c269e0750643164e2780ce012c97348dba1ba236c8214d69886e13c428884ea9a8b19d48d8867680f700e4075816300f521be04a82ab240121ae08184928e2b3c0c6b446118e2a2a346a2861b1546187454f86111e3229dc435886f06ba291c32a85cb1e5a512c33a8a9509f20d84a284715951a351430d8aa30c3a2a7c541835f14b23c6453b835d148e28d432a8a9b0976361450f8dbd0e2a52641b481ed12fa04942e58e27289653940aa90130a3935165468a831e3229dc6a28a9b1eaa0f748b8916d0efe2a8c3d1852909f62a54a7285cb1e613d561af8a591a8a29a425d8f1914ee195c32a856d25ca0a5c6de846308c2357c8aa93431ad93d2e8b884ad08393cc65468a69153e167c1fd84bb278e440276ac36f0f4214a26a2ca8d150629a41af8a5906ba291c32a8d4506c20d94551862728c2200427c85cb153e0fec7a585429a8b2a0c7988a95151a3c6453b8a3506ba291c6a28f550a7e1df488f92091daa4bac551827b26453d561af8a59146a0d7452382e707ba15b46de823f25d135165418f31152a29a45468a9f1a8a3d2e1ee90729a8b0fec2cf8d449e633c6453b886b10de3cb66c2865706ba10c47288435001e4534142828100664a3c25081a312793c7611f921c9e332a0c546835d148e193451a860f0b7a1f343c290df14d13c2e2de87e29dbb189c28988009dab186c33091930b7e1414a728a94847b0a1411e4ead8b6215a2749c1f529793a0e325864d163d397e0fa812b234247647d74e51852a0a742b693950b75389e0c5913b01f603f484e4d5fa25a357a6efc0f923e537660b78a2e9b9b18542d1862c9b931e8c3a381fd1b92467a6e5d01920fe098481f41af8caa172ca3081af0b6d3726118852a8bd717ac1cb4dc7947604ac4d84dc59c1e12926e1c47f087537060f692849b7f02641504dbd85b2287a6ddc25f27de0b041504cc386ba0d7c9208cc29b7334e48f18a8502562d8a6dbc19702dd36d6a1087469b67292417e4db1832e223e098888e9b5f173c2da4d9d832e36726d6c5bd2a25367692591a0859b0304166876294932c9c52481311765361e8b78e0a9a570394a04416f82de27b409889a49113493444489989a4706ec37786eb22f646146914d09832e04ac8be81ba9a0b37ec10b855699e305ac03c8b0a99d703cc10b4cdba92e504266bccd727ea04b40958b6099af27cc4be81311355333e3268d2099874dfc1504199825606642ff9024994b3a4c67082731d0527c6749950b1e392576306860f16592546306860f155925060f98e7e91ef0d9441948b794f23c6c62145d78bae4e62447d17d0ad522264448a3f025e25aa444c131025626d215ac2b9056a40a243dca4b03fa2992438c1b127fd216678d8a3885f7502c17d48558c0a1644188867490830ce427644b3893a14142594203838a080a2fdc1010bf50ff60e283fc905b07acaa6481d8c363d52218c43120990d461ae83509027099c9ed481188ce536a402c1030a5d1fbe0be926c81b3076c06c442d89e210b23f6c0e51e591fae0d8882c8fd3196c95747cf8c561f3a1bec67f06f91f9e07b941e8a4311f429047e585e24f8a3f0c60f20391f7e3068f0a8faf127c9fd47cf8c261fba3e5c2ef20e91f0660f8c2f0a0230a23dcd1550816117a3cec0f326b91e3e305860f16e5041e27181068407039c1014765839a3faa3b1c60310211d86a5090f88e7f35ec96190ce892b12548da47398c2a4b3a38fc1fb1b391c6e28094aa8e2f04b4747471585b23672386c7ab0f465014866852882971bec366814a8e171704a0243598d020d62384c34f1daa0bca383c4fd2955130e2e084c28dcf077c8b046d38b7a1782368c32d20451b3e30d83652476))) (q (ReplayFast.packedGroup 6 0x196426c8fc48da3005c201837729721b4238cc7190cb120f62458cbc90432cec602813114b91f7e752864b185a1674615452b88061a047844403aa4619342018b830c962e5c2958b990beb144ca0345978b96512a295c64d08062e0c3258b970bea13cc0a1864d2a46100c5c185f50c962e5c5ce852b06fe165c33894e48a5719343258b9729ca14ac0f695230c9a100c5c186810c9e16fc2e58b9b0b3a38843ec869d0bc60b4c3d3c35f077917d63269523172217d43d38b9d0fbe548c326840317061a0433c84f910411e9e32695231d4a331427c85bf0b962e6c29487a70d3a1b4c2d08abc904319342f6909917391f7e2df85cb1736167471093bd0da517d6326840317060deca91459789e610d49c784eb0942069a295c64d08062e0ca9194070fbe19343258b972a462e542898b9909f2100c5c18597173a17dc2f685f50b7e172c3388b9b0a561e943c687b1096a0514a18832d063e166ca4d47df8c9a548c201887f1705165e2cb862b0c9a192c5cb84f10e3313cc24584bb1979165e326952308062e0c34086590b2e166c2ce8569173650fc8aa929c8b2f193458b864d147617e42f6951f02622e4a201c64d162e19345c985f908061c8c17c81311475100e326840317321d1c3d18ffd0c9a100c5cc95230b2e2e747528361072e07ec51d44038c9a165c2018b9c8b2f19345c985f70bda193c3f086310b2708fc3e9877f1b89100e00b864b0c9a2e5c27895230a2623242fc861f0b2617ec25c89b1172a3cd45c9434d8c9a192c1ae8b96827f468c29840c789e213cc605406b93b2144c4ef405d869a06aa012c25b2535008608d8158802f01ac063832d0042009400b8820804301ac06380210b2e13e402e80251d4a0ddc41e40d7a18240fc2bd90d8818f031c48640d5825e3b92063c881004a447447f87d309321dfca5884a680db16f442840699d42339c1318e9680cf126425a4021897222ca00bc15b11fe009448080c700da01a40338021002e04fc6ab888d1e8604bc95c88a280d7213420180d52466527c9d4806700d6532474f406b8fbe4ea4426802100d6057c0b088e301ae3afc8a98fc680d701ac0348f2b1e65035e9d4806b2022098c81840d580d6019c9d480d7018e0b8c3ef84031d3e01a416c80d51a1e51fc38c40d58806035406382168fbf100c83345a3898e10ea201c84d065e009474f806d00d601a42d18f4d0b3621f431485990b7e100c1b0933505da23141b287df1221100e3ef840290fb213419785a30d3716c47a645a3909a355c197890d004a21f434d9505120e168c6e686150fa61f64391879f05ee48742fe82e5118a333c2be8c010afd333e2df93789803009477589070af6100c1b08ca28d37166c74f884d1aae0cbc486802510fa16c416c86290d360bdc39587dd256a18b234dc06b00d20b942f9869a949b19fc8c548a39cba3b1c2578ece909b228c4468125109a24346ab8e1711fd228e034806b063e0d840f68e9f109a2434012938d1201226e2608f42911b01a403381892902419a426c06900d61d8c7ce8025107b226c462890111fe21341b447df80da01ac39fc5cb1c611c0e1368d5486af181c830828906ad104e1ad83772096104a370c197121111ee6d1951721f5107e9f7888c85f7172c45142df8fbe0be42fc85ff1be90b1e119856882f705ec735425184a206d40d98e8c84a300040d88dfe848b2a4454485051539074e9a98fd082f737c40db81b11bc102f682b8f2d16dd01368aa85b4807f013489d80cd007e091496f8566807f0224026913b01fa033401f80cb27ce16141198629019203146ef9217009208fc033856707ba02f40bd94e1065e489c8b994312292194c32a817d05460a1ca3c852326664dfc22f84eb064651bc17281d3058e293430782df170a2f745f38be904a216f424e86b885bf161c09882fa84a3376c5f841d383a63b0c7e58f3b26a638a20e9cfd1072641f20bdc04d2276032c9f3803f011216142b3862907ba377c11f817b03a64c9418082ed06220edc1288bcf159e2f6c5c185bd0b52333a128c2e504a20b7c5a3847b15510b7e16f8b9d181e0f6632685bd22ad0b7e17282f70e521cac3c287dd05bd094659e8c1b15be16a470241d382f6019c02682332276031406593e7007e022407e85850ace485c31480bd1bbe01241f593810066389c9f990950242074c0c382510a16284c2d48a6883a70c8c0c68c010976453427a85b30ab21954151417b83a6019c02682332276031406593e7007e16142b392170c5202f46ef804902f60c040c390ed0c12048428582510b56169c50f42519ed23fe472993531df1074e1198049009a44ec07e80cb27ce00fc2c2856700ce031431480bd1bbe074c7e88f4126a638ba0e9c04d227603f490b8ecb02fa433a05ec315212a20f201fc03f017a013489d921701fa377c0248e4121f23f9c0be93531dc100fe05e804d0092485c89d80fd1bbe107c01f81871fe239249a98eee807f013489d804901fa38bc026913b01964f9c0339217018a08cc6ef80e301fa18a401f80bd083e056c04883d91d1a3fdc084846f23d607340ea81d31ef609447f943d98122485c6ef815b009a44ec07e80e300921b8423783d88dc3071c8f581091d95107e037817b02fa1cfa128c31125b6094484a841f0d7e0d0c7e140bd809a44ec90b86e1030e) (q (ReplayFast.packedGroup 6 0x16541e78fde9f7f33742734007800e16da7dcc5a90b4e3ce27dbc11724713db612f82c1053d3dae89985b49ed30c0418a818e9ec31064679420b841606227a4cb2106ca2cca7a1c64d17653cf6195837902aa0c7a79dce9b03e607ec5014f399552284c78d8ade9e2f3c5c1514d8f93aa363c4e94f2d9af63b340b18fd29e57485ca36856e992313ec6484b05a2da2c1210ec0cd01ba0872787c627071a146433b4f0d826210a277cc4f10cb13bae06083709dcb4f2c57d4ec3819243820c9c18b060e064a75ac38b01c13a861e78fd89d3f0c1418b818e9d2f148c0f284ec9d0328ec0fd8b989cd73d040b08d7883d707ac0704e65a80e121443f400d84220032440c4f11101048e1ba81228b2318a416285909cc30bc4a524939a43a24e491d45fb8cfe17ea72dc5bd2429394e65b83289c9f096c9664e498a0239068cd91aa9bc30dec6f047f18c921fc2718c1530065384e24c81311c2538a6089813a9c4f08fc7b64e1d8936495c8d04e0589ea15726ffc7c109fa1414610440784f6101a6fac6872855173e2e685cf01c114ae29585b49be351342694de18c4e0cac1ac4ddf85b22b822fdc5fb0ce5374e16c81d69b9b18942e5867a9b8b033406e82169b8338bc864843f216535a633b90490ce9355e21a850e9aab4aa414f4d458e4a3cf264acd4d2821005e00b8c949a1f005c84a4cdd802e4182209c017082517ee00b85fa9993005c6a24cbb802e408a2c0c0170b010d6600b83588e13005c3844cb3802e47c264dc01721d9009e00b802687ab005c1ea400d802e0032141c0170505300600b93f297ab005c74049d9802e46b2493c01720b5244e00b94f89223005ca6a48bd802e22f2486c0171cc9241e00b928e9203005c9c042f3802e0bca47fc017288123e600b91e891c7005c9bb48c9802e4f02462c01719b922ce00b936081c3005c0704033802e00ca451c35d1f8922360fd9346907b3534a3d4725826204b44ce463986ba18e238cc1f307311b466e08558826b07ec2de81348c730a1c7e145f18a264e3a2c9c13106d114ae8aa85988a234e5c3ef44db83e604ac39244038b7a49821a7d33309d50d3679f85f11f590d0630194491c464c3a144c5bd1ef906961af83c080d717446a04053802e19241a6864b185e244c2018053086a16ec14483a107da0fac8308033034a24f2029c06b08060d440298649069a192c617840306820d0e21a8012868319241a68c27183a17e41a08c391692538438c43418c920d3460e85f70bda0d049d7859b16920d3c53543418c920d343258c2f0682307427885110bee17b453583432726166c5a4834f82624fda1a1c649069a192c61784030b76141c276834f20e90d0600b8649069a192c617891308060d0421a938f0b76180c30383a105120fb484a43418c920d343258c2f09e2100c1a0868327050d06324834d183a17e42fb8c3906824ebc2cd8b490c66164c7024341869a192461c864b185e30742fc85ed09ce29ac9c9859b0682547c5a443418c920d340988b4880d719241a6806b186a30741a084f90a56192c61785f70a521e8c3bf84a507ba3804976834309be16d21a0c06b0c92192c1a68c2f0cda014e245852b0c920d3460e8c11080617dc65e834100a60f7425287830ef2445c1abc4230025014e00b86570c920d343258c2f1226100c2b68cb30686137426d83571976014c21f8c9a86873e7420143418c920d343258c2f06824e4c9d784e68683100c31c938280d70d04295834d0c9230743258c2f184e149c5a4834329c201aa1a1c5f91e690d06324864b069a30bc278852b0d06100c2fc8c1d0da20d0c1a08b491ad2003c2c48c2709721c6679a89de8da30d34324864b185e199e2788e608a570d343248c3916923074324834d1c2e04c4535434d869a100c333852b06a10d1600b8e870d560d141d0466d89e610d40078fb909d5199e3338fb70805199e1a684030cce18942e585b51166137c335c2ed0c11199e368834d0cce19b4334866b0cae1c62336c34d0b6a5394462466b802e0d3433388c90da23a1c20186690cda1964839883d068b003c1f68289068a4252295c66b0ce216d42db84d70a55199e20186670ca63c22333c34d0cce53944514667802e0d3420190731d0e223433388a3271e003c1f6860705124252451c34d08063c3c8398e872122228c02d8eac919312ec368c34d0a2619fc27885970da22004301938f09ce23162d89392916718942e586d10cf5228e00b906111f200ca446cf090805220600b8513282e17ec3ef487d8b964de23efc51321351aae27986588a570d0432c434d869a4de4201434d8c96100c2958c2d070a0d32295c64b0b9630ac2df859d0a550d363ef84030d5607941438403069a0d52355c6ab246d1f7e32585cb0b7e1f7c752852b1859213629e8d408d57192c3558c2d0c9617e4a708c1f182a275c79a8b408da30e1420146ab8c961aac2cd859d1856172c026929c8d57100c667852b8bda192c2958bd50c9e1aac16c8ae28a57005c20185ed0c9e192c340835b06ee52e4295884d0a26146428b86d1185a189c33a85bf0b96174c61580e10b3a1aac10a8926909b14ac201884d0c0a19b46648851820e16d2426c64b109a1b44616852b08060ddc1ad86810bda193c33a85bf0b961214615859d0d560b4c8a583bc909b14ac201835b0d02) (ReplayFast.packedGroup 6 0x1e9ca23920d0ad2361c2d8916f20ce18a47b581ad041a0de41d285cf0b320c5c005818900d9083634383bb042608342a385370b9e3b347c990ad1a722a123cec35f054e1e741e047a78d0e0dec43f8e651e1e1e9c8f14db786560d7c2b691f5033a09ec90683dd0ad23ee431585b120ce18a4925828f075e48f431987d30e5e1dfc91491f11bfe0b9ca118db7067d48f62b6916f035a15a431585b11ed651bc1ee8fb90c6634843e9872f0efe48b491e830120ea125c2528e918b7a3a4291ec629027a18ac2cc89f11eaa083c12a84f92479492e1af8687247f0a9c3ce8055077a0bfc992435986f6189c1ac523d8982155291bcf6b0e7d480e3e9877f222e480a919cb4b2826445e3ec869d0fa61dd488b522d8b7a48b270ac131288638543164e9198762e847488a6c8c4b0df42e586250a1e1f7ca31522d969614fc5a752298efe2ab45548aab21be2aba90cc5bd0bcd406607d82a69af740646bd826d20fd48563268acc80db5094036420f92fe28dca658a848413082410791e8842b083410a91e8a42710d4a7284f30026141c24280dd069d48461ae828703391d0621a94e5001e0a140198cdd26be4e3c08f87408f6f1edc6954e8ba2de42441f78cdd1d15483e32b82a6a41b52bc903c05504752e8e5d091711745425684a85689bff286429f8a14869b0d346ff520395d614fc576418da66e03e40c6484190821eaa88bd1170da647f621191fc9ed7160c7b544d789f2135c1da91fd8b7e16d28fdc64d2575441e9f7910684b34fbc86e8259000d23ee47d85b6a3f34fe456951f58d0e3be28f8cac10a7e2b12274c4f109d1055e3138156a3d70a140ce51158a1e44546e640d1813a026406280d129690d061a085baa3d33a1c8f151e7871a3ad28e4c539120e0e2c4004157871a055c194422da39247ec11651e58736353c1308d66a3c7174c2e880e0a3c309ec8eec4230b75393631285cb0a1e39348b251dba3b629ec24e8a7c881b0b6420651db8936126454351d995d616f4316862f0fa619342fb877f094a2b028ebc435287d393626b8e4c9cb30b6472c51d58c4a165c88a850ea3a714a4889d1130bc94746325864d13714536483914ca39b3c9c2304fa1896215b27b6cc5b18c63d6c6344e0787f63e826f4c6270646493c33b4d059eda0f442dd46bf83ba19da0f1c1ab03c6079433b45898b121afc6f48e06896349dc25845898b12037468251cb88fe0d3a16dc0dd05b5470624285069e5f2eb46d48a3e8be3144c2f8866d1e5d06ee0f981ba9fd707f409f4bff97fe3fac0fe8a9aa36b1ebc1a691c09fd727345ff8a589fbb16fca72471583e61c52688d1b512f905860b08d1119f13b5e6c48fdd02c63b5a703cfeb042e157210ec21d1c0d3abe75784609f9f33742744fcd9a4a3f3c7e643db8c0e0f6a8e3c0cb019a1762350c6490d414706324864b18c946fe0178e8aa29f181c8aa914f081d2ffe0fa81f317fd46d650281fb139946c634186449f9f105c7e74f959e76272a774c64b0c9a2f02745c43902fd39ce0ea8f94898718642614e69886616ea1c4c099013e031406983889bd311dc24749f1a35a535a0b0c9f102c605847344ce59bd6535c20b8de9000233940d98e729d133ba476c4ce59d12105c7454ce399c60984672518ba3162b92877d0ef1b3e106c8854d11aa1634428d6c17b04c6378a2e4c5c90d85468e8aa93c70b69462e2808ae8a30347149f483b8a197432c2ba8577218d432e81c85732089404621390ca80db25f40368970a00b45546a1c5830b691c0e38194c11a86099c8084703a0621c0c8024b05961e2bf45828b12a0f3039c8eb5023a0f641e420b8d609e334b7c8114dff9ab22c0261ac47510d51f066ff87c11e3230d28bec313031100e601c803700011ad6075820688f71ad423d514fa29e13ba811d02321a545ae85f94911af1455e97b93c71a8142d68ab90b4a27301e489c51618b5e50ca8abcd7b082e43028a9d4010649453e97b83daa293480c0b5514587c63d2a89cc3e3025a108425684aaa26f0fec7a548818c4e2202899cfeb19d544be31387dea2030bb42188900a1db09b42c04871a8fa21c48d050e5813a02649f850e1813a0264152509b8092352284ac62b0b6142265ac8b3d07f62d7a842ca7b15020fec52f506780924ce41534f71a5263dc2830c4fb0a51416e16c923a9e9304ac17e826d02d5373e6e783f9138d3cbe30188009a8b3d245bd47258e4a351451348c99e5e23222c8c3fb21890b0616085908d33183c34c44b38c3612ca1a5c605069501760f1805c886313cc2184f0f8cfe3c3a35cc64d0d7106760ce85b681070cb404147098c9651722c0c05f23c10d1e1788580855b0d1c384427d80ca0ab2076c0ed04f9412e07795529a9719348ab4283a9760a0a493d04b124d23266a58a308697181c1a5892e88bb130486b4389892611721c3c389070e23227b8d10117cd37de2ce85a9143937ce6f585771bc737dc6f18df31ee1412610880e09e2f3c5c14f4cfb82623d5a1a5c5130696200235ac6b519f6364a811cd79083242fa801c6130cc10d361a688418bee12920bfc4f1108105e60bc817f07753fe606d90029fef37142aa4ff38c2e18545b44ff1a8d64be43394fdb87d6159a7ecc6710ab13db62db85bb0ba210ea489d3ef1ed91e9e48982150f4d3f4e08e83229f97)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14648f145d58a0a17528bfc5cb0a5545e606f92829fef4bdc2088f771fed03e60468e9d01f2356a88acf2708754066963901901194406046883781fa20da161c2c3198921ee43d81f503e62f5a87ac623236138ae7168cd1082e38aa86ecec719d2105c76250ad93be28241fd89fa900b20144ec508fa5ee4f1c339508b88f23502824c4790bb13dee313837b05c2501a738c6531ce139de81c846d208137b66dc85c10619190e2d7864284a309447bd82511bda39da817c5bd0e193fb6a0093a5198914ee27e853a9fa749ac0198fbf849615a212dc25b04793e4e124856c9ed313f48cd94109ea313cc0a14f459e8a45e2262ccd7098a04f47774f45a33250427a1cd850e813cee7e9860886df16fc1b74f2f8c461a0c3214f2da43e37ba11dc131274208ea790c13128224634a8a4f0189fa1fda77cc5010fed3bae306860f16793ad68de85668fef14a43fb8dee9d3f3a7c31192551bce4fbc86e8fa10ada003c8484eaf8466437274fc623005a3a4686e87e49ce746943428e7307753a2e12f90f506e139ce0b895209ca70fac1f6890088c30a4c2304e3198da04c454f4e2382622bfa6ffc4f90d7137d605681049bd30d7c1ac4de7a4aa47149f3832301b605626f1c649242936fe757848a9b6f188c775831e9a7b00b41778de89a73470c9e84d21832e2dca684c19711a10dd64f98c6903ea2a0a041c2ed06ea020c790451d9cca1474a034c43a202343a61dc61b0a0a1a82091c2ed06ea51540914ba38c925222526c2ed19451c2e324870a921b18742e0890c8f7345543dc8460921b140435048b7a71e10d431248698362490a41ec629120250a4191825b1c611e7602491f308c703f4231418d831a063a105cf0f0c4e47220aac155041510b627a94a7085a038238dc09d1b7d18968e085b48c0f10cc01945999afe1edc71a4387a8222d920e8c1d11ce63c020e8c1cd03a23d121c1c1b1211508ee0cb908a815f0d74143823b015e02b4734809905e6249c1c1838723c610bc2dc4589a2fe47f4a1c453b8a022a1a29bc27b0b7513de3e987dd0e461cbc3a7887084530bb411444e98cfe3c3c31391e30ce6518428b8eb489bb07cc684422999463d4411444079c760d9420344b18c921eba1a6c0fd091d0c56097883c855b19fca6c415785e2055a140c3911e75084e0e68fec835b037c7d7419d8c361c6a0bfc09b0559010e0e2804282f7172c526414f90d245e2036c09b013e13aa027d095035a18ac036856d212245bc312850f07a22434a6e804f0b9618a425d852b029e0ccc109414f8c523da474f911480db01b40bd90950ada45bc31481ad0c56053c32a86570962130417285890339053e7dc806d02f618cc3e9877f0e5e1f540a7406d835a15b469083dd1f720c5484a817b0c5613042b6916f247251b40d683331a4203447dc907505ca0674745817f00aa0a04169945705c6032407f81a700d90a060bd862b035a0ccc2b6946d1f7218cc3e9877f07ba41fc6bd82a1069a16cc2ee90d882f73ee40d68d210c6605ec3e9877f0ada0f743ce84dd188613dc24e85bd187505ee7dc81ad212a15b4690828128ae0b8c07f853705ca181c9eb80f501c603242b4933902b618cc3e9916f07ba382c0ce81a702fe13a427c853b051a16dc2df8585076a05ec53c85bd0f3914ee3148ef9054a14ec2d98f690a5514de1ee9075062b125c3198d390fa50a06140831505ca067631584bb091606b47dc86330fb61ea43e9877f0e5e34842b683dd033a2e8c27b85990c2e476479785bd246614dc45b4315a12a122c0d6862b1f7234842b683dd20ea125c25d8c4317450a0669090950ada06b40688d3d0c52181c8b78e8b1c1605fc02a804f086e0a8414085b30a560c0418a820b2092062269ec1ad212a3ee431987d31a4215b41ee9075092e34e63ce8c438c661f743a787d30efe182c32784a509ee166430b91d9267e16f416c923b1885348684a856d0c520bb490393248b9f0f8c2e74cbd921a3efa5d1ccbd1a4123ee8b3801686a70bb4729835290831b4c8fe84408f3b182c2e78d591e861eaa20fc62706ba0e1420f8fc28b9f182c2e787d30c5a17b484745cf8efe2102255c5bd187906760d68fb90ada48341ee84a522e217fc0ce84ab0a6e2a3c78d8b6c8b3316f45ee44f797ce1f743a787d30e5e1c8c27b8c5c8a6f4d541b2827b11f513de5ac8a7b10e22ea226ec53f22e22d9470a8a868957290470a8b1c833b2cbc70a8a50829f15b490683dd0c1606748da922d029e09ec748414f895614fc0a784d782de25da1d8c5b51c4619ea1d7c0df23750e6e1cd91e51a790e968de856c868f4cec52a417b82f6379ca6b902f1bc50b86996924f063d08561958df4841f182ca8741ad841e06b431584bb0427122c867406d9e5a01b2107c5690c5616c4314835f0ada0caca3681ad098a0f747dc820f07620a9c319935d00aa0324992834706021c0c901420f8ada48340d685690c5616c4314848b06be45bc1959239098a0f747dc865309ee393431987d30efe084c1d782e126ba0a9413d821520ea0b94180852b197a16cc10781950c661f4c3bf872f1a420cfc2de8ba2841f13bc28584d7041d08563e9877f09ee125c26e84a50a16445c536421386be48fa106c21510fd06b674387a71f7218ac6db856d0d0e1e74170835f23ea067414782d31d0e) (ReplayFast.packedGroup 6 0x40e4237810320560ac42df80fd1a92017c07b8e0d006e02440808fb101c603244288d0b0d4e0b7438e858100f6056c2468c7fa4163a8a38ec56510250b760488d4900be1dac38e86bb0d5e00dc81593451ffe0b742c0485182023ec40e581c520823e0429c885098db27bc0fd897298a316fc02648d78c4e3a9419488d7249d1f5e2d787d6980718fc84948d78c46235a5e5d0911f252df61d083eb1e852a7e66e8c0092bf0e84007828527620fb466e47d78c4638041f68e530c12343c16387d691a3188432047258e4a274c52f812b1679223e50a8aad0256262a140c2811f2920360f38cc28a4b238c00b8524885f10bc95685b48bb347a42ec47e9a9d21c848c2920926ce47849ba435196fa0d445e5863906a22f2c4af87e90b7a0bcc62847e9992619247188a9f0b7231b2330c3610bef0654a3945eba8ae3c5a2dcc2df1c223c8a290c5f70bf2503a1aac80d0a4216e21a8c35506c2392c54f8b7d06a217ac6848c8886ab0d545be82e70c9a2a7c2f59375032e32246e4835186a2324c19a895f0b7a3144302c4311e8517ae5be873122f638c48d043559eb2300c5be860f0c9a09ec1aa8a9f0c0a323c78a81fb0b7a17ac6288197001e3222302c3511926189c5be8edd100231fc64484f9093a065c46884ce86ab0cdc7ac8c0306a2324c3138b7d153e0d5464781fb111e31b21aaca9f06a2324c5be83551002322463f84f9093a38c46ce435586a2324c1b08edc86a33d6460183650c9a2df43078a9f23ca1ff471891a10e461d1c91d86510fd2177433042df8c1a0b7a0bfc35f19460a1c9bc801306a239a430283551c7e11fc5ea913502fd24d61af828726f2004c1a8893508fe471c89a8f1691a346244684f599eb231442de89291796392e7258b7c9eb324a45e58b7d18fe2a7c7ac83dd00c631b27acca9f0ada0e8411f8c89243a065c24e87211b4a4614744c27b23ba134a725ca9f0c9a0b9c6e4d51318d9333628094a8904303ac96c46c9a38e02320c0c1810d061554a7091a50c46371418c86c90c810606341855309e213d432b855503da331c30f8ea520a245046998ccd23360d841d1818129c23c2417f813d1b8a22cc3049449054e15943b08dc900a63bac1cb92850e8e16f43768a5d181220848d98b909b932f3c5948bd11b92292a6efcc15168204c45314dc982623a2240ec50124362072697c6b319b1309e1e3843f057649bc05341eb88ee07aa612cf5d0c7e3d62611c1f50a6130867fa8fe7083234ba60fcd03062e35222acc4c70a350e7e3438657073e1562609d071009d301e9c2938697a70f741d04b958c423f9259fc6511ef218ba530cd9101a9249e72591a085e736141ae8343050e4de40098e69124e0bcc92293ab26f6446c600412389320352041c62301061a14196812323492756310864292070a1c2b69211001e48323dec12f1b9214ae391877f1841035659f8a610f7a2f4c1bd86270a5603545ca8c07082503562958c230f7a2f4c481832d065630944ea861501aa304a481c7bd17a629844818de8980f0cac1ad87c495c304ac0fa94cc94c3304c5308c2702622b846ef8c250f7a2f4c098805312522e541738cdb2a26307c2de8f51180d377e2958c230b421ef45e98e3912522e52610c2f90bfe3dfa3dec7bd184e14ac6118c21184a18542ce862d0fa61c8c2d88569047e487431c8b949843377c53090f7172a075c4ea94e11842304c0fd81311b4d43de3de8639184d1ef62958c230f7a0d844198ae08f7b1ef45268b948f8b0bb488383528f7b14ac87b83650f7a19843fe91e514c11ef629585c118451c9e1b08a4c8047008c3e2452b8c5214ac4818b3f0e4e166c2c285af233630943de85bd180e36142e58c27244a448c3e983610e4629345ca921d047e15b472983eb06520c8411e830f00651ef629587270b3616bc61292030f7a1f5491285cb184d481e3078df8a40714ac2df87270b361782833d0670ad91c9e29585cb167e18a44818c270ad249ac2b38ae1047e092c1ee8727180e3f6c7298fd31826343c60f9203172a300409093aa8e4f10f43938c250b1a2f4c2d491d9172916a631485a88e4f18a47dc92fd172a16a617693248a5701346128ae10b524de45ca8b3f0c5214ac1269207047e487497e8727184e1c4c93e827505b22f4a903cb3f009a30942b6804f07ba53946098c1f240738740988a60809b01346ee51e58e9e1cac39b8870a3c730e45ed836517394156a498b28a05b092c12480329bfb04246fe4d4f8c460cca135c5010d9d09a6135902d1b3209a46a7502d84e6099c82a426ba12e359c135902ca08f289c5148a2d21be28aa2c5c2cf208e0c042c54e9b80ca025c233920085bb03bc95581f305b90afe32b82a5054e0afc362428182b63a6c14081f517f934566bb8d7d09963452107c649041d476616c8938880b1ff420251c9893207028e1c4fd032e197c3fa872f0f2649e419f51878a02126440e927f0fea1fec3bf87a9230e46aa7dad11f1f69470613182611aea4ce483d51bba2aa3ddc8de845aa36b1a1c89251b1847e352a2c4c7d30fa21e4c88f8588a337160c9e3486f81d221ba7b2c35d05da0a1c009860927564dec7b2475ba67648ba364c5af0bb11006364875b095e11b42008e7aa333112c32c505183ba077c752501fa0a2098480f4ff1a6563fc28c6cea5198a)) (q (ReplayFast.packedGroup 6 0x40ec07284690396025c05284cb1ebe1fac37286df01861bdc154820103670e4408bc2d5263640aa089c0371d4606dc3f38e0c81cb039481f410780923832072c0e5208103a607380eb21363832072c011207a11dc2498539207902e633e89d480873a5c28d4009a2aa02e470680091f6200dc75181b7207a06cc81b8047207e0294089843d00863524a1a82d6817302e4226903c8173044c81e405180a2041a004d03f00220024706903d08e6113405c4009836640fc81e80e500124554a1a4009806e40fc0d98ea300123e040da903d01ca352481b8047014a0b5c21e811681cb060c74e4009812240fc01b8ea3014a08647928109001241040ea903d117a0aa48aa90391cee12bc3af80e501d235248158183032106ce0d9903c8433046406c4203806e3a8c0ed81e105ba3ec20e2d29500f906ce2248112822f004481e903f08e602e2088c0371d4653c48ad8d2e808710f42118449089a044481b8e0d0d621acc357809101ce1b3437e80431f02552c08b4043806e3a8c052810b0406010c7f787651e4a05cc74e4117822e07942718e42827753c47924117a072019401b8ea3014a00448208e77039602a435d8d3105523c940f08cb2822711cc008848e822300dc751843d089a334c70640a9895e01440e24059821239ea028c4af015240fa01dc173260100de81f903d0022045c3f78d490076383401b80590a4e02942a685450a72152c7d89041039634749c181b31f024554894811307ae0ce201dc011022e1fbc6a480a500a204447ff803b207a153429c844d19323ec4820903b05360a5407581cb08d2025c8159029055643b2088c117053a326481e4059a07a40e400881170fde153429c8fb12082044481b805902da12e479284af0432361a02cc7e71c1a016408b8539208215347d88545014a53dc714813b08923e0487f903b0366132c4bb4111822e15347d885392082072c00887ef1a9203ac73b903900ca149c0528417007a01f435186a90d4e100437e8f250d6a04440b6815925e6208c787903524020d9c4ef42d78fda03949884117a07e045c93d8fb0822f004481f87ef1a9203ac08b9037007a02943f9813d02da3c9481e9129207250d41e2807d01aa1a94257875720824f3c21e83e8822f045c70542199a92029422a8e0d089240ec10c84192086119c1e582d725c2102216bcd4901ca00dc21e80590eba1abc05381b31a5a3e0208bd16f02223c94089811705ae40e481f84bd097605f46a4933b0c6a187c821841901aa12bc820893d0a350b5e70591bd267618847894219a52a1fb2052d03f014a3ec4008815b207a15347988218856b102c81c41e78b8641120e2ccb71e49067e36a816a814b02946a4815b020f004404640a5814a01bc0f6903f091a056c08381e70642188c260410780de07b42c040a580de07b40e2904102c63a8c246811101d6056c1938e0d006e0c4c91c9037066e0e4c81c8e77020e00dc82081cb01d606cc613903b206a00dc820805f05ae029481482b5033d029604885b3208a029415e8696872732dc7c081b3184e455481d4337822248e40379435207a399c89442d785ae00dc98287ff0eb90c9e03781ed02c63a8c246815b064d067e19b80930a060cdc049819f039e1b9428442dd87fa3e020e2cfb1038a352216bd239206d041e65b8f808023004481e40a982e63c92008c0e3020603dc07e902b1c1a352401b82dd020e004403e8d2b1ffe02a438e9434815302a48228103205603f46a480f71c1a0b740838d2b2336204a083c0a9208a03f46a481011f6203dc706810320561a8c35286a70ea21abc08382d707264104237840b206e106c8218583075a23641e1903b087e11a4213446f9a92017c0489039286a39dc20c904b10de410c81a90290aca3ffc67e92ab087a06cc8b793d51f010e4e6a4903f0a720e4c81c94350832410c245843d19fa15947ff4393a5e240dc8cd841b20850b5e1c9903e820f40fc054904502023ec407b8e0d072611bc751810708e240ec16b904125e21dae8cd856688e303dc70681011f6202a4822839308de3a8c8aa810685af04047d880a9208a0e4c0718103205603dc70680fd1a920b742378ea30d521bf4351805f019201c415782ab206a40a416b820103663e0408993d285af040c16b902a88df1a943578cd88727072c0e49041105a40d2083d0390d521bf416e80a9208a03f46a4805f02023ec407b8e0d020640ac07180c908de119c73b903b0a7220b408390351f020e4c98c446f8d4602448259035105a41042008f2508d705b490542dd81fa35240808fb101921602054c0fd1a9203dc706803702023ec407182dd08e241042359435015201f40e2c15b091a058c9298ea2815311ac81c846f08e24104081902b056203f46a4805f01ee383404881011f62038c35180a90ed607147c0446ba07e11c482082dd206e040c81580f71c1a0334064915f1c8645541e184c7207611ac21f84250ee61adc9a5447182023ec40e580f71c1a03f46a48471020640ac15882dd206e017c68586a70192209ca1a9155269240ea413cd491f621fb42c0c15b091a058c63f40a98d4a1abc35182dd206e040c81582b101fa352402f80f71c1a00dc04881011f62038c2c0876b038e3c94054843f104e40ea2c0c0c901960314237846b207240eca2c84e3120e459a16ed03f0816) (q (ReplayFast.packedGroup 6 0x26c16c86230cfa190c6338c1718ae455c1fd907b202642fa072cafb02162fac04d82d90c1e188c0728c6b0cfa45cc321859b083e2eb432692d081cb16f457d810b17d60b6432480e5044d042e307809b124a0cb4a18858d1bd2166c6338c6b021630f42de870a8217249404d832d1bd231ac2c68c670b82020c5d68f5118be29fc0cb922318ad042691384bc81df485c80c40e7a8da485c2b640a98eb633e203ecbeb015201f417d809a80fb2bec03e80a916ba31ac57d82d90136188449291d9175a0bb42d782490496343c28d8ddb214d02a60548c67013619f46358afb0d0a2fac41980e586c20d945268bac8153319c57d809b01522fac07280e727de4f9c11983811fda2eb447b8c6a81cf2d744f7809b0c462fac6338afb05b2039c63580ef175a041e0eb8a7e81df0e141a940e795f60b6404d8623127220cc5d6836106a5039604d80a90c462fac6338afb065e191462b8c1707f603940738bad16ba315c6338c1707f6026c077893920f6455c63540ef85b22bea073c00905da0c9413881732915039662b8c67182e0fec04d93ef27ce471411980df07023fb42088bad215231aa054cc6701362494041832d1bd22eb41dc8c6b06c22d746c5921c81372d746348fb901362fac0548bad01ca16fc0738c6b0b96319c30a862d0fa61c8c074c69b2439039e1b2912081cb31a404d8beb01522eb40728c6b16ba189c073804f095646c2073c5b5084616dc13d892529ca08ac6c28a7f18be24040cb860926ea125c7b740e59f7202a45d6836501b3356405bd121244a1f743a7868a815318e45268c6b014b0d8466791208137026c4948bac813731a47dc809b18ce185431687d30e463ab478e8b5c81370d7c6348fb9124a026c2de8c3d24fa36146358a7f16ba489497e8e390fa208fc092812b223e15b460989ef12be47ac019832b02a612ec0c6409b8c9a3ee4317861718ad01f62d58c1680f70e2c33b40718a261f7c168880080773a64759826d19d100de82e91110af643ea008d05f0aee43f2004d03d001200ec7d8801124d240fa004c00908ea40f2004d03f00763ec40288009207600dc75180a5002203640b88219023a4ae47c0904109de132c26b4051806e3a8c0288f250212002481d90390796119c052903d00e2410473d8e570d9501c601d913f1f61014681e843d00763ec4994903e807740f481f807b013640dc07281cb001240ec01b8ea3014a03bc03e80511c1a039c21f8cd302321ac435686af09f61b34038810729e2017c81c8f251a9211d40f0803a80a303bc81f807b013603940e58009207600dc75180b7207203a474d80510d9a02a4a1a40b781de042c81f405180f600dc751809b206e011c07281cb001240ec05280e91d3647fc353805080fb03bc05b903f00f6002481d809b206e0f1c01b8ea3008e039423481cb014a0444706810b207203a474d810723fe1a9c3b6842507c6014603e883500a23522085c0090022042a088c3c7087e334c9378424821744a41eb802f08ea4f1422b85490caa0442083c07b001240ec07284690396025c03280e90d7503be05b80092076026c81b83c701ca00dc7518f8109961fac3748773057610f421f83e31c1a0ff40788d48816f00dc751809b206e011c0728009207602940778f81021606c426580b7026d03be81f809b206e03940e58009207600dc75180a5020e149c08c8e0d022603bc815829b1931044e05280371d46002481d80e50396026c81b81070a4e0464706903f02263c941fa8116823310fc1fb4117a07e151403d80371d46026c81b8047001240ec0728469039613e404b80a51a92017c90086a71c3e01f42739435093e44a2089d03f020e15142a5807b006e3a8c004903b01ca11a40e58097014a04243af84af207244a401783d702234e0c19c4107a07e01ec004903b013640dc1e380371d46011c07284690396025c008848b092610f423a903900ca03a490086bb0d9a1d6435783e719a650d470680a987ea02a409d40b799de1faa03dc01100f602dc6a480511cf240e2028c05101c902de037809b206e002405b841b286a410c23a8d43082102de04d806f055200dc751903701ca07b400880b7207211d4894802b01c2041c0c48724816f029401b8ea3008e02dc03e86a30552002481d8469002241ac20085711e4a041c0f384790bb1041e004903b03c223b4101407b816e00dc751809b206e011c004903b014a01ec79281071a92044481c943503890446154801108ea44a420880d50056106c98b9043206a160c15e9044820f01ec7928107205640fc0b98190820f004415782ab056240d48149045013a4afa03dc0371d4653c403d8d490222041a03dd15b0d521b3437d80b7055200dc751809b206e011c07281cb014a0044037807d00f650d423a84930a4e06cc103409b81ca072c01b8ea3014a044c04d8f25023253c4366915b0df61aa414a82a9016e08041c8912d1a92045c03d429581ca026c7928119006e3a8c0848009207611a40e58097014a1d7c40480eb20564ce46a44119895e0ad204dd12d052a3e0404d84c71c3d026e2059039225a0a547c0809b001240ec8968d4901d6017c08980e508d2072c04b80a510421aec293876d102210f4245409b8232078404d80110552038423c9045057a0adc81a93d520510a566a480eb006e3a8c02f81130012) (ReplayFast.packedGroup 6 0x295214dc1b31205081e2d89102833705841838ed682bf3cdc6b7815f1d8102d67ed8fd281534b1c046946d08c5022603e8b9901122f1c2d38b211c2a2912044cac7072601f45cc80b50c4216bc6768b21011226ec7958079025e02a2044c0b51c0233b42d78621158e0e4c5cc831317160cbc16c9083202645e40448f18816b081c03e80b517162c840cd82d7176e049424c8e02833702d45c58b2106be1a14563820700fa2e644dd8079025e188c19691a503360b4c1e08cd51a761d6c674419b80fa2c844dd812f173201e4103813d033502d65638393040e2e6416c80b5137601e413c87130e961c6452240b5958e0b641c88207065e02d48049013202d02d656382d9065e0c9c1c8807d0aca2c8475786231cc202d48098a4500ae0a6a05acb9920fa022414580b522d50c9e56382d907220e4c1038b99074a0cbc80d832721060f7480980891d6a45aa1d2cac705b20e441c98b9913763cac03c8d6f2026368a1c9cb990b562b1a103cb21148a08fc1c98bc7040e2e646768bc50b4a2b1a103c07d148a04c411f8393178e2e641e28ced040e0eb44dd8ac71e560d4e03c8cf8840f08fc5228393178e01f409883c519da081c765863f178a2e645db83fb074a3b8a103cced178a2e6410383c906a63b1a1e9c07919d10f265cc863f06a63b8a1e3cecb0c7e3bba1e2ca4507262f1c52a862326750eb61d683dd0add0eb61978326872701f47dc8e1516410e066b0863f1add0d4e1fd8bb6869f0b6413c434b826201f2193cbc5173242e45db91bd0b210c4e1a382d7976e2e64198807d164245845e283fb05ae4bdc763813114890b5e16b837b17920de4311833100fa2c848b08bb717322f141fd8a4502623b1c76791bd04e2141440c914f17790b5e5db8b99066201f45909161178a0fec3429227148a04c4763915723364bdc6c18bc880e301c4289867f0b2d01c616b94ad00e217c477b40718c4e0b5ca569417062601c407080f70a2619fc1a5912f004e13c4784834f0b6610e41508609094240b2189c51309e211cc23c851085af144c33f8f091e1e505c313832706963b7403888b3118a0c4c16b85f506a64cf4453802d066d0d4e787834b1dba189c2fa892f09420084199833724aa379c11c82a0866f0ccc8a943278ba244ba189cedd225e144c33f8f091e1e505c27891cb00190b766a684a885af189c03888811dba44bc289867f1e123c3ca0b84f1097217442f888c511660d2c1a786090b6612849c9863f24aa4f9c15042d19b9e289209bc119026e16340118137133a046409d868113563fec3ed87a922ca13d44d3852909f2165a09bc119027604dc40a8de9065a046209bc13b135626744d48615023204dc4d3950d237104de08c813b004613d48b241198276008c4cd82d1135626747fd87d10fba1e243a789a1026e26a408c839903da232427a867f13461304a4694ce823304644cd41378276008c4cd82d1135626844ce8ffb0fba1d3c3e987930efe25a42878d57084626949b39411036204da168c13b1336008c4c0896905b20b4435e871f134d0b4609d8023102a187c33e899d027a266c4c082d912d20bec4d48b7d06ba39444d19157134a078c4cc83fb032e37ac7c4930d1991008e16e89ab02760c4c4cf82d100460b1e1638fec85a30b7416b89aa804726a409d94311302266c2d082d90642266432682d106c2008a168c13b0b7a33142df83270bc5008e4c085bd1336008c16843278d3a1e5c4d043219f3a0e1417683a7023a235a189c2dd135616bc4d4899d133e166c4d0866f13450b764cf89a11f7216f42e7899c856f0b64a8c413b86260adc16e813b133e16f47b9870b13590c4e4ce85ab13010ade4d582b7135a26ac309813b133e16f4324862e827726b44d1861b064226ac15b862d0fa61dfc4d0917107ba13044ce831309ea26042b6879d288e0ccc09d90b5200a16c2190c99d05ae26a490989a3135a26949ac8f2d26e10c4e4d1861b0cb6365c4d3899d23721fdc4d582dd93520b5e4ce82d7133e0b7417d89ac85bb16f44d089a30932192488442d78b5e268c2b389a107ba0b5c4d384bd198e45b44d642d7934620543eb82fb134a26b428285af133a268c4d0881505ae0b744cf8fdb1f7e300216ec61b21be0f8c3be8543223e0fc4805865e85af268c2d7865b102a4ebc27a814305e626044cd904d13310b562d788d085a304642f342bd865a21fc93e867d06f63dec69e93a4857713d49c142b78b4e267215ad1e50ca10ac609882de85571c9418683fb26a10aa61f180d4853b233c424429b82623aca14ac01b227508ce2b283db2059086614b8658840f147c2b64203a7de3e5a100c1970fd1079e86588da82db05b492441e18c1a2e8a0e2c23f1c2506ce009824904960bd421c8032831b126c2c441538a0a12747f091fd099904ee2d6845c826f4d1c4c0411985b2260208bc04707921a3434a86890ac61b2c1fd8dfd096d044e2808f9a820f3ee431940b79f7202da072d5091b0101f65ae809b00fa2eb40858beb01ca0cbc4f78afb05b2041a088c7bf128d01f603e8c6702162fac57d8a4d06c20e144198c6a80fb0d74176810b0136249483a8e0119da0f4c11f807d205a0a2c090916881cb24940728c3d0222044c1798bac82270444635809b02162fac57d91d906ca08fc4198ced18cd044657d810b17d6)))) (q (q (ReplayFast.packedGroup 6 0x511c17d91a3136e25ac0f189af024626f444482d91ca204f41fd8deb1d7241441d9408586421034044807123a226d43d787810f1a1ec404289b321be26da042c40d011201c44dc849b23a2119c33e861f08e2206c40b843d136e45c43bb83dd1c0226f41fd91a90c3a12dc27c810f0ce616fc09180850afa093c08b447390d246ba206c40d084b159c1ee8569047e25ac21289b4881b119c23885af137a0c8420683dd136a44dc4db440d881a26cc2b683a1137208fc4b589b5026e222464a440d88ce149c21e848b081a18fc65785bd08ce0c84293843d091616bc4de867d0c3e11c438689b723460fec65a440d88ce16f4091896b0cfa187c2388645081a0cb44d74471824616ac190438387065042237c2d92431119e4df8137136a3c6c4b540a3814607e40de4321826e0c844ee8d8f12dd117631c82f286b345ec3ea82f70be6504a190c45d0d0a458c22e832d104a195c1ac89df010626c419081371a9650c42cd85af0246276c12c85c1001209840884321826e16f44e88f5108de25ba101c6551e120e147ce83210ab6080a22ec45d0c7226c409b882512de119c2de89d116fa11be4e9820113ad119e4b781370c7226c417380532a26274a22ec45d0245118e30782271a961944169823f0e6e519c14f445d826e270c4ef882508ba08fc8ec89b105e606ca22ecced1206276c47b89b0889b359c9a1863f204510fe447812d025e283220fd34502451026393839688030b4c91d4123826e100421f89890246107c4cb8071131e192c204443f8246107c4cb8071131e13d44c58683026e4e0c6a38cdb1305107e20f8989024613d4057898d131610fc2d7899323760fec09e8d471dc618fc763443f8ad208fc21f8e0107ba04dc6a98966887f2634057865b13260fec2e092130baa263a20fc649081326344c591c9015d048e25e89910812259c20f8989087e18842d78641198e1a144cb898504361924091443f9322263420489931df2265c8ab80af09160fec87c441f92ce262c4c68409087e264c057898b0812107c4c8443f99da380411f83dd084b354c09b441fa90e3be427c84fb132e3a94336898e881304dc200c99513163c6c4b343fd890a010a1fbc5ab22710a6e743829a822b127c8df4057822a015a1fac5cd00050f2604890788763180c1d843c580da32f2118d237200d05a6098849b032e36741189526826b47cc2b640af82d2081c05794e1130d02be56f80d5142604b409a8acf03e602bc574942f0f0e1d3c37a93ff072e06ec3308abc826b081c554813515be05a425c80d5130e52640418abc82d303540578ae514262aa456f81312316390209ad1a5040d02be0578aa9040e187c5098135082605a209ac0af065a081a091c1fb195604d2057c0af15ca284c5678adf01aa200c55440af8246284c103807115c60f14a71898715be39d4096860d0f020f2456794f51cb62af40578adc8793081c30f84131552336c55e43c5840e0cb45548acf1426081c0388ae30cfa0f144c3812b03e6533455e8f0909f2348c0ca88a2878b5384103412394262aa411f8adf02620bf439487850246129a1d6c5bd072506ce17681b301610e4e3058b3e840f3ce45734169957a03542c98ade81b303640b48b770b1a0e4a0b4c571040e1fe436c80d906be22c41d68b790d0a2acc196820f16f609645a185c127a20d841dd831f1ce607b40a2813700f205a21d6c2070fb23882103c207072505fe0bf893487272de406c892907262ddc93e83c487273ee406c85710c2a0f22103c0d9040e3d445b78a3107262dec4948089032e0eb45bb85c124462d9a1d6c58d01b10e4e06c88b1041f0cb46f4420796a22acc5a185ab168616f434e877910820f8c03e40d981b22d442de820f0112081c5bc860b1bf21f4c1c94207875a081c17d8b76875b083c6a280890c9a03645a885bd166601f4306919d15650e960cb8f6f2771083e06c820716ee2d442de887d06ba4de400982871eea2dec2df83a5041e2de431082ed1f3a1394a2440d9956603642d58b4281b303641038b771462143c6ab887d05f6108c5b7808916f2065c03e8eff072503665bd820716ee22c41d280d916f20eb43eb8b6e875b2dec1d288b1075a0bcc04443ad87ea16fc1fb8b3315660b647f185f3075a517a1fbc3f716650fd659993790b6e5394044827b16de0fd41fbc72f0e8e488455943f5867a0eb60cb8a3081b303645994207840e16845594207840e2dec59983ad074b0d845268d44864f0b9430442078c720c9c5a883a516f215c4458807d1c421f4c3bf8d850626081c5b743a5864e2d44518863901122d0c59985710c3e19f41d28b6f03c6065c03e83f5065e2d9c84783fb1f1d0fd6a7a8136864f18e40448b3315660b642de864d064e179a1f4c63901110f9e2e5822a87273ee41c9862c878b02241e28fb916f648943e8911f0fa61e4c45885bd16a236144af8a3116de065c1f3822b0b7e02f41da43e79802125c05e84ce878b3ee45bd9225078a1f4a1e4c08906be18b43e8911f0fa61dfc5bb83c916f637bc82985bd16a2484c05e43c991621a041e48de10b7a04dc5a886ab00fa28c473a8b6e879302243268615282a2aca1e2d05301110e961d28f51166622c43eb8b7716f60d0c6a283ad90662aca1d2c8b116f90e4e30b8b66864f1eec7c1807c862710c43a042d7822a) (ReplayFast.packedGroup 6 0x17366038c96880b024c04a81b9080a4dbc375920927721bc43bc865b0b0a023c04b8091088a17243eb92128b930a6c46544058b2210140dc45c386ba170c2e48405908e15bc42d873708091726049809526de1bac37a92090f5a4ee466688d28b8700142c4c0930122162442541b98b0a001404980910372212c47a868309e24e0c2c4c8c30afb225c64b87350de6110e9c388e8837316442c280930122110c42380891126538408781f3025606e4379874d268e21e2221c093012202549dc87350de615f42218865270e01f2221c093012a4ee439b87fd25f6110c2c2858910b6186c6288d288b13024c04a93b90e6a1bcc1b285850122136c9c394e1105115f6049809527721ccc3bc88a90c364dcc6948fdd114115be0028093012a211c9dc884a8ac7222c44b43b9825e01f20dfc32f20dd052e64b88be8167024c04a9209016623cc4a693b911a902ce90491850126025c04a84d109a64e744704005800a02cc8d284b9029622944148857025605e42e1414ba34a12e40a58843234a12e40a5880f234a12e40a5812f02f215f20a5c0bb0dde45ec3c0814b0262349a0a5c137285e22a205dc09301224e1c0df812d026d02ce45c886d01260244059835b11ba325c39a86f30b1102ce43680050126025c04891f5129224b49b38791270d001604785630ade00141dc88390b9223741ad8de10ac615bc0028965127e15bc2b180050b9a025c0498949125a4d9c3c987a30f361bd41dc8391016602ec048861b1c1246bc79488b9270e052a2e4c0970126158c2b78005129224b49b3879b0e6e17222e6c5630ade00144a484fb127d172664b88b8877315bc2b18005129222e4496814f825e4e8a002c005029e0ee445285a70f361cdc64b85c38106233228dc4bd23490ee69d183b9026e04b442143b9812e024c9b387950f024e8c3aa8131101d053e0a7893282f34eb464b414f800a20bc45689212932020c46a4005811e024c0488331029e22b449080051976235464b87350de64e1c42f4005a34a248449983310d0a024404a894d0a3614047a787350ff6325c33188d506c20d6c1dc817910be04c40028eb0829f0cc434280930122169c3cd86f50b86053c48f938710b5053e04783310d0a169c3cd8737192e172465d835b0f261e8c04985cd1262053c92345cd89f612742d3879b0dea1e543c68093012e02446e8938707ba380422191a9109d170e2d387950f1a22a444e85c3114917262d387950f1a233446988c70b8713eca6789d50885169e049809726ce446448f456f8ac625544a28937093a024c04b84d301b21e6c39b8c97010602222b1c5630b4e020c2b788e10c92170c46688930126024445a88468b8716f47a888ca8adf17242b785c301b115be0498091192e1ccc39a87790de64e1c9b9856e8b9301f42e18c970e661de49b98f511229170e45f88a90146210a2d3c86d117224b40498091270e1bac9048c9711ba16461a1829a8ac7158c2c24589a70e24b22c2c93f10da22e40498091125a04c475b93868b0316149d2457d8106211a2b7cf5110a5158e047820e8ab746ac469435786ae44622a8c5010c2646e22a5c5e124ca14a22a4c4f322c9109621280d88a873484592451f80620a1428f4523813e181a28fc5b71b8616ea289c0d9023223240fa8a248a23335c742450997fe3442206c2450a021032281c07919e902a627a80a889df187c7f844e38196494226bc137124e0212267c889144512de2a891bd21dd098e81382631b5512d687c910d0af64162255c6490fe21eac482448d954204c4637447d86962a62238d43f1d5911364628cc88857189c40041e58c4e0d747e283851f863c240f288fb0ce910968d08088881b13ec54b42178746085a201c67f0a321afc15643b38e06048a034c06919c609b41338e94858b160c9778d4085870b14161436d93b248d4013424f99ee35e2109cfc71e66057475f41f998da271a0f8cef10f05067690e808881471404324804d0806013421e881d0b8e1714293865b033a146c68384c7014607d40fc81f1049e148c0f281e9194e084c64f424f88fa120465c8cb5012e01941e585c88147196c293819d0a36131c026843d1a0e17a440e85c70b8a186c280852d19521e8c3d287a125621b9c37687750f1a447c23e848102b64dcc8c98cb9196a0db403283cb08561dbc3b986cd0d86028c8ef84b4833b013421e85270a02122c65f404d849e06741b2821f0a02196c2938ef9103a14a42df87a30e461cbc3c98f5b07661034a7285b70b6a013428d827b16e24dd419691a1036a43443e48e32881b1e4c39194e516e653a47b643b38b7e0ecca728bf8876716fca72804d17ed093e1d9824f18a220721d9c21f0a0214a43d1872316aa53a4620424f849e140477c85290f461c8c5a994e9187d093e77c8a74822f16dc00391c70bd5021604284670b5e1092042c9bd021e022404289c1022e02144e0810f0fee022208bc501136d043e08789b507ba119c09b8321010a2704238896b136e222424c917105ba1e0c7ab823f0f3e17f46768d171379043e08784f508ce1a0c32c83211c02159c2b689bd242e50fc09188d9288e08644d789b705b20fec226410f93663dcc04289c10c9211c423385bd0f8e1c2c3bc869d137a3ea442040859ee61034044807108ce19f430f8321010a16f44d984f50d7a)) (q (ReplayFast.packedGroup 6 0x2c349a3874700b23192193d0a123ee1d3211bcb0d0452280403c8f2b161a322c2d28c791d6a5342114c22929c2321a114c2290a4e2c3464585a5129e31e41fd91a3046e122c1798bc3152e31947a58b7507ba0b9c144c1c50ad908de87c863f217d08a663c8527161a322c2d283fb1d6a43ec2b3848b08921154229842f0a0d07960fe86c700b304bc295404b809603f4869404b809238d4046913b00963b4411490db03ca431402c86b121ae060c66c8fd683cb44ec00f81e522bd08a60248e35011a44ec0258ed121a608a47eb90d702e6201c4058f468453060c86b405982b61b3486b817300b23d1a0f2c47521a506fe25f8ecc837b4b1c1af8191242e0a9a0dcce23156d052e11f90948177188c32340b183fa01f2049c13701260214058823f19ae1244394878513e646ac4fc40b18ada0f744be8137012602141738cfb13e50296173864d0c1e16f43d7917b1e22025e2de856d0ad20f742cd83ff23fa5012049c09312522732049c09313fe04dc307809713ce02942338e5b22f602ec2b4823f05ee0b9405840bb8b3626540498097026e183c4ff864b13ce16f43d587bb014a119c16c8ccf0bc50296049809713ce27fc4f980a5047e15b41ee8288814b025c4f383d9026d025e4be80a5010a024c4ff81370722025c2848db113e5025e0528085012e282c313897d012627fc09b867f02d227ca052c83b08b902561998094812727cc0498a0b00e228141c88137097e25f410d813d1a7d024e04b8467026e25f4324865b012627cc66b85b8812f26541b2813712fa48843a3872329d227ca04ac13d043614242884093907616f417989e6811f0e8c10d4005800a023c3e98106811f023c00280950c724e640498630812b023c39780050c62185c4548c9711a5024e30b894281230a6c058408f8e5e02540478915029623341a1808f0fba1d3c49088a50f261c8c0498097012208fc17b85ff09a5023e3e8911f012a023a048c0a5045206e2047c09701261e4c9b3872f000a023c0de8d850176240c0dc80910626257c45f41bd9142245c64b85c881770924125808f08ba06e4218874119ba0e847299075116d025621e80bb047e025205dc04f0009025621e81bd0f261cbc052808f0126025405d824b049206cc66e8893277222fc19f8627064d06f60028fb90e460bdc2fc83ac814b001405281068297325c45240918e5e1bb40498091192e052a0dcc7930e5e024c04b80bb037a325c0dc41bd8f261cbc4668c97017506e69b388d48177024c04b80ba82f30a1c22e811682974e1c42340a5814a052c0028fb9011e0d7c0bc88bf280e1e9c6f084f901b204dc24a884282f31f4c3e8911f0f261dd4002808f0126025c048817901b2111426888a112be22b20bcc35f000a3ee43439125046e22820a5c7d312521cbc64b86ed012602444239387119902962c480050c72293405288fc817722b49b388a481671cb491d40058176052c0028093012e024405988ad112e210c06c88a5093607ec6f840b3837202ec2c280b3029600140a781bd02623aec0bc88d4837b248403e88e90b4e1e449b741b9816602ec2c2814b0126025c42f885726ce1e6c39b8c97108e053e33e81e48177024c04b80bb0dd6461490481b90166052c4568c970c72235205dc14b012602440a780bb10be22b49c38920829f001404980911096110c44b40bb812602440df814f037a02ec0f98828829f210c42b814f101d06fea70858483734d9c269849d123d02ce0a58093012e0244059894d10e624c49b3879b0dea173a059c0b3037e06e40a5807d128a024c04b809126ce1e6c37a938701b106fe0dc814b000a024c04b8091037e23cc1aa93670f361bd49c3889686ab001447441bf8b0a06e40a58953080a0fa448f8585080a0fa40498097012a18349b3849b0f3646141d286f5037e3c2c1aa44058b0a1a0c0a580930122248420284f5122e16f445a88ac880b052c9c188d5115a04c40bc43e98126025c24e8091012a0e949118df10b7e07cc9bc94e101090d562c2809301220ea41aa938711410d562c283a9122906fe1ae88d2837302cc432814b10be06fc3cc81b8837f024c04b84d510b506e62c2814b0e6a15bc1ae82ed075202c2059c14b0b0a00140498097012a149c059884b10e6217c2e184d109fa1e6c3a787370ade0bb41438ca306aa0d840df919f101d02ce002814b0126025c04880b3129a23f40fd8df1093a250a059c14b000a06e49b786eb0de61d3405981fb081106e60a580050126025c048889711e613443cd86f50885052e0dc814b117e052c2c2800500e2210c44b80d926de07ec379874d271215f20a5c1b907d2001447e84d90296255c9b786ef12621e0409891ab1285052e0a581b911c20d74333858487d3052c03883e909b2052c0028405118623349b781310dde1e042ad4405880a161226cc14b037216144398847080b19f41ae938303ff3f1426c8f088297052c4218857192e1cc43c08093012a36940ff885a829710140498091029601c406c85cd00f9052e0dc8093012224c40a587350de6173e9c388be829706e40a54405837210142c28093012a4dbc3759209192e0cf41b088bf0afb4dbc37a87ad1d4a158e27c94a8880b001404980910afa212a0dcc0050372101442585630686230c05188ee8ac71014002864911ce4dcc2de87790ac5) (q (ReplayFast.packedGroup 6 0x88c51c41c98a0a3f842e284271f65063e08387d30e46028417b82e50c52487417e85f307260454124829d1a1e0fd418e8fb905c215c43ee874f0fb61ea43ec87130f2628fc0c78ac0837b041c3e9872301420bdc1728629243a0bf42f98393022a092414e8d0f07ea0c747dc82e10bfe15c43ee874f0fb61ea43ec87130f261dfc8f884a5147e063e5d4847300fa13d4a238b8524420b6472c8223039208a4126850504a904561c980a1020e1f4c391921d0c521f743a787db0f521e4c3bf856d07ba0bdc17e81150bfe0b942f98fa123e212943048a3f17522eac08e847300fa13d4a238b852442088c1b0824d074d045608387d30e46487431482f705fa0b9414e811384b6343a050c0a101b2041c3ed87a91942045405080d9020e1f6c3d481131ffa501a089c0a1022618ac25d8115031e18a419983e70a1e45fc21a830506160c046e69075068e459c25182950315063e08387d524fa32c430587af0b9643642ee81bc82ab51b42b641158226045401680310f96128c09dc285001d045608387db0142036408a88ab1e9e230208ac113014218a406c81070fb61ea41c981151886415a08ac52901b1044e08980a101b2013c08387d90d3a1f4c3c98fb91d0e4c8c93e85cb0a1e045411a8423223204ec0aa864d067e2d3c1c993fd153d055658c8aa508de2c5209dc5cb05da0e141d890748227028406c81070fa61dfc7dc83b5022604565ac8b4d0552445a050cfb9020e1f4c3bf82310142013c74387d1223e1e4c0d98115076a09e46ac40a18462028411583610c52041c3ee874f09ea04eca23900522462ae49108b388277028412e82310c520c1418b84f50c560e4ca238347027600fc024913b19820a9c0648cc28277055444d813a82ab0554188818e845708c405086291f7218ac2b4822b09ea3f6ca238fdf068e097418b8305007e435c2608155062306241c7854f270508ae05086290ace3efc7e583112649028611582310142111e08387d30f261f4488f827905050ed65b68b6316ae437c5a44283820e1f4c7dc860b0f56356432580e484f316f45a68b4f02a62d5a115c393014208c431481070fba1d3c2788279288e045444c88951182416c43b4115809e09241c986291a1e045448040a18462041c3e8911f0fa61dfc27a80a11d0e10d44af822a84f30bb473682830062343a050c231014213d408387d30f261dfca23827916da2d8c55c80e5146e2ce411586172356396421181b126cd09e608387dd0e9e4b4c13c8505155e0b6491d8a4d163909e608387dd0e9e2ac416c923b149a2c7a115cb6d16c645c41ee8e470ad9028627a8231020e1f443c487d90e261f4c3c9877f1f7208ac5b68b6315722d24072861710ea45c47d9841707ba108c2b6845b047e122424380a1261609e2115c4f5020e1f4c3c987d51f72182c32483b50b7e3a1c2da822b08464de41c994471802125c3d784cd0bba2d9459886cf163d08c61be867f00e218a408387d30f261dfc991817b0b96165c287823109f2108c35e829122aa15b496d83dd092e12942668b5a8463172c2da8231062244521c9c24b1b0a013a076c3930bda17e49024005800a03b200ac0050029030e00280c2888b001435d4443800a1a3a217cdd5216510269a18d6682a3471c824847902a23eba202c5170a490ffe9049185032e3a249ba436f8c92472209ac0fd225a04d207cc63f22d503be31f80f90cae03ba16bd4e101ca0bec15e80e50cfa187c13a915705ae0dbc4e4883113ee263c4fe83fb0b560ffc8bc844d0c7225dc0f184050c7e04f40b78ee6880b25dc7f48f9f036204f477143ff84ea263c2d582d907d10dbe15e80e506de2fdc58482d916e218e454981d7177d0eb61f4819107490dbe13a80e5057a167c1d68ad516060fec558863914322b1409584db23420d843908ea5198a13e41b743e99806425a1d6c2d701ca455c15e83ad17e60b645b28639150e075c5da43bf83e62a1a1d6c27500f2167c1fd80e7074b365431f8d9885af09d40729157057a187c12b8361070a0e2c745800905ae0eb45b28ab116e20fec03c83a4875b09d4072915707d20efc6308bf7075a2efa1f4caf916060f66a4c8ac4877f01e41d283fb18aa2fcc5da83ad825e36d491043a59aea485c0c8901504c241ea16bc0e50c3e0af412b838b1d160e1413a91570cfa27b44e489f7131e27f48e8849905b20fec0e0907b13c6064491892a709ea08646ba8e9f05ae25dc0f191ac857b039430f8447057a03921d1c32d06f6095a1c0c2d915610b8631687d30e46487417043778b7a3eb219fc5bd1a3d0b865218f1b175505fe1bb887d02fd09d6072822f9682305406a8639045d095e33e861f0cee34f47f682e0845f2e5c6ef836881cb30bc5ba8b0d01ca32342d68c651c2a2a5a114c275243a08bc15c8373077e095a072c0e516ea08a45008c65025e31e424c8ced047e38041ee82dc84530394114833122c108a611484b9161a16ac0728bfb05b216bc19790832026434a114c0e5045208de34182d484532c348d28bfb01ca16ac16c82290b5e428a114c0e5161a16ac8d290130b5e442a0ded07f2026433a072c229067e06f4114833f046e469431f8b0d140201e4645825901ca4f1c6ba83fb18f1039607288d90b690cfe5ba8229067d0d561c08d6c867f28045fd833f03e62a5a19fca0117f6) (ReplayFast.packedGroup 6 0x13a40c480f7009a03341a6804f032615141069047284a196417f9115287d0836027823f0e46487402385bd01d90136027823f0c5604f4260850b23b6411c90e8047009a28fa0c4c4e9019a0034027823f020e1f4c391867f00e2189c10680f1052616ec1a083470636445417282ff05ee0624a408136841b08342744241a84a37040058970841b0034027823f00e218ac28f80230c7219fc31381e3020e1f4c3918f0f1f72003c1a3820d00420ccc19b942505ca0bdc07685bd145108361c586391f72008c31590730cfe01c468281570aca0a2c33881050aaa012e0c3804a801b3c3c33f8071004618ac31384f51d0e13a406580cd091202b48a1914d07a2003c8928ead1ca63a2c148902d0c121f942db811d06660ca40068fd881db182c3d580ed1d05082622e809082af16d47b3946305b619e207cc1312501033e07c847a802349f400840378b7a465a008c87f041a0044104851a80230834245802306a216c42b485671d5e46f4008820900461312008c011006d008e0118e870f4d008e1af927d019e013c340837b0c4e008c3158d69077a0a2c6829072819f501c1bd86270d020d7c011862b001e14746b48ff9019e0ef47458ead0516055c734902c846b46ac6eb8386846319dc242867483ff49dc8e6402380460cac7438de8804701c434091650cae008c08381ff280e1f4c3ed84f90e461ea42948424804708c411f82350482393414d830d0c2a167439c80231e06011a011c023145204b45a542418c9e19343f0829b099d08d6118868123ae1aaa118c5690c56003c2d8422b881a091429d8a8e80db01b47e74011802215d42b9904e845303542808c38833b067406c4223a43a36ca0fbcf5b04e907d655a921d159104565458115188a31645b4813101aa16f41f182de822b2da408a8bf51516316409881f51e360d4433e8683190231ec0fd8f451cfe31d41a18bb883eb2a2c62c8131022a2fd40fa84f509e631ec63a81fb19b63d145dc8639190107d65458c5902624e0c5dc8cdb00c62f4c63a411598b207d408a8c8103ee2da4324835f044631146d68a8a84472da40fa86850d56088c63a8a8b04022ee2111c08303e907de5b481f505ce020c5dc41f596d20d4462c8f1b151504568d2811518f612e41d1411598b2149c30f91a516d2183c340893b022a166c31f8cbb177219348178c450a922a2c1008c7483df0bb4048414b865e398205cc0a117de052c0078bec814302841978ad317a216ac0a58bed0b5e07da050c14b17da02e44758bf1014216f45ee845d0446293c5c2807d01462f9a050c1ef05da052c5f68629014107be596814b17da2e146a5818f847e33b20a5c18f0b822fc459685710c722e140f78bef020e1f4c391814b243907be0c785c117e218e40e4418f83ea2fbc0c781ef17e2088c03e8ef917cd088e5e88ad3165a53844e380e7027a373c1e9418f95a616840fa8bef165a0cbc4e3818f03ee04f46e7863f17a203bc28141f7938e2b4c5968bd11e5604f46e78352814323ac05041f583de2fc48908361149a07bc5c28bf11f722cb497e823f0ae242520f7c8eb165a07bc2de8bdd1b0a18e45278313170a2fa40e48bef020e1f447b883fe839306f40e4807c83df257456985a10c722e14326940483932b4c0d7807117d22e1430f867d138e2f4403c8b2d149e04f46e781e3299a065c0f68cdf00923a7412841afa9c206ba0dec527035f01f452788eb17ce06bc2de8bdd1b0a18e41898b850dc22fa20d7c07d17a22f9c30f867d12ba1c245f48ad30b561c343268b85068a0bec2458bed23461a4a0c7c07d149e2cb40ad83f903ea308c09e821b1d1e3a143d1863f0e4635942b44127a04a17fc21441158c3e45448b941138be60bdc7f9400f8c523d9400740a186ba0a1c7ba801308ba139488a400f8142041c3e987231f72003c027823f243a011c17b85f90be60dda026ce15094a0f8c51d40479742385451e400f8142041c3e987930fa2447c3c487dd0e9e011c11f856d022a1c8c1f68e87182606bc093804d02260b9c39781b1001e2b4c438818f160106c627a9446801f0b9c08387d30e5e063c08387d1223e003c5f88c0112be125c1ff8be8801f1f4c39191a10fba1d3c39787d1268e21c40d89375180209ec24b800f07fe3192089c4f515822ea41218241288e2e14910934706c207dc0f7817b17660d9c4af8bab268212cc13e8fb2809b06bc08381150fba1d3c03e804d15822ea44468617043e42645c2950d176501360838115035e01f43ee874f0fb61ea402683912952465444684f906c237348fc404d8142011c11f8c13020e1f4c2b681150e460fb474381af234201f4729843d0fa2447c6008497037a044c02680d52456257c62a41138c521f6c3d487d30f263174239811301c906f61ff927d06262fa20d7c0a1008e08fc60981070ada04541f68e870fba1d3c3e8911f1f7228fc53d8a1514be185c60084970d3206bc03e91b922ee140453e8d57150906be27a9447149e4884203836102f62a1208ac047047e15b41f683dd1826028408387d30efe3ee470a8114831f06bc35e4115894a45c424b885d1801011e05081070fa61c8c90e862907260bdc172811504920bf414e8d0f05d20bac2f9843d0fa2447c3c98fb905c206f4023818f1c2a28ec4228a41141e0f8400a8773039229248bf927d049a))))) (q (q (q (ReplayFast.packedGroup 6 0x53841908a27285e514c38c405380a6019c02d8c2b18322d146188109186e052c033823b14cd042605a8067186230ac5a2890b041e053c5ec8b9b1e42299a02dc0b500a6188c2c68e0119da16bc02d80af0212056c19780bb2a363f2c3e0825d007e436c6be827321024a9c1458e331c3216ec21e9392821302d408484bd1729042619081110169016e2d7867d0212331a029c0b500a619f402d85af02120b5202dc053016a02bc0338c31168a3064023863914ce2f645cd813103f60b646d3405380b602d4029832f06420446057832d027a086c392887b1c0216bca368ca520263a3202dc0b500a60cbc19080af065a019c6188b4518322f640fe80592985014e03380b500a6016c2c68083168a30645cd8a6705ce544c2de811080b702d40bc8e0119da16bc4ea805b0ca6506c3eb909124ce45bc9d793931bba0ff41e2417980ce30c45a28c1917b2299c0338c37026207ec73f814b835e2e6a088cf511819031ea70861f070a095c10187c480cf031c0338571035e2e7c0298b490222025c6084111835e2e7c9098a6b04ea080460e40c7822202bc063857100ce06bc0a585bd02f203540c4817f1065062605a8bd71706538417383211e6a02820bfc0b506ca0b640448a3b29c20c845c9871900b21d1a0bcc17f02f220ca0bfcb83040e292a0bcc5270ae20d947408b91268e484c3a28fb5172d052e59490551065031e0338e870ae20d7c0bc81110b7a031c59d820d03620362063c0b5028604442de814b018e05fc0d88a5d18122e441008c0482ff06240448a650402042a0a5c0b5022216f40a58f5114ba081c5c8414b80ce05fc0a58b97040e298a0a5c5c10c3213f41298def0fea1c8c3bf879302962e4c1c18a3a82973a1c2b880b523424874392823f0c4609640a5856d1ca63e820bfc35f022216f42e0861900ce15c408b8a5d0326302413d91c2822304440bf81f7041b2c5c5138207814603520fbc0670ae206ba0c9cf01172d05fe3078111121a0352088c1930b82019c2b880af0b4204440d7817f016a014c30787ab0f76178ca7082d91b9e38f45c141af9d0e0d740bc4111815e16840c985c117ae0b6441980d902220d845268088832702d405785a106be1a142e086191dd60cb42554189981613cc6144145a7de0b3c00340678312019c59480b50cfa187c32d8639170605145eb807104ea292c0b48bd0828b06240338639170605141908b2911ca064c5e78a4b15c22df411741938312019c5c18b2900a6025a0a2cb29016a06bc06a83690262292a033c0670f761d1c05a80af05b216849108361198a16fc2f240678f26019c0c480b50c72051444f8b17144e36140fb94e101b203547ad819283ef36145138b17113e1bb419081f30e4a46cc0c9c313168105163bf8145147629845c941459b0a02d43c9877f0e46187c32d921d234208fc2b680d107ba394c392860929c2125c06a84a514be01f418981f680cf02d405782d90b42014c7758639032616f45c88067028a2cea033c0af0e8e53cc03341458e461dfc90e823f0ada0f74602917101a9019e05a8ea509f2014c05785a105b23bac2b881930b7a1d1c3c58bcb180a3fb410383212a42051406a861d00cd081e16c871914b9064e7de91268313011c05a417f965220cc1b08a4d20a9044e97d91e50ff902d60bf81131d0e003408387d30efe1c8c00790950b6208fc2b382f7243a0f742ff80b522de0bcc2528b92816b3a1c02980b503662e4439c8b9a82ff044c0068b49001e044c30581070faa05fc0c48b2906be1f4488f8b4501aa17048988fe101b247d45a041898722044c08387dd0e9e4154910820682ff3a1c029845d276a2cea089cb4714d2044c0c4817f17b60cd48f180af24421d1c39181928313044c19a890f00a6062404b8605181d025e30780968313044c61682011835044e5ce8189022615b41ee82b1183506260298113047e3c8c60d417f831205fc6198b4714d2183c0298c1b29d245ec9da81b1181d05fe5a3860f121e014c1068c3902fe2e741148c0f012f16f48d880968453243c1068c3902fe2e743408b4714d21524616862702d2306a106c65b14d22d1c30780d50452186c0518b9d0226333c3504193a9d2306a0c4c9291739044e48785bd08ba303a076cef31ec23b82026c63f1d95011e743820e801b041c3ee874f0fa61c8c006800f212a08fc026921d01da011c03e8639147e22345604047801e425411f804d020e1f4c39182f70be60bf400687e1243a1f6c3d48fb91d0e04c431c819d0b7a011c1c9831305c2418452040ed809a003c84a823f004602e408387d30e464874011863910b1013600781070fa61e4c743800d004603641c98639009a2c5459a8a250c9a18541bb8b2b06262cc47ad8b2e809b041c00680d90fb61ea40268da91419013608387dd0e9e003406c863907261f6c3d487d90d3a3ee4743846f268e07ec5148313145e14a427d8a2c801b19fc03886271f72041c3e98639001a013433b84f9041a013c11f879301da16f45148b19169a53bc5a7404d804601c47dc81070fa618e40068e87009e08fc3ee874f06c201340f6820d01da0e5c2de8b2a809b0034027823f00e218e408387d30efe1c8c3ea860b09d2033402681250fe60bf421d8e830a1e4ed40898235169501360388fb9020e1f4c391877f0c7219fc31381e3001a) (ReplayFast.packedGroup 6 0x1844f680610046046408580750126014c341897702620ac471e83e3010a0aec4f1407580ea030c083800d01ca02dc1b08365149a290a03ac0c3020e01d400680e509ee043449181091755043678d80748187041c3e9877f00ea008c52980b91b222fca05bc6490c161f4c3e887dd0f56447c3a7868b200501d60118b31115e00340728283016e16f41b28b4f08ba2c7a030c06100a501ce0f992850cc25442030c07500e6056c0858527004605bc0308b3116e62d6c0f98175001a17bc31880e50fa61f6c2eb86ed0db606ec0b281cd021a52740d0406182b601d40b7810b0a4e008c06183dd00c205d400680e5273253143e9877f0b0e02e45d581f3001a03949cc87dd0e9e0e5c1b087d30dda17dc0dd406181860f740ad807502de04f4039802317f2318c0f98f5700b2018c2c382eb0daa1e1c0b286f5037607340d086e30d9a516c2608e8f1b8a0182061c15b00ea05bc039802301862fe463181f300b21b5467840c382b601d40b7810b0a4e05d470d8dd680eb01cc5178a950312385c53e4073818601cc549802314a601d40ad810b150e3fdc1fd90c10b3e286403c82d9075901ce03a82370215018602c86d5025605ac039816500c250bca4c8f35028e05243c382e90dea15ac0d086e308860f0c1f9915f1dc5030e0ad813d029e04ac03a80c311062be464e81990b7a2bb422e81788187056c09e814f025601d4085868300f2028667a92c7011602341b191010a16006c064917480eb053c0858683004601d4061819303e6028456a949917120fdc15d8be08327042c8ed8a7d03260b5c53886490381064e50c8079029e042c0c4815b027a02a467485ab0c7e33e2061c023077e2fca03ac14f031201d462a80590daa05ac03c8b0280eb053c0c9805f00f201cc03a818902b6042c293802315aa28640bc8af9066a51ec79a8059288612643be87870bfa0ba417586d50e8e1e2c37a8165037605240d086e30dd21b94221874307e60f841e6887508d214340618367072d064e011815b027a053c0c481930c6e18fc0b586d50e460be417281bd19c2371493a8203863a03b20dec3631d3a3a320c9ce8524ea3b2a0a7cb6500462cc451781f3156201e45ad814f123a50ba0a7c15b02de05aa085c19301aa008c0858b3114a62e240a780e5001a2fe40de813106d22fca0a7c1930216008c06a8b8914a6028c5f9410b8326042c51783810e3d042e06a81930406290c0a78a87021609aa0a7c0d50326080c072814f001a2a520a7c0d50326080c0c9827501ca286416c814f064e25da0a7c14f0cfa187c430802315260cbc543908f07f641ec1b690be840707ec38f853105b21e8c3918ac529d22be20fbc2d90e3d064e06c80d501122a441738c7300fa018c1ee8288829f19f419789d482170b6450c410985da082206ac2ed013739b410440239252026c06a814f0046039432481070faa1e3c0d8810b276a2d3a04dc10901aa053c08387d30e4603645488929011253a404d410992520424085c0d5029e008c07286131f720b8411f800f1d59042606a814f0046042407240d5865a50c4041859b032603545178b1f01b22d9410180a301c903560c981f7010603540858a910112164c639410b832650c42cd832d0406042c07242039cca501c43f837b229613e42df83b705a6474a085c1f70326020c06a810b0f461c8c10187f7040e163454942078efe1c8c09894e923562ed2101c65b04561404a748bb48217064c0fb865b00a6020c06a832d0c4614a411585010262163408a8bb52346170403183471da60f7476580af21b9035606a810a83ef146c0c9c2bd00a65384041832d02f2064c4f689f706de06c44f14193827a01e40bf8dd9031304ac0978a7c82ff33a474e8eca82f3048c5818ab107b22be20a7c14f16e624a45e082e71dd22a5463195130b7a06c4625414f990a2dcc4948bc1152a053c07280a318ed053e1af894b045e37845858e5f0125052e3138412822304c46314109843e2d9206ac33118aa458463080471df20392063c649257501163d98e3925fa171c022870080ef03f403b40b580fa358c06c40af81fa14ba033c0ff24b1016e0be818300925092029c05b018e014c05a80af234a12e419080d500ce1c948d087290f0a042460c942f14cd0426057858d0169031e05a80af0106014c05a80af234a12e4392832101aa016c0338b9b14762e4ca178787022251d2057c0c7064202bc06a40c7816a538402940af815e042402d8a5f02220c52057c0b500a6538408480af00b6044490e87230e8e0b9c06383210d2203547098bd0815f053c02d810900a602d45c180af022253841908dc703e6052a0a7c05b0212014c05a8111029e0bf409594e10641053e0a7917b11ca031c32d805b0c1e12c42de82f3179d053e02d8109016a014ca708321015e04ac0f981110297531c17e4111831e02d2084c0c700ce2f64084836106ca29345cd410980ce2f6402980b529c20c845338067018e016c32d84db0295031e05a805329c20c8402d80670212044460c8c37025e01c40638c2b19b62e6a088c053016a1a0c4ea4109816a0cb4057805329c20c8402d806702122f6461b80c71736374c533410981aa02d402994e10642016c6768e01047e0f7417d8c1d025e126416e405b80b62ca405a80670b1a2d1202dc0af05b2035459e80b500a6)) (q (ReplayFast.packedGroup 6 0x3542026c0530022013409785f90bfe12a43c1876900a22c1c8e48af480a3014c2d581a0809b013425c805300222d8c58085ab00f210843b387231b720be2026c011231e014c55c8b5716da16ac03c81f121bd010685b90b109963e32008c683002201440208099039a4b92020c041002201446a085350d06196414885b68083014402680110082450466391a500e2187c341847900d6017429a867105aa159432c8f7700a63d549c1829103c616ec743918d0912445402b832f0606343467281c112da0b64091405d808201ac341855709ea014466391410c3e200499390ab0b6601c402e827b06c201342cd82d500a60d1c2858013065e0c1c68684d712e225cc155914512e901ae020805108f21a0c8288541020234cc16a85d880a3014403540cf887e351a035c041009a01a400880410aca331a034c76100a5013600894e1242d010600884b9242e0044038861f00a612e43418527009a14e42a685451002350469992e508f201a409e865927060a440f18f0f05f617642dd8489222a44ac02082ff19ca52040e88e2b1f9a407486e40699a82102c3b5404d809a01468ab837d25be3802026c01100e2187c02984b90d0601340f685470a7a4b944008051073e0d7414b81e3027a033c1ee856505f645cc07682c700820bfc0848609092e01a40e4888f05b2332c1348f8b036a4212034c13d094a1e1c3a7806902be10fc096812f05b22892034c13702464d1c6e74051809a1a0c2a38658809b0044341804d25ca0a4c27a805300e23414067404d85f612e409e801100a6033c2b29173184203b4186859f008205841558c2526a63912020c4b90c3e3c3c010401180e2187c00882c3009a032407d80ff020603d403484b900d613d43dc8041027a4c8c745856900420142035c0690972004402680f5020603fc07d80cd0192187c035915725be455418e915f260200bc73384b900e206a4070863f048103862e581f480d701a40298011009a12e407a810301fe03ec06480cf212245bc91c8ced1b761b042b4805180a6033c31f8ecb202e01440058d4705564702034c011009a03d408180ff01f6033406486831c0a01a48ab92df027101a60298d5b0d06381403880230c961d848b78d8722ea1b04128818b1a1a25c44b991c912e9013600882c3009a4694171404d8022013432b853321c2350403480dd07a901a632b90e10586187c5ea923501c10136161916505c5010614692c08023187c00882a100820134035871b0022483c30f82a1008201342fd8801040e23fc156820b091d0136038851908090106008920f0d06013441b94e10082013400882a10192450403480f127de040430f856d004209bc0ab40f18d06475417f817a8083013400882b3008215b2034c04d002212248a182b3008101360088069009a01a425c80cd00220a8403880230c3e03c42a6853d1002350402e85b3020a43447c884cb2191041609e80530c3e18fc182826505fe048c21f820281e301a425c80c9002201c4082853901e218fc2b440f1827a03c2079c021001503c630f90330a3e36ec01093452902048a034c4b902a901362448df503862132008c04d0022195c14f871b039a3c3c03482070a2e06f2034cf0f0c3e01a408d86c080d3004432b84f5053e03c4026823701e608249f7818b1a1a048c03491a305560e6a104d4e10279081e07088e323d9073630f80f70a6a20046a0847923cd04e60298cc700e23dac3b0404d802213d429985470a8a34cc09c84b900a604f407880710c3e1a0c8478e8b019e4d748b7856901921b0431f804d00164d146a34139802214cc81940118e36004405684e8802304e425c92c70c3e073420180110ada42448b78ced0ad23fb4360863f0016107a0fac68310a900460088cea839b14e407b908b091d04e6a70871b0271070620493430556339a09cc683234a04e407b84e882af34341d94139a2661572020c639037a145c96f91410082172c66283051d510106a36861f054240849f78703024601041f68139087e3bba020c1bd0a2e4fbc82c80710c3e3c3c29280cb0c3e09bc1128123037a4694038868302ae19c487183df087e1c1400086ff0082091a0dec1811a8106ee2d78e011f7e16a20c4cb2f031229420d0c079084106260d081890171068609880b8833301c4011418980a623c40c485bd17be11745c3820100c6064e5e9802283130b7c09383dd07c6192c5ef83a1004505e64448a3f025e288a0bac0d9146a2c947ad8b6a82df44748c1835682cb3d8c044414f8602537a0a4c2c12635051e556834f165904663dc84752019044680291a2821f1a7c29f410d89e6008a085d2130b62440c011410980a616ac029859f0b3615a411f81f50e521e1455a856707ba2bf42c38a1c81cb0a44003406d8a2a068c03640c3a2d6014a03ac59f00a501861b28462808b0d940228e3a804701d40618c77152a01840118c631f0a04c478691ab0bf25032030c06100ea042ca708b72804701d40858023021219fc34180e5152a2fe45b9894b0b7a312c22e8111178246841b287230e8e4884585410980ea042c08482bb018616f4625410980ea030c5e0807516e62a5408891a10e5231dc3c291ab18c5030e03094e10215018603a80610216008c0498119139225dc41880c30b7a278c22e8123021e0b6416b8939022608fc67689fc8187) (q (ReplayFast.packedGroup 6 0x6642cb81970416189c215867306c216fc910833b067a08b42fe85f300ea15fa01bc06d00f6063405b81b302a619340ba81551e16461427c803701b206640cb94eb034101c603880d882eb06cc0a980b302ea37e43d1806d280e06647fe80d88387174412885b482eb01b40e187a70366054c32680b30fc646140ba407b8366054c326806d016e02cc3f1918500f645940868139032e54349e1407b8366054c059807b016e37e43a380d902aa01c60fd807080f701b40d981530c9a02dc05981c309ea19fc0cc81b102aa068424e86b909f2189c2158f0f00f60d8448386d080a7107402942798842014a13bc41700a509d620c805280f301e4029426f8b4a014a135c41500a509a620d805284cb0fec029425b8b56014a12bc4c7094506ae26381aa804713ac011425589da008a129c4350045094621b8022848f137c01142458872008a0d1c1a30045090e24f802284831284011423b89e2008a11bc67d09dd08d61788f3a845f0cac739421f9d0e1172038d34700e100de0fd80368423437c02941b38c7201b60368211038606cc48142118422054c07a80b31ad608bc2789447043d08be07a8d6b016603645d181a0842335ac01180f50c9202cc3e68799042216fc2da84231d4e068210fc155056e01c2108c023016635ac61d81a080db02dc07a81c308ba054c036822f01b101b60e1845d02a6361405b80f5036201b40aa8237004502ce0e185bd031a11746c280b301ea08d411d806d01b102ce0e180b70b7a063422e8d850626008c09c849b043e02cc2e5821109a605d421184710d7908460d08627016e0d1c09c80b30b96082c2de818d038611746c28313043e008c2e987950f261e043d1942f0126090406c8f0f0d7a13d427481ab1ca246ec10880530b623a2c6f98e06848306841208155016e07ec8d740b3848205542de818d038611740a980b729ca16dc11d821f04f603d4121879b0f261cdc3d1833d06c2189c059867b0ac60362121c5bd031a070c22e80b729ca16d4211821f0046134c24e81a0848316f40c681c308ba054c6c280b706be06c406c823501ea0c4c01181391d263784049423b8046054c2de818d046a036405b81b102aa08de1b28cff034101b627a8435242610c46d7806c846b070c22e8153016e08be05181a0827704c40c7406d827601b4019406180c203b2115c47d01b108a61d28d74844b12dc02942238e5e1c8c90e8e2725d50036006941c80bb003402e4175801a05d20b2c00d02c902560068094837300340dc4093801a024a10fc00d0a8508360068508841700341a84209801a0dd2103c00d04fd080e0068dbc83eb003466b41f1801a18420f1c00d2595074600693e4839b00347c341c9801a451a0e1c00d117507060068c5a837b00345dd41a9801a31f20d0c00d16d506760068b8c831f0034620418d801a2d520b7c00d188d05ae0068be282cf00346264161801a287a0afc00d14ed055e0068a9a82ab003459b4153801a2c9209cc00d16c1046e0068c52821f00345e6410b801a320a084c00d18e1041e0068ba4820b00345d840ff801a237a07ac00d170103c60068a5881db003452340e9801a2b2a063c00d154502f60068af2816f003451a4071801a2ada027c00d151901160068afe801f2a0c006c00f001a06bc05b804f047e01c402287cf017a37dc7d387d30e46487411180c7147902f6006800f0f9e06bc05b8071008a0034027823f0c16504c1ac87d30e46487411182fd0c9204c49da8ba0816f003c31585b1008a014c2d68071001e159c2b483dd047e003405b81b1035e484c7d380230fa61f7408787230e9e02e490e936501e24d046ae40b7801a15a411f804500a616b4038800f0c563e9c3e987230efe48740d7810b24262ecc0ce922b004501c60388929001a003c0228ff3016e02f459391fb16ad02f605b807106be003422391f501b2003c7f981070fb61ea4022864912324aec5a640b780e224a400681070fa61e4c00792130362008c05e80d901da06346ae8b5e80e3003431581070fa2447c3e9877f1f72003c0d780712426008c05b810b16c502de3e8911f0fa61e4c0a98189163a0d9405b407181d216f403840e996a62d5c58c92fb1655011607480450b22008c0b780f5001a2c1a07ac0e90b2203a4022802309fa13fc9bc40e981d2011407a93990fb603fc7a78a1681ff03a407a80531e3601142a88af681eb00345108f1b160103a65068aa5155e011400680a31571011608387d30fa21dfc3c9911f01ea003c0068de3008a2ab45578ab515721ce48b8815303262aaa022c1070fa61c8c07a800f0c5601140748a0e808b011408387d30e4603d43bf82fd234208fc5608e0f1e0d011607a800d1bc6041c3e9872301fe182c3ea8fb902624ed45608b0115d601140d880b881ff036450d834b084903d607a804f1d0e06ca07ac00d1d0e0bca078cafd175e416c63740ed946e2c9c7ad8b6c80db006c21a8cdd00da4534056842c81c3139c01140b38cfe5182038c60b0f563564a38406b87c6014a02ecbb11c7a2d8202bc1312a4d0146059947c809b12e40298011009a0f8c1f083e515ea31244f485ab00f204bc48d8f3500b2526417582e90daa1c3c3a38ba70106110c0b5816717ca1cf40e382d9072a0dcc15c8276809b12e40298011009a048c4f489fb0b5645148568db9031e) (ReplayFast.packedGroup 6 0x52604480a5814a080408640bd81aa16f408d818f042a057c0b594e90e461d1c05e923a81e33a1c06a80ad00a213d408b80ed01e207c406382e702a605242da85bb0b7e09ec3328505009d054e11f8203127105261b2856d272a088c1538747080104667c98249050a0a5208bc0d51d0e029408781190b7600a4211813102a6384408b41199d0e0294098849b0232108c0a9823f0ada0f7425481490ef9054e17e87210293461475381bc82333a1c05285b50b7e045c1ee84610ad9045e098849b09521df43c3911f0e560be40de85f31fa903a61f5846120e102b627a8d8504a606b42da85bb050a024c0568339048600ca056c4f50482068c070914d015a005a052cd8529d208043908253241216ec13d828526ea0654049c1a504aa0904019405181aa042405c800f020a0744173804505b248840288747032e1cbc129853726a9023e0098627043e023c0cc84f5258207340f880a50172041402283ff0e421d1490e8093244102960cc867f02d204c40ce80e928221e1c3a7872b24420bf4049c361047e05ec756408f8026087c03e81a9001a055c047808909321ca41008785032612a2047c00d0849014e0298013012602940978627011e04641ad9001022e13e408687550efa46147e493c2823304f410d820d097e3a3a08bc68126f9023e04781bd01260294097801305ce336c0c98f56814b0704047c053014a004c25f862703ea04f410481bf1d1e086c04783ab0d02501c32c81df00aa0432052c05301265264a3d877f0f46029410f8012814b0594298808880a7014c0cc81cd002613d433f80930982155c70284f9091207d409e8e8f022e029435e81f103e636740ce40a5a9a613a2029c4c1002613d431381f5027a05d4029913f1ddd014e33f88011bf6077410b403784ca01d402940139ad600dc00982e70c9a038c0528297204902960528012822f49f408b40138c72041407180130372041a009c0e30026041c0a980e90c1e0464122850f0b6a082c75685bf0b4208fc36987bb0e46421ca0241199d0e04642878149034104660098e870232052600d824104750466211810701d23a1c071902d0ada15a41ee859b08821dec3e1846f0da647bc0ce40139d0e004a071ce870232038c10a8013802621f417a82450341038e2de80e28243091401940e3831e02cc071815e823302cc2de815f0c72094410a40e385ce1934a89813106d216f40b7407f8b7a059a032c10d22c9015699882310ab1009e8618f8f099642f2012c32f29c2188c0ad943122e6489c32980251afe009c8628277053642e4245843d20d2115402a90132106019480d8e5302a201fc0f38d35160901fe03f91c5046901960328d7e80ab0cbc0128027218a015414d406584da166202acfbf0291009e9138653065e538403290d2804b0cbc013829b1af23a1c9138653065e02ec8b994310c4609a485990bf25be0f3c207915509060094071845f00aa24048ac883d0ad2182409083af052645a2071d30319d9009e913865329c20cbca18815b004e01946ba80e301be11e4863931b0bbe41ea071c48b04d242bc22a8e2d087a21ac83d82730f6d019608c848a804f5384245843d065e45cc798932f1d0e02ec13582751ae635f422a844919a235dc01380e3022a019425788111a061dcc23581710d6e33a46698d2481c715cc2bb8d8100120b3c8244065822a14146484027891611246bb8d7d0c4615c41e5846d00ca0fc4245843d1e6216542c7824d04ba11e401389110926358469280e3084e072c3b7876d088a47fc15782c9183e35c214dd0d304ea35e20a4d2270ace50c432a90e501760cbc8b994e11e62122c0a48fdb08aa1124151801326fe20f209dc13b1d89042e086845e81eb042408580f523550a5e0c7813102bd0a5615284510b7507660ec8f52851f3e9488784cb22090a266798ef304ea3b820dace2f1f2206d476542839b36132c6d0427f81da04c4082427d839a37fa128c201031d08ee31389010c1108562de8106837301ac7be41b384b6179a0d2c243048a095205ec16b05b202f208bc20b0b6201d408b41a1a05a3ab208bc1b100f61a1c08b81990c4e06840d98677200219cc1bf81ab034a11fc71285a28367045c0d0916500f614d477941a18c4e0d1a08bc1b106be01ec34391630ace06bc08b823b034213842d980dd090a06ac6c381a59dda3bf42658e7c834306c49c985b4831b35ac01b4175827a130476641619b0242ec13b90c6827733a413b8ec681eb03d409880c680f701ec0ae8d6b02ea05840d8813b006d058603d815d1ad60d7c2de816104b605e432593b705a608520bcc6870476458a0bac07b02ba003c027849902f206640638649036205d40af417980f605740bc81b102bd05e6325800f009e12640bac5bd00d63cfa0b0c1b902c1057625c91a480f701ec0fa91a50a8e050a03dc1f5010601ea0aac179010901ee0fa8687065a01ec1af83ba81e7275405bcded082244d46c090c700f20aaa03dc1f50c460cb403d819105a600441ce8379036202dc11d81ab02aa16f48b080f3022e0a3c6f240f381e625c20aac36103ea0cb46dc80cf04b645841868ded1a7102de0a181f480f707d4343832d034901c67a0815d1fa101b623b9330806f02dc05981b300da054c326807b031a05d40aa87af1bf21ec43a3803700e2193478592090cfe)))) (q (q (ReplayFast.packedGroup 6 0x19450b8af70262020c0008ac323421ca43c2802f094d00560068083000250c43118015068e0f1a017c0650bfe33ec1ee8ecb001a00e48d287f302fa014a00ac00d02ba00e402380650d0a0d7c0418015022a1234115861b0a0252ac02f8361230208ba00ac00d0106016c8d294310c6a0d7c12d815d0072011c032860f0d0a00bc03e8a9d10c62a240448867025204cc32480750b82126413282e709561d4c2de85610abe29cc00a82590232361400b808f0ee6398429185590a0a1194808402f801a096c02d8083000250c41af8039008e1a1402f823f23021964217822f06c202040178a8501c601ac0868a78810301d477c8707098604342de8a6e80b700348d294310c6a0d7c09280390d0a020c000805f23021f9479e81a700b606d47d5829920f9017e006868506be000432c803920ce093c00493ef1226550c7c98459179500e68b0800c805f011ca418064804701ec7728064800300348d280010a9a000e0808493091611e40014001801a011c03291a50722008c293815d00f614e42a2813d1d0a3a747678ce90396017c0178ec7027611b43f380010072065499e800b1cba02141e484af2a4e0dac4fd4039801a057409e807b234a3a7467487e70072000474280eb0a723b3c0e58527072239bca128349040a397437c86af014e10f48b78ef70d8100be767915522523b2401783d70672418c0704023801a122c01184530285008e01180fd0916361489d4023801a45840118475186a23647388094804700340408023008e1a146df80cb02060f04072856c81033cc4245844b021a39c40d58081004d008e798848b08ae4eec07b8095227a11d499980270045011e023800c818f070c04a40758c32186c08a4065801a031c0ae80d9066201948b0848b00ea03a407a806b16a6099477c90bf22ae2d5a07ac00d00ea03a4063815d00ca122c06c833122c22d7c8448ef9217e455c5b140e980ca2d640358b4c80eb0034063833101d20574032848b195e458403a90d3195a10bc07a8b4d0b7a1eac3b387bb04f209b490c40f5801a031c198916102ba019424590b3237a42fc8448caf195a45c4132878528062d4a074c00d018e03a45568aaf0662458403f8ab4816301e405840c7801a0cb406340f1801a18fc0bb8d371dc209ac77940c7801a04f48d284bd00f604dc0638ec501d203b603c817e81d30194a3b40c7801a04f48d284bd00f604dca368ce922c201e455a91bd155e0994763406580ca16340064065801a031c03281b10286036408680e916da3c0408a40e981c624245198b7f032e20746678b2280cb00348d28011097a0cc40a580d900ca031c0748a33022a1b8459140e9801a004406c806501c622ac10740e389f618741328308818f00348d28a2b16b22d7c0d8814301b212f40868ef9066224245b1814b163502f612d8a0c80eb01d412d8ab481670ee406c40b184b633e2051c80500190256807848a808345548af8041005e0762049c26904d6364a030d0fb04ee368a020c28f0082018413482831a31018687584cb1f3101066d0826921e1009e013804080bb44f497b80c280a7103c061404f825e01640cf4045801a18842d78fcb1c0100a605c80b103f1009e68a8277004d004e112856500d1003e06d91a6801b0634009800d001e0d7c07f827f008a3784029400f9252004a006c60f00521934173800f0ca21cac17c801300f60032007c05d0c1e00a432687cd0f0a0b9c07a800f03c2544c027400f801e028c0e0405d8c9a183c014805d09f2498202ed40700250116014805d040e049a009c18d0026078c0148e3d01aa0672009c013031a00a406a8207008a031c0f880608027004c02280930c9a087c07640938c72011400981f10d7a055c0c6860f00521eac3dd87a30c4e03b4231836124c2152c27c80751b9a082a022c18d008a00a40988091824e04c4290404581aa063400781050c9a0244084809305b20112049c64d0c1e00a411394e706c201f4215827d0331024605c800f005235ac15a813880a3095c1294043894e502c21240179b0a043412980930b6a16ec07480330482047c0d180e10c12005c3138ec28053010c02885bd02de038c08d809100522072048c5bd01c6046c14382150146057a021c0510a4e3a1c6c28091012a02cc08682530cb216d42dd80e90066090407084850cd2010a059c0b3043e014405e810504fe03b40788f690efe043c3d185291b5213e4a03819c817b014405e8fef0382014405e8fef0166126c02783ff01f102f6059821f00a2108c2dd827b020e1cd43949375032e132c007915d07ba15b411f80bc820f108c2dd827b016601443c287a90a5213f426584c926ea1cc48bd80b3043e02f411f856d1d5a0f7428784a5021103c6082827f282102f690e827f05f9025674380b3017a01440488527012a3fbc078842308e1025632b8e5109760d7c04a8d85043e094c0858093043a04d499e8d2d031503c674380b3017a07c432b821f00a224247f78197084604142878116817b07c40e080a5039102466c2802d0062092414285bb04a6095c6008eac80ff45c4256803680a33a1c028835f016602f405980510b7a063c03f815f02de05e410081070122240c17281c4817b087c8da815300f9023e30e865b0b82141c21182531d4e141472a405181663a1c04780d5017a0144078815382ae) (q (ReplayFast.packedGroup 6 0x48bc417f800248d20becb95001905ee7f6800c82f300047fb41758002404a0b8cf2f001905be4ea800c82db36dc00640d1800203420b5d1570019059e0008dce82cb00046e24163800249020afc6c100190576000831882af0004362415380022b5a0a6d5210019052e000895a829333b400641478002258a0a1d141001904fe00093d68273473c00641339a820032094cf9d0019047e752800c823b0004918411ba2e6003208cccc70019045e000931a821f3314006410b89720032084c6410019041e31d800c820b19f400641018d06003207fc621001903e60008bfc81eb000452b40f380022e3a075c00114b503a6000881e8173000405c40e580022b42070c00114210336000838e817b000417140bb8002086a056c0011389029e000896c812b00044e7409180022cd2047c001154d021e0008b38810700044e540818b5e003203fc63f001901ee31e800c80eb000455d4073865e0032028c00d00a2001403a80731d7a01ec76c826919e65474777407b80ea01cc75e800122f24b7a03ac59b000a3b84144826b1dde52cc76c4073800a01cc76c826919e63bbc0c3817680e73a842ef8ef480e30f1c00640678002019a037c015142901ae00a897280cb00045124063801a0cbc002405f8002062202dd1490a61012e006800100962ab402d8005065e04dc02f859b027a02f403180cf03e601bc13482891db23a346e292de80bf04dc556805f1419012e006805b000a0cbc09b807905b2096c0258191213a18fc84f4063826e04f405e812d03e633cc1b18e8c80970034025800480bf0034096813d00a1016e000800d000a0cbc09b80b9027a28940968001001a2a9c12d8051878e3bca025cda30c7e367a01ec015145500d6311800c800b001403290be800b0004006803500960024028805b00be0334232848123e643446bc80250aca42cc01e8063000a45e483e4063a19e00d40ea81cb00c50196028805f019a47cc6bc823f053609dc217405f809601440228411217e017c06185650535018e7a081711fa1012e02880350096003401f85af0049012e006803f004a4f9c06f84110095017e024805f1c5d014600690cf0ad218d4028907d001a018c676901705a6098413680091af24fbca764051801a018c676856d28ae4ce4127800927de097c1b885bb005a00c4028909080c701945578af70ada240c1ee8ac300c6285a032c00d19da00d486784b900ca01f45878e0f00fd01960008065156a2b6457e88031439019600682651df242fc8ab804280bf433c01a817302fa060c7a081d31d9500d686784bd006a016e02f805b029a056c09e405f80be3f440ed815b02b20474006862305e2182202fc05b1af2056c0b18e6b219e3b2c0b680c308d60374733915e80b7056c02d944501160234765801b01920564038405b82b60d8a029d0f5001900d60068011027a3b2c87a803520fa064402d40358246149c01a8d791f56017c139826d01be434c0299016806b01241b1808b011a38bc7e8801b006a03240db8d1d02b2071c7a0405f9af23eac139826d21a6405c2b292910185016e0008123097a45e4006868301e60032029d46900971594061404396022c1c0008ab9144200dc588880315b50106006868305aa16d40d686252092060201bc00d00822bd43418b07160201ac8b887830ed21de42de8441006e108c58985b50c4216bc7008fcb13aa4ebc2c540418002003402081230d062ae44488adb0576288405684dd15990106a70800c805f036454e8015026202444ac85bd189e00a610f8148803f4b7c8aa915f003e0f5c043804101c10056000800d002a02e4029802929c201f40fb800d000202e4a70807d03f6183c017813f0a620d843d18043240e29345604043800200342cd80b929c201f40fd85bd15d616bc10f8afd0e3e04fc13285dd06c247e48748ed4805f0034a70807d065e02ec012917300962c0440e85db174500a6000800d00a6188c00a813d008601f410d8029005e04ac25e8e8e805f000405c8123111a1d343d48001017200bc66689f48087000400680530c1e02e400a8011008620ac09189f50c92011c4f0821f010a02b41b28cfe808f096c971404380020034008813d00a6183c05c81f30256011c58080430c9239fc2de80731581010e0218aea80a7000405c8aad05b2016c09b871900a61d2c5a5869d0b7a06ca02dc001001a02e455682d929c21c7c03e4053955a096c0068623002a000400680b9155a0b6438c874d0f521d24388815b00f200bc0a38b63047e3eec676907100fa2d7c20780a904ca08a2023c0790dae4d1a021c001001a04ac05c80110d0602a401c8b0112820aec5604039801a01e40588ce90c7e33d200ac01515ed00be000800d04b602e416c867d002201f40fd888d0e961d3434e87a90bca43342964015801a000405c82d916b2005403e868329c227ac0eb8ba9057607ba00ac00101720b64000871f01710006006832d001a469400a800100f612f2000c00d002a04f404180011d95008e7bb8eca802b003400a815d005e00e4011807d0932020c0214039805e005401c804700a62bf477c8b0080a7003400a8053010600e4023806500b63be450e94e91591016e51094e91599014e00687290f521cac03280150106011c6f1860f0ca214a42de85011d0e2bd45108b01014a2b32017c00d002a) (ReplayFast.packedGroup 6 0xbdc390920902461c8c3a380271a121ca43c28019032a01ac01281311e3e0952012c00300e601ac09b8639010a0b9c007823f05ee1c848c28011020a00d4211802502d24c7c4ba84fb12f10096001800b05fe003c0c98021004a01a4129802d8022122a012c0210aca0462007c00300160bfc0c9807302460e2c1b0802300421c0c08b818300d20f7400780250062108c0168253000601cc0358639010a048c09b8011020a00d470e8169016a059c4ba911927224882018c00b0716060c08b845f005b000c005838b022e0b4c0398639010a0d84028800300e601ac09b860f02ce04c439d8970804b195c012400f800618e40398085024604dc13d828d09ae088c3a3800e8017000c0398011017618e401580230042043c08f800b013a0b2c2d9802d1a02493c0c483a7006209540198d0d024600ec14981830e0500ee001863900e6047c087800b005a493c0108011017600ac04e85b3004606241d38d01006209540198d0d010a19340918657021a06c408c859b007e466c01d403f81760a9c4f882d325a225c201dc02104660462019c0030042046403992c702ee08cc0c540318006008408f8011006a041402a80c900e600b492780bb005600c40468d0c8063000c0088639020a01cc01a813700d602140b4897512f6038c4bc400b800600b4011818905de047c039924f0042004409c84110c72340408780bb0056196c01a85bb01ce34340918033001647a401882530156122c28590e320ee073c7d1403382fe3cc40098702806316ec04f8120805b000c011803505e20c3c194402b800601cc09e4027a442029a011c003060a00d40108119021e16048db811f047200c40168257048e16ea010c003002201cc25e401d800601cc09b80851cc601aa00dc1a902ad00660018073026e1ed4042400fa442059a005c011020a002a004c265203d001ea368ede800b000c034807f00c1000e0038003020a05bc004817b21224fbc00284490b750026003801100a6001c001811b001204140b7803b0aca394c1f683eb047a00ca005c055023d00260048099013a001c0089069033a42aa004c02b00320fbc001c0070022000c06280d30289000e0038105000605bc0b540038ada0024061800b01ee000a005c01d0012030c00d80070022479c02e800a8007006c004801d000e0044061848b006a003c1c593e71cc20e141c681050006069c14891990b6a031c33880268007001c00880a3091600d46c2902d215605040ff800322f90076003810502dd00260038009002201dc002401b8012003c003811b006a043c8cd801b003a030c0b9814d018246dc0bd401d800e047c0088f3100da031a00dc0070b96043a007c0070022003a005c4790265001e00380090216002c90b81490035002e00380090216040401a816f0016104413880dd05da0084045400b800e04040b78023001605c4004810b003a159401f8181016d00fe005825926890076003810102de0024003810b0046049406193c9003a520409b800b1bda0aac0b3816105b2052c83d401d800e0024061810b007e008c0af80db2092007201fc007020205bc01dc02d006a3a42011c00b000e05c4004810b020205bc00d813d01da008c763813b215a1594002803b02a214e43f38c9902fe330c6c1401d9bda0582006c0151509002e00380090216033c00380090216010c006801b0246001c0b88009021604f4011813b000a159429c815127921f9c64c8d83101a002a006c10102dd001e007801d000e0204006401d800e052401f8044800f003c00e8049000a3ddc24584e32092001c05f90c71b0210f40ad80af04ee115485d40bf808617042b683dd160902be3db8e36800f138c0ba80072689022e06f819f02d9001e9f7800680930074004800f006a05cc024808b05da08840948325059a25849f7944f01f60a82045c00f001205cc01a808b029a0c8c9f782ef017d022e00e813f266e15b200ec009001e00d4125808b02e644ec01f801d063e19ac09f408b801e0034088800f001a159401a80c309163cc42718389265e4f9c3f2808b05da04a481680351e4e090c7a9802681170024007800d0aca030c79884e327ce00d4245838904960334a14890108660f6a00ec2cd27ce1d8a00dc035011a022c06580c9003a006c12f815924aa06d418f407780ee02bc09940c78916043412980c680a7122c002400f897a0026029817d0012435486781431d86003ca5f932f03d607a40b64009801205d400240098286002408a80d7037206dca1e80fd219d06e69f781b9007e53b20dccd7b27ce032c06f81458926001206bc0430a022c3a004c0d7028a06e40048143045a41b42708479000906e60a18145238e052c0dbd43d23e6372a0a2c1430289035e0db92d701ad06de2088475219d06d617680cc836703fc0408594835b42340d681a083631834307803c835b09dc0cc41ab802a2a02049c101264206aa030c1ad012601820d6cd8d21e609d487341aba5f2154a031c60f008d014602880630279000600082d0804b00046aa400d804a0032008c011001906a6161800c834b06ec006404d809a00320d1c001050106861aa800c833f00041d7419d80024d6a077c0ef001906661f4800c832f0b140064193846e00320c7c0010a2506361d4800c8317000415f418991ae00320c3c0011a9d060e00092a68303))) (q (ReplayFast.packedGroup 6 0x2400a80030ae2006c03c8023004e04f467a812f1bda006400240238026000c00a801b00f2001c00e859b001215c400685c105b20012006c079005e07f4027800c803700244bf883306ca006a00ac003002615c400a8131000e0074010813d00120b640188ebf0b7a05fc0ce814b00ce064477d8d3f0072170401189e900e250ec48340238ae2281c08981af0111005e03c80448007004c0258003000e020400b82d90046036438f8a328047005c003808105b2004409a8021026e00fc0c0817f0296040c47c85b6800b00140a581911b55001685286c90341000e00180d9002215c412c801705b20014010813701ce00fa002c005000e007400180d9002215c40a590650b6e05fc0c08007003a23e414580fb04c50016003801d002e0b6400180d9002204042b885bf008216dc46c93ef0046515c0ab80bd022e04740028771089e1572011d0310af6424a001c571002e149c1378007003a008c2df82d90b6e16d49f788d9096a122c0ba844b0892357c001402384de008400b8137003f0b648899368802f0024043808f0172001c00e801f010202442e08021026e04f402f806500f2461c09680a101b1004e011865b0c92003c0098016801f009403780290012010c0108123001e08fc003812f006201642de87f50102240c57892fb157d00a601081230172039409785bd00610096007823f01a201bc01280e11206029403a40258042048c037813d019e003c11f9071000e0204004801d0052079401284f50152024c67a8ee304ee3b6c0288449008100a60378021024604bc01840259436221c03e85bd00522bba007c00f0c92008a007c00f0042002409b8013808625440038081156a1704009859b2809004e0038081156a010c04785bd1556087c50680130e29008e0048042801f001c040800f004201bc00e8123019e009c09e919119ea09dc0bc8ee2802f0084091400f800e007401080cf02a604f405d8e8e800f00840038009026e003c00b8101004627d401a81090246096c02682d909ea15a409e8db904323b0200bc00f0012001c09b802313ea20fc503926b004a16f44f4821f002e25fc7908084804b0024003800f00463dcc09182d9004a051c7e04025800e193400d4023800e048c00781370ad208fc8ec801b81aa0212007c009000e035404a8137010a03a405c800f015a0294053400f8c92025a003c0250202008c003800f025e04ac0ad802b05763d3400d402b8c92033c05c860f008e29b2012c007001e04bc05c815b004a0b640674025800e003c09780b90166056c85087470e46033c011800f000e04bc05c815b0ad208fc8ec82f705ca026c0aa401380864b54047400f80260d84003803d149a003a009c0070046004c5ac812d1459008e003815b001236e2009c03d0c36001c0ad812d0002033c06a82d92442288c7f187470d9e16fc3bf85050b6a094c1088a28800f004c0038009035d004e0048033000e008c12d80128047008c02140138e4e056c00985671e0a3cac7db802480472ab41ae81a5155e063472480d8800f056c0118033006e023c12d807900760404084813d016200ac003403b82b603640c7805a806f00ec0198009008600dc552403b82b60124a22803a806f014c9ff87470efe0d940198037155a2abca178a0c80a7015401981f30012014c51b4055806607cc5114053806607cc1b28a0d006f056c004807904b6012401b944502fe058c6c44033806602e42b3856907ba08fc8c8403782b60b640249445007d00ce019803701aa056c09e8049142e25045614037806e3d3418a404982b60b6412d803903223b02022c1f3009d00fe03c825b034100de037815b00f2096c09e8f2b19f100ce0198009001900ce0198009006e04040ad80090046010c084804d015200ee0ad813d016100de02c87a326d200ba019c0090172017ca4c80d501e500c62908126805b040415d4003835a000a015c0f10005009e0778002804b066c0014023830e000a010c0730005007e0838002803b01fc00140138102004a00cc2d90171004e0018013030a01ec07f81ed01764f240b2815d0a7a151c689801f029e393c0d9858f000a162c74385690b7e0f7464d8497048208fc9c1801b0032007200dc011001a0054037803d0172476451f4019894a006400880371b7201e449540198f0e1cac36e874f0efa447c442805f27fe0e645208b1d1e922b0a009c00301fe042408080730175003e001800900e636e40aa812d06ca0002004c02300121cfc00180210012046401a81970b064cac17f810e801733d475f82671d550026001802b0042004403980bb00160c1c0078d0d0036084c004818f0026283416c806480271c5c00a40098006002c183802100e6004405d802b001e343474e800902560142004c00300160c1c0108073002202ec015800f1a1a006c17f80230326084c00980e101ea017c90b800880270044082803505b2286c3de806e801f000c039806b0006003c00d8021023201cc963800b05fe064c09b8639010a0b9c326860f02460d8400880bb0056008c2cd801312ea25ec05380270932187416c874f0c0206642bc90308027015c0ca850a801f000c00582ff032601cc09b8639010a0b9c09183610042003c11f82f70e421c8c9048747004e342400c810d005a004a00cc00300160d8403981370c720214173800f047e) (q (ReplayFast.packedGroup 3 0x2400880070102002c50486490006020c031800e8017002c0038081000206aa005c003025e0024003800f004e04f401c4009800e0204001800f0002008400480f900fa280c00b8a988013008400380810006003c00080090172020c09780790346016a004c021000e0204001800f00020b6438f897b0006003c16c8009000e166c0068d1b1fd6197400f40059b6a48ea000c009000200840018005017204c40098007003a15c409e800b0b82025401c8079009e009c0a3400b9df6052c8e38259011a002a000c013000e00740028571004200240538001027a03ac03c85c119ea1b2477d40058042004c003801d0b36) (ReplayFast.packedGroup 1 0x840048011000e0204001800f0002002c0418a0905b200344f2802d010a0c34002400d8002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37294 : (runProg 6 (evenMask 217) (s37294,get4 s37294 0) p37294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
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
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h40 h44 h46 h56 h64 h78 h84 h86 h90 h91 h100 h106 h107 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37294 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3899 u78 78),Z7494,(R u1 Z4 1)⟩,⟨Z779,Z4882,Z779,Z779⟩,⟨Z1787,Z5637,Z1787,Z1787⟩,⟨(R u57 Z2948 57),(R Z6942 u44 44),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z165,(R (R Z4154 u84 84) u107 107),(R Z7694 u28 28),Z165⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5016 u78 78) u106 106),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u71 Z2021 71),(R Z5810 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3294 126),Z7069,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4478 u100 100) u107 107),(R Z7828 u44 44),(R u71 Z369 71)⟩,⟨(R u91 Z1369 91),(R (R Z5156 u84 84) u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2407,Z6753,Z2407,Z2407⟩,⟨Z3491,(R Z7178 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z589,(R (R Z4752 u84 84) u90 90),Z589,Z589⟩,⟨(R u91 Z1590 91),(R Z5417 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2638,(R Z6847 u28 28),Z2638,Z2638⟩,⟨Z3710,(R Z7322 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4002 u100 100),(R (R Z7557 u40 40) u44 44),(R u65 Z25 65)⟩,⟨(R Z810 u78 78),(R (R Z4920 u78 78) u84 84),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5673 u100 100) u107 107),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u121 Z3046 121),Z6985,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z247,(R Z4271 u90 90),(R Z7727 u44 44),Z247⟩,⟨(R (R u86 Z1125 86) u118 118),(R Z5050 u78 78),(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨(R u121 Z2128 121),Z6247,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3341,Z7096,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z431 65),(R Z4559 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1389 91),(R Z5333 u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2451,Z6781,Z2451,Z2451⟩,⟨Z3563,(R Z7211 u44 44),Z3563,Z3563⟩⟩,⟨⟨Z625,(R (R Z4789 u90 90) u106 106),Z625,Z625⟩,⟨Z1637,(R Z5532 u106 106),Z1637,Z1637⟩,⟨(R u56 Z2673 56),(R Z6875 u40 40),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3758,Z7381,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4058 u78 78) u90 90),(R Z7594 u28 28),(R u1 Z41 1)⟩,⟨Z866,(R (R Z4970 u78 78) u107 107),Z866,Z866⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5715 u106 106),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R Z3118 u122 122),(R Z7017 u40 40),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4312 u90 90),(R (R Z7750 u28 28) u44 44),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R (R Z5105 u84 84) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),(R Z6689 u44 44),(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,⟨Z3388,Z7126,Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4618 u107 107),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1475,(R (R Z5355 u90 90) u100 100),Z1475,Z1475⟩,⟨Z2489,(R Z6801 u40 40),Z2489,Z2489⟩,⟨Z3611,(R (R Z7252 u28 28) u40 40),Z3611,Z3611⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4825,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1658,Z5564,Z1658,Z1658⟩,⟨(R u56 Z2830 56),Z6894,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3830,Z7436,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4092 u78 78),(R Z7627 u44 44),(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,(R (R (R Z4993 u78 78) u100 100) u107 107),Z971,Z971⟩,⟨(R Z1975 u118 118),(R Z5763 u106 106),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z3233 u64 64),Z7046,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4419,(R Z7778 u44 44),(R u71 Z333 71)⟩,⟨(R u86 Z1222 86),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z2334,Z6733,Z2334,Z2334⟩,⟨Z3443,(R Z7153 u40 40),Z3443,Z3443⟩⟩,⟨⟨Z551,Z4707,Z551,Z551⟩,⟨Z1553,(R (R Z5380 u90 90) u106 106),Z1553,Z1553⟩,⟨(R u57 Z2522 57),(R Z6829 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3647,(R (R Z7283 u40 40) u44 44),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z742 71),(R Z4849 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1714,Z5600,Z1714,Z1714⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z6918,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z3868,(R Z7463 u40 40),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3939 u107 107),(R Z7512 u28 28),(R u1 Z12 1)⟩,⟨Z790,Z4897,Z790,Z790⟩,⟨Z1791,(R Z5655 u100 100),Z1791,Z1791⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z6954 u40 40),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4170 u84 84),(R Z7701 u44 44),(R (R Z190 u84 84) u100 100)⟩,⟨(R u117 Z1067 117),(R (R Z5022 u78 78) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2071,Z5830,Z2071,Z2071⟩,⟨Z3317,Z7074,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z389 1),(R Z4495 u100 100),(R (R Z7843 u40 40) u44 44),(R u1 Z389 1)⟩,⟨(R u91 Z1374 91),(R Z5167 u84 84),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2418,Z6758,Z2418,Z2418⟩,⟨Z3503,Z7188,Z3503,Z3503⟩⟩,⟨⟨Z593,(R Z4757 u84 84),Z593,Z593⟩,⟨Z1595,Z5513,Z1595,Z1595⟩,⟨Z2649,Z6854,Z2649,Z2649⟩,⟨Z3716,Z7346,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4011 u106 106),(R Z7568 u28 28),(R u65 Z29 65)⟩,⟨(R u1 Z819 1),(R (R Z4941 u78 78) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1895 u53 53),(R Z5680 u100 100),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6992 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4279 u90 90) u107 107),(R Z7734 u28 28),(R Z270 u22 22)⟩,⟨Z1129,(R (R (R Z5076 u84 84) u90 90) u100 100),Z1129,Z1129⟩,⟨(R Z2161 u46 46),(R Z6329 u40 40),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3355,(R Z7102 u40 40),Z3355,Z3355⟩⟩,⟨⟨Z450,(R Z4571 u106 106),Z450,Z450⟩,⟨(R u91 Z1393 91),(R (R Z5340 u90 90) u100 100),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z6785,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3569,(R Z7222 u40 40),Z3569,Z3569⟩⟩,⟨⟨(R Z647 u78 78),(R Z4794 u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1643,(R (R Z5542 u106 106) u107 107),Z1643,Z1643⟩,⟨(R u56 Z2684 56),(R Z6879 u44 44),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3762,Z7400,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4068 u78 78),(R Z7607 u40 40),(R u65 Z62 65)⟩,⟨(R u114 (R u86 Z897 86) 114),(R Z4978 u78 78),(R u114 (R u86 Z897 86) 114),(R u114 (R u86 Z897 86) 114)⟩,⟨Z1951,(R Z5724 u107 107),Z1951,Z1951⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7027 u40 40) u44 44),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4376 u100 100),(R (R Z7754 u28 28) u40 40),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R Z5110 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2306,Z6716,Z2306,Z2306⟩,⟨Z3422,(R Z7131 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z500,Z4643,Z500,Z500⟩,⟨Z1481,(R (R Z5362 u90 90) u100 100),Z1481,Z1481⟩,⟨Z2495,(R Z6808 u28 28),Z2495,Z2495⟩,⟨Z3616,(R Z7256 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z713 7),Z4830,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1669 1),Z5571,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2842,Z6898,Z2842,Z2842⟩,⟨Z3835,Z7442,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4103 u78 78),Z7636,(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,(R (R Z5000 u78 78) u100 100),Z977,Z977⟩,⟨(R u7 Z1992 7),(R Z5772 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3245,Z7051,Z3245,Z3245⟩⟩,⟨⟨(R u7 Z337 7),(R Z4431 u106 106),(R Z7799 u44 44),(R u7 Z337 7)⟩,⟨(R u57 Z1244 57),(R (R Z5137 u84 84) u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2344 u125 125),(R Z6738 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3449,(R Z7158 u40 40),Z3449,Z3449⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4735 u78 78) u90 90),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1563,(R (R Z5385 u90 90) u107 107),Z1563,Z1563⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z6833,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,⟨Z3656,(R Z7288 u44 44),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z749 71),Z4858,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1735 u50 50),(R Z5609 u106 106),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u57 Z2936 57),Z6924,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3876,(R Z7470 u44 44),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3978 u84 84),(R Z7518 u44 44),(R u1 Z16 1)⟩,⟨Z802,(R (R Z4908 u78 78) u84 84),Z802,Z802⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5662 u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z3018,Z6964,Z3018,Z3018⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4188 u84 84),(R Z7713 u40 40),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u86 Z1107 86),(R Z5029 u78 78),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z2080 u120 120),Z5846,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3322,Z7079,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z415 65),(R Z4510 u100 100),(R Z7848 u40 40),(R u65 Z415 65)⟩,⟨(R u91 Z1378 91),(R Z5177 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2429,Z6762,Z2429,Z2429⟩,⟨Z3510,Z7193,Z3510,Z3510⟩⟩,⟨⟨Z597,(R Z4761 u84 84),Z597,Z597⟩,⟨Z1606,(R Z5521 u100 100),Z1606,Z1606⟩,⟨(R Z2661 u113 113),Z6860,(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3733,(R (R Z7357 u28 28) u40 40),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4020,(R Z7584 u44 44),(R u65 Z33 65)⟩,⟨(R u1 Z827 1),(R (R Z4945 u78 78) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1902,(R Z5688 u100 100),Z1902,Z1902⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z6997 u28 28) u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4288 u90 90),(R Z7742 u28 28),(R Z295 u78 78)⟩,⟨(R u7 Z1139 7),(R (R Z5080 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2209,(R (R Z6555 u28 28) u44 44),Z2209,Z2209⟩,⟨Z3375,Z7115,Z3375,Z3375⟩⟩,⟨⟨Z459,(R Z4587 u106 106),Z459,Z459⟩,⟨Z1439,(R Z5344 u90 90),Z1439,Z1439⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R Z6789 u44 44),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3593,(R Z7243 u40 40),Z3593,Z3593⟩⟩,⟨⟨Z653,(R Z4814 u100 100),Z653,Z653⟩,⟨Z1650,(R Z5549 u106 106),Z1650,Z1650⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6886,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3784,(R Z7413 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4078 u78 78),(R Z7614 u44 44),(R u65 Z66 65)⟩,⟨(R Z938 u27 27),(R (R Z4982 u78 78) u107 107),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1957,Z5745,Z1957,Z1957⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7031 u44 44),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4386 u107 107),(R (R Z7760 u28 28) u40 40),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R Z5116 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2319 u46 46),(R Z6721 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3428,(R Z7135 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z519 u27 27),Z4655,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1495 u125 125),(R Z5366 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2500,Z6812,Z2500,Z2500⟩,⟨Z3620,(R Z7267 u40 40),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z720 7),(R Z4838 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),(R (R Z5588 u100 100) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2865 117),Z6904,(R u117 Z2865 117),(R u117 Z2865 117)⟩,⟨Z3858,(R (R Z7448 u28 28) u40 40),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z155,(R Z4118 u78 78),(R Z7650 u28 28),Z155⟩,⟨Z986,(R Z5004 u78 78),Z986,Z986⟩,⟨(R u7 Z1997 7),(R Z5788 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3257,Z7059,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z361 71),(R Z4436 u107 107),(R Z7809 u40 40),(R u71 Z361 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5143 u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u126 Z2377 126),Z6742,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3455,(R Z7164 u40 40),Z3455,Z3455⟩⟩,⟨⟨Z579,(R Z4740 u78 78),Z579,Z579⟩,⟨(R Z1578 u27 27),(R Z5392 u90 90),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2613,(R Z6839 u28 28),Z2613,Z2613⟩,⟨Z3666,Z7294,Z3666,Z3666⟩⟩,⟨⟨Z762,(R Z4863 u106 106),Z762,Z762⟩,⟨Z1765,(R Z5616 u106 106),Z1765,Z1765⟩,⟨(R u57 Z2940 57),Z6932,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3880,(R (R Z7479 u40 40) u44 44),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3994,(R (R Z7527 u28 28) u44 44),(R u65 Z20 65)⟩,⟨(R Z806 u78 78),(R (R Z4913 u78 78) u84 84),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1828,(R (R Z5667 u100 100) u106 106),Z1828,Z1828⟩,⟨(R u57 Z3029 57),Z6969,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4264 u90 90),(R Z7718 u40 40),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u86 Z1114 86),(R Z5037 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u57 Z2086 57),Z6075,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3327,(R Z7085 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z424 65),Z4535,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1385 91),(R Z5329 u90 90),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2437,(R Z6774 u40 40),Z2437,Z2437⟩,⟨Z3521,(R Z7198 u44 44),Z3521,Z3521⟩⟩,⟨⟨Z615,(R Z4785 u90 90),Z615,Z615⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5525 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2665 u113 113),Z6867,(R Z2665 u113 113),(R Z2665 u113 113)⟩,⟨Z3739,(R Z7372 u40 40),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4043,(R Z7590 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R Z4966 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1914 117),(R Z5707 u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3114,(R Z7004 u40 40),Z3114,Z3114⟩⟩,⟨⟨(R u7 Z306 7),(R Z4307 u90 90),(R Z7746 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R (R Z5087 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2287,(R Z6653 u40 40),Z2287,Z2287⟩,⟨Z3382,Z7121,Z3382,Z3382⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4603 u107 107),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1469 u30 30),(R Z5351 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2485,Z6795,Z2485,Z2485⟩,⟨Z3606,Z7247,Z3606,Z3606⟩⟩,⟨⟨(R Z673 u30 30),Z4818,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1654,(R Z5554 u107 107),Z1654,Z1654⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6890,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3826,Z7420,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4086 u78 78) u107 107),(R (R Z7623 u40 40) u44 44),(R u65 Z70 65)⟩,⟨(R u91 Z954 91),(R Z4989 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1968,(R (R Z5756 u106 106) u107 107),Z1968,Z1968⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7040,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4403,(R (R Z7765 u28 28) u44 44),(R u71 Z329 71)⟩,⟨(R u56 Z1200 56),(R Z5122 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2325,Z6728,Z2325,Z2325⟩,⟨Z3436,(R Z7147 u40 40),Z3436,Z3436⟩⟩,⟨⟨(R Z541 u107 107),Z4672,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1499 u125 125),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2504,Z6818,Z2504,Z2504⟩,⟨Z3635,(R Z7274 u44 44),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z733 71),(R Z4842 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),(R Z5593 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2876 u120 120),Z6911,(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨Z3862,Z7454,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z161,(R Z4135 u84 84),(R Z7689 u28 28),Z161⟩,⟨(R Z996 u28 28),(R Z5011 u78 78),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2013 71),(R Z5795 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3261 u125 125),(R Z7064 u44 44),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z4462,(R (R Z7823 u40 40) u44 44),(R u71 Z365 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5149 u84 84) u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2401,Z6746,Z2401,Z2401⟩,⟨Z3470,(R Z7168 u44 44),Z3470,Z3470⟩⟩,⟨⟨Z585,(R Z4744 u78 78),Z585,Z585⟩,⟨(R u91 Z1585 91),(R Z5401 u90 90),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2629,(R (R Z6843 u28 28) u40 40),Z2629,Z2629⟩,⟨Z3675,Z7300,Z3675,Z3675⟩⟩,⟨⟨Z773,(R Z4874 u107 107),Z773,Z773⟩,⟨Z1771,Z5630,Z1771,Z1771⟩,⟨(R u57 Z2944 57),Z6937,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3884,(R Z7484 u44 44),Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3903 u84 84),(R Z7496 u40 40),(R u1 Z5 1)⟩,⟨Z780,Z4884,Z780,Z780⟩,⟨Z1788,Z5645,Z1788,Z1788⟩,⟨(R u121 Z2956 121),Z6943,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z166,(R Z4160 u84 84),(R Z7695 u28 28),Z166⟩,⟨(R u86 Z1054 86),(R (R Z5019 u78 78) u106 106),(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨(R u71 Z2022 71),(R Z5816 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3302 126),Z7071,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4480 u100 100) u107 107),(R (R Z7833 u40 40) u44 44),(R u71 Z370 71)⟩,⟨(R u91 Z1370 91),(R (R Z5157 u84 84) u107 107),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2412,(R Z6754 u28 28),Z2412,Z2412⟩,⟨Z3498,Z7180,Z3498,Z3498⟩⟩,⟨⟨Z590,(R Z4754 u84 84),Z590,Z590⟩,⟨(R u91 Z1591 91),(R Z5509 u100 100),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2645,Z6850,Z2645,Z2645⟩,⟨Z3712,Z7325,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4003 u100 100),(R Z7559 u40 40),(R u65 Z26 65)⟩,⟨Z811,(R (R Z4938 u78 78) u90 90),Z811,Z811⟩,⟨Z1871,(R (R Z5675 u100 100) u107 107),Z1871,Z1871⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6988 u44 44),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z262,(R (R Z4274 u90 90) u106 106),(R Z7728 u44 44),Z262⟩,⟨(R (R u86 Z1126 86) u118 118),(R Z5056 u78 78),(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6269,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3351,(R Z7097 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z436,(R Z4560 u106 106),Z436,Z436⟩,⟨(R u91 Z1390 91),(R Z5335 u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2452 u107 107),Z6782,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3564,Z7212,Z3564,Z3564⟩⟩,⟨⟨Z638,(R (R Z4790 u90 90) u107 107),Z638,Z638⟩,⟨Z1638,(R Z5533 u107 107),Z1638,Z1638⟩,⟨Z2675,(R Z6876 u40 40),Z2675,Z2675⟩,⟨Z3759,(R (R Z7388 u40 40) u44 44),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4059 u78 78) u90 90),(R Z7595 u28 28),(R u1 Z42 1)⟩,⟨Z878,(R Z4971 u78 78),Z878,Z878⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5716 u106 106),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R Z3119 u122 122),(R Z7018 u44 44),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z4371,(R Z7751 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R (R Z5106 u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2293 u100 100) u107 107),Z6713,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3390,(R Z7128 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4619 u107 107),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1476,(R (R Z5356 u90 90) u100 100),Z1476,Z1476⟩,⟨Z2490,(R Z6802 u44 44),Z2490,Z2490⟩,⟨Z3613,(R (R Z7253 u28 28) u44 44),Z3613,Z3613⟩⟩,⟨⟨Z705,(R Z4826 u100 100),Z705,Z705⟩,⟨Z1659,Z5565,Z1659,Z1659⟩,⟨(R u56 Z2832 56),Z6895,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3831,Z7437,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4093 u78 78),(R Z7628 u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R (R Z4994 u78 78) u100 100),Z973,Z973⟩,⟨(R Z1976 u118 118),(R Z5766 u106 106),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z3234 u64 64),(R Z7048 u40 40),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z334,(R Z4422 u100 100),(R (R Z7787 u40 40) u44 44),Z334⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5130 u84 84) u100 100),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2336,Z6734,Z2336,Z2336⟩,⟨Z3445,(R Z7154 u44 44),Z3445,Z3445⟩⟩,⟨⟨Z557,Z4730,Z557,Z557⟩,⟨Z1555,(R (R Z5381 u90 90) u106 106),Z1555,Z1555⟩,⟨(R (R Z2530 u50 50) u53 53),Z6830,(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,⟨Z3649,(R Z7284 u40 40),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z745 71),Z4851,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,Z5606,Z1723,Z1723⟩,⟨(R (R u56 Z2900 56) u64 64),Z6919,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3873,Z7465,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3967,Z7514,(R u1 Z13 1)⟩,⟨Z791,Z4903,Z791,Z791⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5656 u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6960,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4171 u84 84),(R Z7707 u40 40),(R (R Z191 u84 84) u100 100)⟩,⟨(R u86 Z1103 86),(R (R Z5024 u78 78) u107 107),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R (R Z2077 u100 100) u120 120),Z5831,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3318,Z7075,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z392 1),(R Z4496 u100 100),(R (R Z7844 u40 40) u44 44),(R u1 Z392 1)⟩,⟨(R u91 Z1375 91),(R Z5170 u84 84),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2423,(R Z6759 u40 40),Z2423,Z2423⟩,⟨Z3505,Z7189,Z3505,Z3505⟩⟩,⟨⟨Z594,(R (R Z4758 u84 84) u106 106),Z594,Z594⟩,⟨(R u91 Z1597 91),Z5514,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2657,Z6857,Z2657,Z2657⟩,⟨Z3718,Z7351,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4012 u106 106),(R Z7578 u28 28),(R u65 Z30 65)⟩,⟨(R u1 Z821 1),(R (R (R Z4942 u78 78) u90 90) u106 106),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1897 u53 53),(R Z5682 u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3071,(R Z6993 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4280 u90 90) u107 107),(R (R Z7736 u28 28) u40 40),(R u86 Z285 86)⟩,⟨(R u7 Z1132 7),(R (R Z5077 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6333 u44 44),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3357,(R Z7103 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z452,(R Z4582 u106 106),Z452,Z452⟩,⟨(R u91 Z1426 91),(R Z5341 u90 90),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6786,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3570,(R Z7223 u44 44),Z3570,Z3570⟩⟩,⟨⟨(R Z649 u78 78),(R Z4797 u90 90),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1644,(R Z5543 u106 106),Z1644,Z1644⟩,⟨(R u56 Z2685 56),(R Z6880 u44 44),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3763,Z7404,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4071 u78 78),(R Z7608 u44 44),(R u65 Z63 65)⟩,⟨(R u114 (R u86 Z909 86) 114),(R (R Z4979 u78 78) u100 100),(R u114 (R u86 Z909 86) 114),(R u114 (R u86 Z909 86) 114)⟩,⟨Z1952,Z5730,Z1952,Z1952⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7028 u40 40),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4379,(R Z7756 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R Z5113 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,Z6718,Z2310,Z2310⟩,⟨Z3424,(R (R Z7132 u28 28) u40 40),Z3424,Z3424⟩⟩,⟨⟨(R Z514 u27 27),Z4644,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1485,(R (R Z5363 u90 90) u106 106),Z1485,Z1485⟩,⟨Z2497,Z6809,Z2497,Z2497⟩,⟨Z3617,Z7258,Z3617,Z3617⟩⟩,⟨⟨(R u7 Z714 7),Z4833,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),Z5579,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2862 117),Z6899,(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3839,(R Z7444 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4114 u78 78),(R (R Z7647 u28 28) u40 40),(R u71 (R u65 Z126 65) 71)⟩,⟨Z980,(R (R Z5001 u78 78) u100 100),Z980,Z980⟩,⟨(R u7 Z1993 7),(R Z5773 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3247,Z7054,Z3247,Z3247⟩⟩,⟨⟨(R u7 Z339 7),(R Z4432 u106 106),(R Z7803 u40 40),(R u7 Z339 7)⟩,⟨(R u57 Z1245 57),(R (R Z5138 u84 84) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2345 u125 125),Z6739,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3451,Z7160,Z3451,Z3451⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4737 u78 78),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1568,(R (R Z5388 u90 90) u107 107),Z1568,Z1568⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z6834 u40 40),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3661,(R Z7289 u44 44),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4859 u106 106) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u114 Z1744 114),(R Z5610 u106 106),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u57 Z2937 57),Z6925,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z3877,Z7471,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3986 u90 90),Z7520,(R u1 Z17 1)⟩,⟨Z803,(R (R (R Z4909 u78 78) u84 84) u100 100),Z803,Z803⟩,⟨(R Z1817 u107 107),(R (R (R Z5663 u100 100) u106 106) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z3019 57),Z6965,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4259 u90 90),(R Z7714 u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u86 Z1108 86),(R Z5031 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R (R Z2081 u100 100) u120 120),Z5868,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3323,Z7080,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z418 65),(R Z4512 u100 100),(R Z7849 u44 44),(R u65 Z418 65)⟩,⟨(R u91 Z1379 91),(R Z5186 u84 84),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2430,Z6764,Z2430,Z2430⟩,⟨Z3512,Z7194,Z3512,Z3512⟩⟩,⟨⟨Z598,(R Z4763 u84 84),Z598,Z598⟩,⟨Z1614,(R (R Z5522 u100 100) u106 106),Z1614,Z1614⟩,⟨(R Z2662 u113 113),(R Z6864 u40 40),(R Z2662 u113 113),(R Z2662 u113 113)⟩,⟨Z3735,(R (R Z7358 u28 28) u44 44),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4030,Z7586,(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R (R Z4947 u78 78) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1903 117),(R Z5691 u100 100),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6998 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4294 u90 90),(R (R Z7743 u28 28) u40 40),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),(R (R Z5081 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2210 u44 44),(R Z6611 u40 40),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3376,(R Z7118 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z460,(R Z4591 u107 107),Z460,Z460⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5345 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2481,Z6790,Z2481,Z2481⟩,⟨Z3594,(R Z7244 u44 44),Z3594,Z3594⟩⟩,⟨⟨Z654,Z4815,Z654,Z654⟩,⟨Z1651,(R Z5550 u106 106),Z1651,Z1651⟩,⟨(R u117 Z2761 117),Z6887,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3787,Z7415,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4079 u78 78),Z7615,(R u65 Z67 65)⟩,⟨Z940,(R Z4983 u78 78),Z940,Z940⟩,⟨Z1961,Z5752,Z1961,Z1961⟩,⟨(R u126 Z3202 126),(R Z7032 u44 44),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4387 u107 107),(R (R Z7761 u28 28) u40 40),(R u71 Z326 71)⟩,⟨Z1182,(R (R Z5117 u84 84) u106 106),Z1182,Z1182⟩,⟨(R Z2320 u46 46),Z6725,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3430,(R Z7136 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u91 Z522 91),Z4666,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1496 u125 125),(R Z5368 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2501,(R Z6813 u40 40),Z2501,Z2501⟩,⟨Z3621,(R Z7268 u44 44),Z3621,Z3621⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4839 u100 100) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R (R Z5589 u100 100) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2866 117),Z6906,(R u117 Z2866 117),(R u117 Z2866 117)⟩,⟨Z3859,(R (R Z7449 u28 28) u44 44),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z156,(R Z4119 u78 78),(R Z7668 u40 40),Z156⟩,⟨Z989,(R Z5005 u78 78),Z989,Z989⟩,⟨(R u71 Z2007 71),(R Z5789 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3258 u125 125),Z7060,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4439,(R Z7810 u40 40),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),(R Z5146 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2382 126),(R Z6743 u40 40),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3456,(R Z7165 u40 40),Z3456,Z3456⟩⟩,⟨⟨Z581,(R (R Z4741 u78 78) u106 106),Z581,Z581⟩,⟨(R Z1579 u27 27),(R Z5395 u90 90),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2619,(R Z6840 u28 28),Z2619,Z2619⟩,⟨Z3670,(R Z7297 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z770,(R Z4866 u106 106),Z770,Z770⟩,⟨Z1767,(R Z5617 u107 107),Z1767,Z1767⟩,⟨(R u57 Z2941 57),Z6933,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3881,(R Z7480 u40 40),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3995,(R Z7529 u28 28),(R u65 Z21 65)⟩,⟨(R Z807 u78 78),(R (R Z4914 u78 78) u84 84),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1834,(R (R Z5670 u100 100) u106 106),Z1834,Z1834⟩,⟨(R u57 Z3030 57),(R Z6982 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4266 u90 90) u100 100),(R Z7719 u44 44),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u86 Z1116 86),(R Z5040 u78 78),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u57 Z2089 57),(R Z6083 u40 40),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3333,(R Z7090 u40 40),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z427 65),Z4549,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1386 91),(R (R Z5330 u90 90) u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2448 u107 107),(R Z6775 u44 44),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3524,Z7199,Z3524,Z3524⟩⟩,⟨⟨Z620,(R Z4786 u90 90),Z620,Z620⟩,⟨Z1633,(R Z5527 u100 100),Z1633,Z1633⟩,⟨Z2666,(R Z6869 u40 40),Z2666,Z2666⟩,⟨Z3741,Z7377,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4044,(R Z7591 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),(R (R Z4967 u78 78) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1919,(R Z5709 u106 106),Z1919,Z1919⟩,⟨Z3115,Z7006,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z308 7),(R Z4308 u90 90),(R Z7747 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),(R Z5102 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),(R Z6655 u40 40),(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3384,Z7122,Z3384,Z3384⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4604 u107 107),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1470 u30 30),(R (R Z5352 u90 90) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2486,(R Z6796 u28 28),Z2486,Z2486⟩,⟨Z3608,(R Z7248 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4819,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1655,(R Z5557 u107 107),Z1655,Z1655⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z6891 u28 28),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,⟨Z3827,Z7421,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4087 u78 78) u107 107),(R Z7624 u40 40),(R u65 Z71 65)⟩,⟨(R u91 Z958 91),(R Z4990 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1971 u118 118),(R (R Z5759 u106 106) u107 107),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3211,Z7042,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z330 71),Z4414,(R Z7766 u28 28),(R u71 Z330 71)⟩,⟨(R u56 Z1202 56),(R Z5126 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2326,Z6729,Z2326,Z2326⟩,⟨Z3437,(R Z7148 u44 44),Z3437,Z3437⟩⟩,⟨⟨Z546,Z4702,Z546,Z546⟩,⟨(R u126 Z1530 126),(R (R Z5374 u90 90) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2505,Z6823,Z2505,Z2505⟩,⟨Z3642,Z7275,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z736 71),(R Z4844 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1706 u113 113),(R Z5596 u100 100),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u56 Z2879 56),(R Z6912 u40 40),(R u56 Z2879 56),(R u56 Z2879 56)⟩,⟨Z3863,(R Z7456 u40 40),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z162,(R Z4136 u84 84),(R Z7690 u28 28),Z162⟩,⟨Z1023,(R (R (R Z5012 u78 78) u106 106) u107 107),Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R Z5797 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3263 u125 125),Z7065,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4466,(R Z7825 u40 40),(R u71 Z366 71)⟩,⟨(R Z1312 u28 28),(R (R Z5150 u84 84) u106 106),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2402,Z6748,Z2402,Z2402⟩,⟨Z3471,(R Z7169 u44 44),Z3471,Z3471⟩⟩,⟨⟨Z586,(R Z4746 u78 78),Z586,Z586⟩,⟨(R u91 Z1586 91),(R Z5402 u90 90),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2632,(R (R Z6844 u28 28) u44 44),Z2632,Z2632⟩,⟨Z3677,(R Z7302 u40 40),Z3677,Z3677⟩⟩,⟨⟨Z774,(R Z4875 u107 107),Z774,Z774⟩,⟨Z1773,Z5631,Z1773,Z1773⟩,⟨(R u57 Z2945 57),Z6938,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3885,Z7486,Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3923,(R Z7497 u44 44),(R u1 Z6 1)⟩,⟨Z782,Z4887,Z782,Z782⟩,⟨Z1789,(R (R Z5653 u100 100) u106 106),Z1789,Z1789⟩,⟨(R u121 Z2957 121),Z6946,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4162 u84 84),(R Z7696 u28 28),(R Z188 u84 84)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5020 u78 78) u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u71 Z2023 71),Z5821,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3303 126),(R Z7072 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z386,(R Z4486 u100 100),(R Z7835 u40 40),Z386⟩,⟨(R u91 Z1372 91),(R (R Z5160 u84 84) u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2413,Z6756,Z2413,Z2413⟩,⟨Z3500,Z7181,Z3500,Z3500⟩⟩,⟨⟨Z591,(R Z4755 u84 84),Z591,Z591⟩,⟨(R u91 Z1592 91),(R Z5511 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2646,(R Z6851 u40 40),Z2646,Z2646⟩,⟨Z3713,(R Z7327 u40 40),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4004 u100 100),(R Z7561 u44 44),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R (R Z4939 u78 78) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,(R (R Z5678 u100 100) u107 107),Z1893,Z1893⟩,⟨(R u121 Z3055 121),Z6989,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4275 u90 90) u106 106),(R Z7729 u44 44),(R Z268 u22 22)⟩,⟨(R (R u86 Z1127 86) u118 118),(R (R Z5074 u84 84) u90 90),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6271,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3352,Z7099,Z3352,Z3352⟩⟩,⟨⟨Z440,(R Z4564 u106 106),Z440,Z440⟩,⟨(R u91 Z1391 91),(R Z5338 u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2453 u107 107),(R Z6783 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3566,(R Z7217 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z644,(R Z4791 u90 90),Z644,Z644⟩,⟨Z1640,Z5540,Z1640,Z1640⟩,⟨Z2676,(R Z6877 u40 40),Z2676,Z2676⟩,⟨Z3760,(R Z7390 u40 40),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4065 u78 78),(R Z7596 u28 28),(R u1 Z43 1)⟩,⟨(R Z885 u22 22),(R Z4972 u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5720 u107 107),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R Z3120 u122 122),Z7020,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4374 u100 100),(R Z7752 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R Z5107 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2294 u100 100) u106 106),Z6714,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3413,(R Z7129 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z493,Z4623,Z493,Z493⟩,⟨Z1478,(R (R Z5358 u90 90) u100 100),Z1478,Z1478⟩,⟨Z2491,Z6804,Z2491,Z2491⟩,⟨Z3614,(R Z7254 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z707 7),Z4827,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z5567,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2833 56),(R Z6896 u40 40),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3832,(R Z7439 u40 40),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4095 u78 78),(R Z7629 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨Z974,(R (R Z4995 u78 78) u100 100),Z974,Z974⟩,⟨Z1977,(R Z5767 u106 106),Z1977,Z1977⟩,⟨(R Z3235 u64 64),(R Z7049 u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4424 u100 100),(R Z7793 u44 44),(R u7 Z335 7)⟩,⟨Z1235,(R (R Z5131 u84 84) u100 100),Z1235,Z1235⟩,⟨Z2339,Z6735,Z2339,Z2339⟩,⟨Z3446,Z7155,Z3446,Z3446⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4731,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1557,(R (R Z5382 u90 90) u107 107),Z1557,Z1557⟩,⟨(R u114 Z2602 114),Z6831,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3651,(R Z7285 u40 40),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z746 71),Z4854,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1727,Z5607,Z1727,Z1727⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R Z6922 u28 28),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,⟨Z3874,Z7468,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3974 u78 78),Z7515,(R u1 Z14 1)⟩,⟨Z794,(R (R (R Z4905 u78 78) u84 84) u90 90),Z794,Z794⟩,⟨(R Z1814 u100 100),(R Z5658 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6961 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4182 u84 84),(R Z7708 u44 44),(R (R Z192 u84 84) u100 100)⟩,⟨(R u86 Z1104 86),(R (R Z5027 u78 78) u107 107),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z2078 u100 100),Z5837,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3319,(R Z7077 u40 40),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z398 1),(R Z4506 u100 100),(R (R Z7845 u40 40) u44 44),(R u1 Z398 1)⟩,⟨(R u91 Z1376 91),(R Z5171 u84 84),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2425,(R Z6760 u44 44),Z2425,Z2425⟩,⟨Z3506,Z7191,Z3506,Z3506⟩⟩,⟨⟨Z595,(R (R Z4759 u84 84) u107 107),Z595,Z595⟩,⟨(R u91 Z1598 91),Z5519,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2658,(R Z6858 u40 40),Z2658,Z2658⟩,⟨Z3719,(R Z7354 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4014 u107 107),Z7581,(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R (R (R Z4943 u78 78) u90 90) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1899,(R Z5685 u100 100),Z1899,Z1899⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6994 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u86 Z289 86),(R Z4283 u90 90),(R (R Z7737 u28 28) u44 44),(R u86 Z289 86)⟩,⟨(R u7 Z1135 7),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2204,(R (R Z6549 u28 28) u40 40),Z2204,Z2204⟩,⟨Z3372,Z7104,Z3372,Z3372⟩⟩,⟨⟨Z453,(R Z4583 u106 106),Z453,Z453⟩,⟨(R u91 Z1427 91),(R (R Z5342 u90 90) u106 106),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6787,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3589,Z7224,Z3589,Z3589⟩⟩,⟨⟨(R Z650 u78 78),(R Z4798 u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1646,(R Z5544 u106 106),Z1646,Z1646⟩,⟨Z2686,Z6884,Z2686,Z2686⟩,⟨Z3764,(R Z7406 u40 40),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4074 u78 78) u100 100),Z7609,(R u65 Z64 65)⟩,⟨Z917,(R Z4980 u78 78),Z917,Z917⟩,⟨Z1954,Z5736,Z1954,Z1954⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7029 u40 40),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4383 u106 106),(R Z7757 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R Z5114 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2316 u46 46),Z6719,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3425,(R (R Z7133 u28 28) u44 44),Z3425,Z3425⟩⟩,⟨⟨Z515,Z4647,Z515,Z515⟩,⟨Z1487,(R (R Z5364 u90 90) u107 107),Z1487,Z1487⟩,⟨Z2498,Z6810,Z2498,Z2498⟩,⟨Z3618,(R Z7260 u40 40),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z716 7),Z4836,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1680,Z5586,Z1680,Z1680⟩,⟨(R u117 Z2863 117),Z6900,(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨Z3841,(R Z7445 u28 28),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4115 u78 78),(R (R Z7648 u28 28) u44 44),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,(R (R Z5002 u78 78) u106 106),Z982,Z982⟩,⟨(R u7 Z1995 7),(R Z5781 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3254,Z7055,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z340 7),(R Z4434 u107 107),(R Z7804 u44 44),(R u7 Z340 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5140 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2346 u125 125),Z6740,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3452,Z7161,Z3452,Z3452⟩⟩,⟨⟨Z576,(R Z4738 u78 78),Z576,Z576⟩,⟨Z1569,(R (R Z5389 u90 90) u107 107),Z1569,Z1569⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z6835 u44 44),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,⟨Z3663,Z7290,Z3663,Z3663⟩⟩,⟨⟨Z758,(R Z4860 u106 106),Z758,Z758⟩,⟨(R u114 Z1757 114),(R Z5612 u106 106),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u57 Z2938 57),(R Z6927 u40 40),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3878,Z7472,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3988 u90 90),(R Z7524 u28 28),(R u1 Z18 1)⟩,⟨Z804,(R (R (R Z4911 u78 78) u84 84) u106 106),Z804,Z804⟩,⟨Z1821,(R (R Z5664 u100 100) u106 106),Z1821,Z1821⟩,⟨(R u57 Z3020 57),(R Z6966 u40 40),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4260 u90 90),Z7715,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u86 Z1110 86),(R Z5034 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6049,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3325,Z7082,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z421 65),(R Z4515 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1381 91),(R Z5327 u90 90),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2431,(R Z6769 u28 28),Z2431,Z2431⟩,⟨Z3517,Z7195,Z3517,Z3517⟩⟩,⟨⟨Z599,(R Z4766 u84 84),Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5523 u100 100) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2663 u113 113),(R Z6865 u44 44),(R Z2663 u113 113),(R Z2663 u113 113)⟩,⟨Z3737,(R Z7359 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z35,Z4031,(R Z7588 u28 28),Z35⟩,⟨(R u65 Z843 65),(R (R Z4950 u78 78) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1905 117),(R Z5692 u100 100),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z3105,(R Z6999 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z304 7),(R Z4295 u90 90),(R (R Z7744 u28 28) u44 44),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R (R Z5083 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2212 u44 44),(R Z6633 u40 40),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3378,Z7119,Z3378,Z3378⟩⟩,⟨⟨Z461,(R Z4594 u107 107),Z461,Z461⟩,⟨Z1447,(R Z5347 u90 90),Z1447,Z1447⟩,⟨Z2482,Z6791,Z2482,Z2482⟩,⟨Z3595,Z7245,Z3595,Z3595⟩⟩,⟨⟨Z657,(R Z4816 u106 106),Z657,Z657⟩,⟨Z1652,(R Z5551 u107 107),Z1652,Z1652⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z6888,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,⟨Z3789,Z7416,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4082 u78 78) u106 106),Z7616,(R u65 Z68 65)⟩,⟨(R Z942 u27 27),(R Z4984 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1963,(R (R Z5753 u106 106) u107 107),Z1963,Z1963⟩,⟨(R u126 Z3203 126),Z7038,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4391,(R (R Z7763 u28 28) u44 44),(R u71 Z327 71)⟩,⟨Z1187,(R Z5119 u84 84),Z1187,Z1187⟩,⟨Z2321,(R Z6726 u40 40),Z2321,Z2321⟩,⟨Z3433,Z7138,Z3433,Z3433⟩⟩,⟨⟨(R u91 Z525 91),Z4667,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R Z1497 u125 125),(R Z5371 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2502,(R Z6814 u44 44),Z2502,Z2502⟩,⟨Z3632,Z7269,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4840 u100 100) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R Z5590 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2868,(R Z6907 u28 28),Z2868,Z2868⟩,⟨Z3860,(R Z7450 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4126 u84 84) u90 90),(R Z7674 u44 44),Z159⟩,⟨(R Z992 u28 28),(R Z5007 u78 78),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2010 71),(R Z5791 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3259 u125 125),Z7061,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4443,(R Z7812 u44 44),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R Z5147 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2388 126),(R Z6744 u44 44),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3458,(R Z7166 u40 40),Z3458,Z3458⟩⟩,⟨⟨Z582,(R (R Z4742 u78 78) u107 107),Z582,Z582⟩,⟨(R u91 Z1580 91),(R Z5396 u90 90),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2620,(R Z6841 u28 28),Z2620,Z2620⟩,⟨Z3672,Z7298,Z3672,Z3672⟩⟩,⟨⟨Z771,(R Z4867 u106 106),Z771,Z771⟩,⟨Z1768,(R Z5620 u107 107),Z1768,Z1768⟩,⟨(R u57 Z2942 57),Z6935,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3882,(R Z7481 u40 40),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3998,(R Z7547 u40 40),(R u65 Z22 65)⟩,⟨(R Z808 u78 78),(R (R Z4916 u78 78) u84 84),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5671 u100 100) u106 106),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u57 Z3032 57),Z6983,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4267 u90 90) u100 100),(R (R Z7723 u40 40) u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u86 Z1119 86),(R Z5041 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u57 Z2095 57),(R Z6155 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3335,(R Z7091 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4554 u106 106) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1387 91),(R (R Z5331 u90 90) u107 107),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2449 u107 107),Z6779,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3545,Z7200,Z3545,Z3545⟩⟩,⟨⟨Z621,(R (R Z4787 u90 90) u100 100),Z621,Z621⟩,⟨Z1634,(R Z5530 u100 100),Z1634,Z1634⟩,⟨(R u56 Z2671 56),(R Z6870 u44 44),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3756,(R Z7378 u40 40),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4046,(R (R Z7592 u28 28) u40 40),(R u1 Z39 1)⟩,⟨(R Z859 u113 113),(R Z4968 u78 78),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1924,(R Z5710 u106 106),Z1924,Z1924⟩,⟨Z3116,(R Z7011 u40 40),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z314 7),(R Z4310 u90 90),(R Z7748 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R (R Z5103 u84 84) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R Z6675 u40 40) u44 44),(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,⟨Z3385,(R Z7123 u40 40),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R Z4614 u107 107),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨(R Z1471 u30 30),(R (R (R Z5353 u90 90) u100 100) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2487,Z6799,Z2487,Z2487⟩,⟨Z3609,(R Z7249 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4821,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1656,Z5559,Z1656,Z1656⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6892,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3828,Z7427,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4088 u78 78) u107 107),(R Z7625 u40 40),Z88⟩,⟨(R u91 Z961 91),(R (R Z4991 u78 78) u100 100),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1973 u118 118),(R (R Z5760 u106 106) u107 107),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3231,(R Z7043 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z331 71),Z4415,(R Z7768 u28 28),(R u71 Z331 71)⟩,⟨(R Z1203 u22 22),(R (R Z5127 u84 84) u100 100),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2328,Z6731,Z2328,Z2328⟩,⟨Z3439,Z7149,Z3439,Z3439⟩⟩,⟨⟨Z547,Z4703,Z547,Z547⟩,⟨(R u126 (R u86 Z1535 86) 126),(R (R Z5375 u90 90) u106 106),(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨Z2506,(R Z6824 u40 40),Z2506,Z2506⟩,⟨Z3644,Z7276,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z739 71),(R Z4847 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,(R Z5598 u106 106),Z1712,Z1712⟩,⟨(R u56 Z2882 56),(R Z6913 u44 44),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3864,Z7459,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4142 u84 84) u100 100),(R (R Z7692 u28 28) u40 40),Z163⟩,⟨(R Z1044 u22 22),(R (R Z5013 u78 78) u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u71 Z2018 71),(R Z5800 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3291 126),Z7066,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4467,(R Z7826 u40 40),(R u71 Z367 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5152 u84 84) u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2404,Z6749,Z2404,Z2404⟩,⟨Z3472,Z7170,Z3472,Z3472⟩⟩,⟨⟨Z587,(R Z4749 u78 78),Z587,Z587⟩,⟨Z1588,(R Z5410 u90 90),Z1588,Z1588⟩,⟨Z2634,(R Z6845 u28 28),Z2634,Z2634⟩,⟨Z3707,(R Z7303 u44 44),Z3707,Z3707⟩⟩,⟨⟨Z777,Z4878,Z777,Z777⟩,⟨Z1779,Z5633,Z1779,Z1779⟩,⟨(R u57 Z2946 57),Z6939,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3886,Z7490,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3931,Z7499,(R u1 Z7 1)⟩,⟨Z783,Z4888,Z783,Z783⟩,⟨Z1790,(R (R Z5654 u100 100) u107 107),Z1790,Z1790⟩,⟨(R u121 Z2963 121),Z6948,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4164 u84 84),Z7698,(R Z189 u100 100)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5021 u78 78) u107 107),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2058,Z5822,Z2058,Z2058⟩,⟨(R u126 Z3306 126),Z7073,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z387,(R Z4494 u100 100),(R Z7837 u44 44),Z387⟩,⟨(R u91 Z1373 91),(R (R Z5164 u84 84) u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2415,Z6757,Z2415,Z2415⟩,⟨Z3501,(R Z7183 u40 40),Z3501,Z3501⟩⟩,⟨⟨Z592,(R (R Z4756 u84 84) u100 100),Z592,Z592⟩,⟨Z1594,(R Z5512 u107 107),Z1594,Z1594⟩,⟨Z2648,(R Z6852 u44 44),Z2648,Z2648⟩,⟨Z3715,Z7336,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4010 u106 106),(R Z7563 u44 44),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R (R (R Z4940 u78 78) u90 90) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1894 u53 53),(R (R Z5679 u100 100) u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6990,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z269,(R (R Z4278 u90 90) u107 107),Z7730,Z269⟩,⟨(R (R u86 Z1128 86) u118 118),(R (R Z5075 u84 84) u90 90),(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6273 u40 40),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3353,Z7100,Z3353,Z3353⟩⟩,⟨⟨Z446,(R Z4570 u106 106),Z446,Z446⟩,⟨(R u91 Z1392 91),(R Z5339 u90 90),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2454,Z6784,Z2454,Z2454⟩,⟨Z3568,Z7219,Z3568,Z3568⟩⟩,⟨⟨(R Z646 u78 78),(R Z4792 u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1642,Z5541,Z1642,Z1642⟩,⟨(R u56 Z2683 56),(R Z6878 u44 44),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3761,Z7398,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4067 u78 78),Z7602,(R u1 Z44 1)⟩,⟨(R (R Z887 u22 22) u50 50),(R Z4977 u78 78),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R Z1949 u46 46),(R Z5723 u107 107),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z3121 u122 122),(R Z7023 u44 44),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4375 u100 100),(R Z7753 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R Z5108 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,Z6715,Z2295,Z2295⟩,⟨Z3415,(R Z7130 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z497,Z4631,Z497,Z497⟩,⟨Z1479,(R (R Z5361 u90 90) u100 100),Z1479,Z1479⟩,⟨Z2493,Z6807,Z2493,Z2493⟩,⟨Z3615,(R Z7255 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z710 7),(R Z4828 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z5570,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2834 56),(R Z6897 u44 44),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3833,(R Z7440 u44 44),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4096 u78 78),Z7630,(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,(R (R Z4997 u78 78) u100 100),Z976,Z976⟩,⟨(R u7 Z1990 7),(R Z5769 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3242,Z7050,Z3242,Z3242⟩⟩,⟨⟨(R u7 Z336 7),Z4427,(R Z7798 u40 40),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),(R (R Z5136 u84 84) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2342 u125 125),Z6737,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3447,Z7156,Z3447,Z3447⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4733 u78 78) u84 84),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1562,(R (R Z5383 u90 90) u107 107),Z1562,Z1562⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z6832,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,⟨Z3653,(R Z7287 u44 44),Z3653,Z3653⟩⟩,⟨⟨(R u71 Z748 71),Z4857,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1734,(R (R Z5608 u106 106) u107 107),Z1734,Z1734⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),Z6923,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,⟨Z3875,(R Z7469 u40 40),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3975 u78 78),(R Z7517 u40 40),(R u1 Z15 1)⟩,⟨Z801,(R (R Z4907 u78 78) u84 84),Z801,Z801⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5661 u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6963,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z194,(R Z4186 u84 84),Z7709,Z194⟩,⟨(R u86 Z1105 86),(R (R Z5028 u78 78) u107 107),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R (R Z2079 u100 100) u120 120),Z5845,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3321,(R Z7078 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z402 1),(R Z4508 u100 100),(R Z7846 u40 40),(R u1 Z402 1)⟩,⟨(R u91 Z1377 91),(R Z5173 u84 84),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2426,Z6761,Z2426,Z2426⟩,⟨Z3509,(R Z7192 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z596,(R Z4760 u84 84),Z596,Z596⟩,⟨Z1603,Z5520,Z1603,Z1603⟩,⟨(R Z2660 u113 113),(R Z6859 u44 44),(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3722,(R Z7355 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4019,(R Z7583 u40 40),(R u65 Z32 65)⟩,⟨(R u1 Z825 1),(R (R Z4944 u78 78) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u117 Z1900 117),(R Z5686 u100 100),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6996 u28 28) u40 40),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4284 u90 90),(R Z7741 u28 28),(R u86 Z292 86)⟩,⟨(R u7 Z1137 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2207,(R (R Z6551 u28 28) u40 40),Z2207,Z2207⟩,⟨Z3373,Z7105,Z3373,Z3373⟩⟩,⟨⟨Z456,(R Z4586 u106 106),Z456,Z456⟩,⟨(R u91 Z1430 91),(R (R Z5343 u90 90) u107 107),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),(R Z6788 u40 40),(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3591,Z7240,Z3591,Z3591⟩⟩,⟨⟨Z651,Z4813,Z651,Z651⟩,⟨Z1649,(R Z5546 u106 106),Z1649,Z1649⟩,⟨(R u114 Z2694 114),Z6885,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3773,Z7412,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4075 u78 78) u100 100),(R Z7613 u40 40),(R u65 Z65 65)⟩,⟨Z921,(R (R Z4981 u78 78) u106 106),Z921,Z921⟩,⟨Z1955,Z5737,Z1955,Z1955⟩,⟨(R u62 Z3181 62),(R Z7030 u40 40),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4384 u106 106),(R (R (R Z7759 u28 28) u40 40) u44 44),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R (R Z5115 u84 84) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2318 u46 46),Z6720,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3427,(R Z7134 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z518 u27 27),Z4648,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1490,(R Z5365 u90 90),Z1490,Z1490⟩,⟨Z2499,Z6811,Z2499,Z2499⟩,⟨Z3619,Z7266,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z719 7),Z4837,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),(R Z5587 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2864 117),Z6902,(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨Z3854,(R Z7446 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,(R Z4116 u78 78),(R Z7649 u28 28),Z141⟩,⟨Z983,(R (R Z5003 u78 78) u107 107),Z983,Z983⟩,⟨(R u7 Z1996 7),(R Z5782 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3256,(R Z7058 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z342 7),(R Z4435 u107 107),(R (R Z7808 u40 40) u44 44),(R u7 Z342 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5141 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2347 u125 125),Z6741,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3454,(R (R Z7163 u40 40) u44 44),Z3454,Z3454⟩⟩,⟨⟨Z578,(R (R Z4739 u78 78) u100 100),Z578,Z578⟩,⟨(R Z1574 u27 27),(R Z5390 u90 90),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z6837,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3665,Z7293,Z3665,Z3665⟩⟩,⟨⟨Z761,(R Z4861 u106 106),Z761,Z761⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5615 u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u57 Z2939 57),(R Z6928 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3879,(R Z7474 u40 40),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3993,(R (R Z7526 u28 28) u40 40),(R u65 Z19 65)⟩,⟨(R Z805 u78 78),(R (R (R Z4912 u78 78) u84 84) u107 107),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1822,(R (R Z5665 u100 100) u106 106),Z1822,Z1822⟩,⟨(R u57 Z3021 57),Z6968,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4263 u90 90),Z7716,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u86 Z1113 86),(R Z5035 u78 78),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2083,Z6051,Z2083,Z2083⟩,⟨Z3326,Z7084,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z422 65),Z4523,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1384 91),(R (R Z5328 u90 90) u100 100),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2435,Z6773,Z2435,Z2435⟩,⟨Z3519,(R Z7197 u40 40),Z3519,Z3519⟩⟩,⟨⟨Z609,(R Z4767 u84 84),Z609,Z609⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5524 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2664,Z6866,Z2664,Z2664⟩,⟨Z3738,Z7370,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4042,(R Z7589 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R (R Z4951 u78 78) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1911 117),(R Z5701 u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z3107,(R Z7000 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z305 7),(R Z4306 u90 90),(R Z7745 u28 28),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2213 u44 44),(R Z6635 u40 40),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3380,Z7120,Z3380,Z3380⟩⟩,⟨⟨Z462,(R Z4595 u107 107),Z462,Z462⟩,⟨Z1461,(R Z5350 u90 90),Z1461,Z1461⟩,⟨Z2484,Z6793,Z2484,Z2484⟩,⟨Z3596,Z7246,Z3596,Z3596⟩⟩,⟨⟨Z663,(R Z4817 u107 107),Z663,Z663⟩,⟨Z1653,(R Z5552 u107 107),Z1653,Z1653⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z6889,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,⟨Z3823,(R Z7418 u40 40),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4083 u78 78) u106 106),(R Z7618 u40 40),(R u65 Z69 65)⟩,⟨(R Z943 u27 27),(R Z4986 u78 78),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1965,(R (R Z5754 u106 106) u107 107),Z1965,Z1965⟩,⟨(R u126 Z3209 126),Z7039,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4394,(R (R Z7764 u28 28) u44 44),(R u71 Z328 71)⟩,⟨(R u56 Z1191 56),(R Z5120 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2323,(R Z6727 u44 44),Z2323,Z2323⟩,⟨Z3434,Z7143,Z3434,Z3434⟩⟩,⟨⟨(R u91 Z531 91),Z4671,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1498 u125 125),(R Z5372 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2503,Z6816,Z2503,Z2503⟩,⟨Z3633,(R Z7273 u40 40),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z725 7),(R Z4841 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),(R Z5591 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2869,Z6909,Z2869,Z2869⟩,⟨Z3861,(R Z7451 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4128 u84 84) u90 90),(R (R Z7678 u40 40) u44 44),Z160⟩,⟨(R Z995 u28 28),(R Z5010 u78 78),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u71 Z2012 71),(R Z5794 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3260 u125 125),(R Z7063 u40 40),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4451,(R Z7819 u44 44),(R u71 Z364 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5148 u84 84) u106 106) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6745,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3469,(R Z7167 u44 44),Z3469,Z3469⟩⟩,⟨⟨Z584,(R Z4743 u78 78),Z584,Z584⟩,⟨Z1583,(R Z5398 u90 90),Z1583,Z1583⟩,⟨Z2623,(R Z6842 u28 28),Z2623,Z2623⟩,⟨Z3674,Z7299,Z3674,Z3674⟩⟩,⟨⟨Z772,(R Z4868 u107 107),Z772,Z772⟩,⟨Z1770,Z5627,Z1770,Z1770⟩,⟨(R u57 Z2943 57),(R Z6936 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3883,(R Z7482 u40 40),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,(R Z7548 u44 44),(R u65 Z23 65)⟩,⟨Z809,(R (R Z4919 u78 78) u84 84),Z809,Z809⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5672 u100 100) u107 107),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u121 Z3045 121),Z6984,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4268 u90 90) u100 100),(R Z7725 u40 40),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u86 Z1124 86) u118 118),(R Z5049 u78 78),(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨(R u121 Z2126 121),(R Z6213 u40 40),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3337,Z7092,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4555 u106 106) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1388 91),(R Z5332 u90 90),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2450 u107 107),Z6780,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3550,(R Z7210 u40 40),Z3550,Z3550⟩⟩,⟨⟨Z623,(R Z4788 u90 90),Z623,Z623⟩,⟨Z1635,(R Z5531 u100 100),Z1635,Z1635⟩,⟨(R u56 Z2672 56),(R (R Z6874 u40 40) u44 44),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3757,(R Z7379 u44 44),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4048,(R (R Z7593 u28 28) u44 44),(R u1 Z40 1)⟩,⟨Z864,(R (R Z4969 u78 78) u106 106),Z864,Z864⟩,⟨Z1931,(R Z5712 u106 106),Z1931,Z1931⟩,⟨Z3117,(R Z7012 u44 44),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z315 7),(R Z4311 u90 90),(R (R Z7749 u28 28) u40 40),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R Z5104 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2291 u106 106) u107 107),(R Z6677 u40 40),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3386,(R Z7124 u44 44),Z3386,Z3386⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4615 u107 107),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1472 u30 30),(R (R (R Z5354 u90 90) u100 100) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2488,Z6800,Z2488,Z2488⟩,⟨Z3610,(R Z7250 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4824,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1657,Z5561,Z1657,Z1657⟩,⟨Z2825,Z6893,Z2825,Z2825⟩,⟨Z3829,Z7435,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4091 u78 78),(R Z7626 u40 40),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),(R (R (R Z4992 u78 78) u100 100) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1974 u118 118),(R Z5761 u106 106),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z3232 u64 64),Z7045,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4416,Z7773,(R u71 Z332 71)⟩,⟨(R u86 Z1210 86),(R (R (R Z5128 u84 84) u100 100) u106 106),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z2332,Z6732,Z2332,Z2332⟩,⟨Z3441,Z7150,Z3441,Z3441⟩⟩,⟨⟨Z548,Z4704,Z548,Z548⟩,⟨(R u126 (R u86 Z1541 86) 126),(R (R Z5377 u90 90) u106 106),(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,⟨(R u57 Z2521 57),(R Z6825 u44 44),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3645,(R Z7278 u40 40),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z740 71),(R Z4848 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1713,(R Z5599 u107 107),Z1713,Z1713⟩,⟨(R u56 Z2885 56),Z6914,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3866,Z7461,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4150 u84 84) u106 106),(R (R Z7693 u28 28) u44 44),Z164⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5014 u78 78) u106 106),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u71 Z2019 71),(R Z5809 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3293 126),Z7068,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4474 u100 100) u106 106),(R Z7827 u44 44),(R u71 Z368 71)⟩,⟨(R u91 Z1368 91),(R (R Z5155 u84 84) u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2406,Z6751,Z2406,Z2406⟩,⟨Z3489,Z7173,Z3489,Z3489⟩⟩,⟨⟨Z588,(R Z4750 u78 78),Z588,Z588⟩,⟨Z1589,(R Z5411 u90 90),Z1589,Z1589⟩,⟨Z2635,(R Z6846 u28 28),Z2635,Z2635⟩,⟨Z3708,Z7313,Z3708,Z3708⟩⟩,⟨⟨Z778,Z4881,Z778,Z778⟩,⟨Z1782,Z5636,Z1782,Z1782⟩,⟨(R u57 Z2947 57),(R Z6941 u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3895,(R Z7491 u28 28),Z3895,Z3895⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37294 ok37294)
