import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s36973 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102260353220615) (lf 1071957878195994672) (lf 155653)) (node (lf 57727649128485) (lf 981879283881033772) (lf 57727649128485) (lf 57727649128485)) (node (lf 14631395522) (lf 137998105485324) (lf 14631395522) (lf 14631395522)) (node (lf 958565) (lf 8191246156226359771144) (lf 958565) (lf 958565))) (node (node (lf 112161729912964) (lf 8043618171436002656284) (lf 122059750096964) (lf 112161729912964)) (node (lf 3288703017) (lf 1117015860944044084) (lf 3288703017) (lf 3288703017)) (node (lf 16711950553) (lf 1130534358420930582) (lf 16711950553) (lf 16711950553)) (node (lf 3227913) (lf 936859783100186644) (lf 3227913) (lf 3227913))) (node (node (lf 14564139145) (lf 112155286732840) (lf 14564139145) (lf 14564139145)) (node (lf 9224227824150620029082) (lf 8043699252721969889338) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7181475939) (lf 1130512369530224682) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 8191210137324945391642) (lf 3424565) (lf 3424565))) (node (node (lf 53330676293661) (lf 1117018059967332392) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953940561512800755716) (lf 1026930673317609544) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 136904835915977) (lf 138004682899566) (lf 136904835915977) (lf 136904835915977)) (node (lf 3514795) (lf 8781541981979301953572) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106663500726404) (lf 15435874315) (lf 1071971072335527984) (lf 106663500726404)) (node (lf 102815948431523) (lf 900819985864507444) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 1130512367248523272) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988130267224) (lf 7453205258689818394636) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 5570207763) (lf 8043681221830785957916) (lf 999913480042299466) (lf 5570207763)) (node (lf 3691405347) (lf 9150422830154240180278) (lf 3691405347) (lf 3691405347)) (node (lf 1126021967331868874) (lf 1130531060154433562) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195157) (lf 6493992586751244533782) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957989897477251082) (lf 1116992771199516712) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1432179870104207390) (lf 1026922976736215098) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 130307766132901) (lf 909823890007081008) (lf 130307766132901) (lf 130307766132901)) (node (lf 3350935) (lf 7453250305681208459296) (lf 3350935) (lf 3350935))) (node (node (lf 6644097059) (lf 1026915279751774252) (lf 6644097059) (lf 6644097059)) (node (lf 127007083520195) (lf 123158993305676) (lf 127007083520195) (lf 127007083520195)) (node (lf 1941613) (lf 8191029983444245594120) (lf 1941613) (lf 1941613)) (node (lf 3285391) (lf 8191147093527231856678) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 1116978477548240924) (lf 1071967774337515594) (lf 11074117765)) (node (lf 11068532857727317475340) (lf 981890277923356724) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728659) (lf 1130496974353940492) (lf 1728659) (lf 1728659)) (node (lf 2056379) (lf 7453340366678639755276) (lf 2056379) (lf 2056379))) (node (node (lf 10537312403) (lf 8412697168098940895260) (lf 10537312403) (lf 10537312403)) (node (lf 65425170161703) (lf 8265060179407863906358) (lf 65425170161703) (lf 65425170161703)) (node (lf 105784551419033653416149022) (lf 1130494776941264932) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440925) (lf 855785094336987158) (lf 3440925) (lf 3440925))) (node (node (lf 18143888187405) (lf 12885426216) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691323553) (lf 112163071557696) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608643271) (lf 138003608961118) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342663) (lf 8560199065293870940192) (lf 3342663) (lf 3342663))) (node (node (lf 29139809902597) (lf 8043618180232095678508) (lf 29139809902597) (lf 29139809902597)) (node (lf 57730333745161) (lf 125351439925334) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449960527) (lf 8560036922513145774088) (lf 7449960527) (lf 7449960527)) (node (lf 3449251) (lf 936859784308146214) (lf 3449251) (lf 3449251)))) (node (node (node (lf 221195) (lf 85767678754844) (lf 936859785918758974) (lf 221195)) (node (lf 8707655931444491223180) (lf 1035940071326974004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1777753) (lf 1130514567077117972) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 7453205263087864905748) (lf 3162371) (lf 3162371))) (node (node (lf 14563860629) (lf 94561490010152) (lf 14563860629) (lf 14563860629)) (node (lf 9076626847213796245654) (lf 1026920777712959542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025179345) (lf 137999849914406) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162411) (lf 1071971070590697494) (lf 3162411) (lf 3162411))) (node (node (lf 846764701413228692) (lf 119852807929896) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5033746499) (lf 136352327729216) (lf 5033746499) (lf 5033746499)) (node (lf 7047274569) (lf 138003608223812) (lf 7047274569) (lf 7047274569)) (node (lf 3277145) (lf 7969786163542802956324) (lf 3277145) (lf 3277145))) (node (node (lf 10846928731713944436742) (lf 900814490588217388) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1044953874766045320) (lf 136354072559706) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 811091) (lf 972878683709308936) (lf 811091) (lf 811091)) (node (lf 94560953106443) (lf 909820588183814186) (lf 94560953106443) (lf 94560953106443))))) (node (node (node (node (lf 286731) (lf 12885426187) (lf 972874282441408560) (lf 286731)) (node (lf 10920940888539839889416) (lf 9150593961442522431532) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12249124504285601153092) (lf 1130480481410842632) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8121147447) (lf 8191264170624869285896) (lf 8121147447) (lf 8121147447))) (node (node (lf 253969) (lf 102265050841116) (lf 1071984262045827140) (lf 253969)) (node (lf 35737416572945) (lf 1117018059967332404) (lf 35737416572945) (lf 35737416572945)) (node (lf 52233044189211) (lf 1130496975293464602) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178765) (lf 8781559987581718446100) (lf 3178765) (lf 3178765))) (node (node (lf 972878684649324680) (lf 125351036878888) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12685107373) (lf 112162668904506) (lf 12685107373) (lf 12685107373)) (node (lf 15504023779) (lf 114360618803242) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 936857584479551514) (lf 3408183) (lf 3408183))) (node (node (lf 10625756967207516225552) (lf 15435874344) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56629748359235) (lf 13422641224) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108541542600) (lf 1130534363923857512) (lf 128108541542600) (lf 128108541542600)) (node (lf 3424613) (lf 8191327236412815376420) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483101701) (lf 774704900767809564) (lf 114361961480254) (lf 2483101701)) (node (lf 26941055131685) (lf 1008906378532012084) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085556937) (lf 114358337101832) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303956054201) (lf 8781388846397831544844) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10403094675) (lf 109961632350236) (lf 8781650089261079969866) (lf 10403094675)) (node (lf 12282388627) (lf 8265006136212335362102) (lf 12282388627) (lf 12282388627)) (node (lf 6510321755) (lf 1130500274231050272) (lf 6510321755) (lf 6510321755)) (node (lf 3211543) (lf 828753600967917590) (lf 3211543) (lf 3211543))) (node (node (lf 120409073885339) (lf 102260353220648) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575607) (lf 126456320278586) (lf 12953575607) (lf 12953575607)) (node (lf 129757741858980) (lf 1130522265537675312) (lf 129757741858980) (lf 129757741858980)) (node (lf 3473729) (lf 8191147090228696973344) (lf 3473729) (lf 3473729))) (node (node (lf 12013838499) (lf 6863008545114027376684) (lf 12013838499) (lf 12013838499)) (node (lf 15436677319) (lf 1035940071595622476) (lf 15436677319) (lf 15436677319)) (node (lf 7315742765) (lf 8191075019440519381000) (lf 7315742765) (lf 7315742765)) (node (lf 3457393) (lf 101166210383910) (lf 3457393) (lf 3457393)))) (node (node (node (lf 319495) (lf 7379472334386467536924) (lf 130855843856494) (lf 319495)) (node (lf 97318390292621) (lf 12885426228) (lf 97318390292621) (lf 97318390292621)) (node (lf 1769682) (lf 1130514566540247052) (lf 1769682) (lf 1769682)) (node (lf 1711434936395595868) (lf 7453376395475658784780) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1237015) (lf 8412724189696705167388) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578646) (lf 112162400469046) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15034212570) (lf 1130500274499485732) (lf 15034212570) (lf 15034212570)) (node (lf 3211553) (lf 1044936278686892054) (lf 3211553) (lf 3211553))) (node (node (lf 10478164982626875818004) (lf 1035937872303685672) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 141300197695665) (lf 8265123235300205346880) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608413863) (lf 1130512370872401982) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244363) (lf 8781650066171335786528) (lf 3244363) (lf 3244363))) (node (node (lf 55528894341157) (lf 864785692227010604) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455614601) (lf 16643981398) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944113) (lf 792708305771692040) (lf 7449944113) (lf 7449944113)) (node (lf 3187075) (lf 8781559997477323096102) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42334217805837) (lf 1116978477548339228) (lf 8781560010671462629438) (lf 42334217805837)) (node (lf 1450155) (lf 119852807929908) (lf 1450155) (lf 1450155)) (node (lf 66526963769417) (lf 1130493676490096662) (lf 66526963769417) (lf 66526963769417)) (node (lf 3252619) (lf 828753600833699860) (lf 3252619) (lf 3252619))) (node (node (lf 12416376969) (lf 918828887084204072) (lf 12416376969) (lf 12416376969)) (node (lf 136902151184567) (lf 12214681654) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025113761) (lf 1130514568285077542) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309867) (lf 936836693758312474) (lf 3309867) (lf 3309867))) (node (node (lf 2214846491) (lf 704552) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 8412634141893413404744) (lf 14161633475) (lf 14161633475)) (node (lf 8121032805) (lf 1130522267014070342) (lf 8121032805) (lf 8121032805)) (node (lf 3391835) (lf 909828290805055524) (lf 3391835) (lf 3391835))) (node (node (lf 10847144912192639614982) (lf 8412634126500250615852) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979623499) (lf 1117015860944126048) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056439) (lf 7305766411889671651336) (lf 2056439) (lf 2056439)) (node (lf 327691) (lf 7969903260431649685546) (lf 327691) (lf 327691))))) (node (node (node (node (lf 548899) (lf 126450683002891) (lf 8560181059691454447664) (lf 548899)) (node (lf 32438613270563) (lf 9150611975841031946284) (lf 32438613270563) (lf 32438613270563)) (node (lf 129756332400842) (lf 1130491476527284232) (lf 129756332400842) (lf 129756332400842)) (node (lf 16712130791) (lf 999913475613114376) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 8043645193033766928412) (lf 8781560015069509140550) (lf 2214731789)) (node (lf 11215908654132547092496) (lf 16643981364) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 50033349713947) (lf 137999044608026) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293453) (lf 7010456384819777716246) (lf 3293453) (lf 3293453))) (node (node (lf 32437673631771) (lf 864791188308672552) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 102261695627322) (lf 12684992669) (lf 12684992669)) (node (lf 15504007331) (lf 1130531061228175402) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 972891879056801818) (lf 3391803) (lf 3391803))) (node (node (lf 15101075617) (lf 819749693805723692) (lf 15101075617) (lf 15101075617)) (node (lf 47834057990211) (lf 112157300277324) (lf 47834057990211) (lf 47834057990211)) (node (lf 61030211084331) (lf 6493920521460625080328) (lf 61030211084331) (lf 61030211084331)) (node (lf 3408231) (lf 828755801064947750) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630618117) (lf 864776894657396764) (lf 127555697705028) (lf 4630618117)) (node (lf 59926403964941) (lf 1008908577555300404) (lf 59926403964941) (lf 59926403964941)) (node (lf 15034097868) (lf 1130531058946473992) (lf 15034097868) (lf 15034097868)) (node (lf 1153058410315055288) (lf 7453250294686092181516) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14161207443) (lf 8412634117704157593628) (lf 1044957173300133982) (lf 14161207443)) (node (lf 1387172460461703188) (lf 7527172402059630149686) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510321693) (lf 1130512368859136032) (lf 6510321693) (lf 6510321693)) (node (lf 3326231) (lf 936842191048097814) (lf 3326231) (lf 3326231))) (node (node (lf 119859250954395) (lf 12482723880) (lf 119859250954395) (lf 119859250954395)) (node (lf 35738356162593) (lf 900825484362317888) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616103) (lf 1071953476190060592) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178821) (lf 7453340377673756033056) (lf 3178821) (lf 3178821))) (node (node (lf 8338730055520019054755) (lf 8264961094718503436332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259987013) (lf 13691076684) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693645) (lf 7453223270889304653832) (lf 7315693645) (lf 7315693645)) (node (lf 3391859) (lf 972878685722574886) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9740061023700435124228) (lf 8412490002516081475612) (lf 891817184522174526) (lf 9740061023700435124228)) (node (lf 97318390243469) (lf 1008916274136809524) (lf 97318390243469) (lf 97318390243469)) (node (lf 1769620) (lf 1130534357749841932) (lf 1769620) (lf 1769620)) (node (lf 2105581) (lf 8191264172823892541452) (lf 2105581) (lf 2105581))) (node (node (lf 10256777044238822162438) (lf 123155772080156) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015777091751) (lf 12214517814) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843297) (lf 1071946879120293924) (lf 1843297) (lf 1843297)) (node (lf 3260709) (lf 7969849206241004863510) (lf 3260709) (lf 3260709))) (node (node (lf 88521223397525) (lf 112155958018088) (lf 88521223397525) (lf 88521223397525)) (node (lf 9445602264933595545760) (lf 8412724209487914467392) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8781695141208057757862) (lf 138002669486142) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457357) (lf 936839992964333604) (lf 3457357) (lf 3457357))) (node (node (lf 125905692565637) (lf 864785693569187884) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668971721) (lf 9150593986731289870426) (lf 128107668971721) (lf 128107668971721)) (node (lf 202317522337840) (lf 7969786148149640167432) (lf 202317522337840) (lf 202317522337840)) (node (lf 3416479) (lf 8560289140584953397286) (lf 3416479) (lf 3416479)))) (node (node (node (lf 81000834017453136398098442) (lf 7527091322972686172188) (lf 8560289153779092930622) (lf 81000834017453136398098442)) (node (lf 1400999) (lf 704564) (lf 1400999) (lf 1400999)) (node (lf 15101272265) (lf 138001058545686) (lf 15101272265) (lf 15101272265)) (node (lf 3326211) (lf 8560081965106489327636) (lf 3326211) (lf 3326211))) (node (node (lf 12416458901) (lf 1035922479140667432) (lf 12416458901) (lf 12416458901)) (node (lf 1531963) (lf 864793390150582330) (lf 1531963) (lf 1531963)) (node (lf 141302345375905) (lf 1130522264866586662) (lf 141302345375905) (lf 141302345375905)) (node (lf 3457325) (lf 936839992293244954) (lf 3457325) (lf 3457325))) (node (node (lf 2080595991) (lf 1117012562409111592) (lf 2080595991) (lf 2080595991)) (node (lf 55530236715075) (lf 1026930672914841672) (lf 55530236715075) (lf 55530236715075)) (node (lf 66527500738601) (lf 138002669584458) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539291) (lf 1044936279626416164) (lf 3539291) (lf 3539291))) (node (node (lf 126456052375714) (lf 981879282807259180) (lf 126456052375714) (lf 126456052375714)) (node (lf 99740291179273090748661770) (lf 9150621013826612281444) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056419) (lf 891787497708224520) (lf 2056419) (lf 2056419)) (node (lf 94565113888779) (lf 855785096081817648) (lf 94565113888779) (lf 94565113888779))))) (node (node (node (node (lf 1597573) (lf 14630469643) (lf 8191264192615101841456) (lf 1597573)) (node (lf 10994736881380184383498) (lf 11543593004) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 129756332400780) (lf 1130500272620437512) (lf 129756332400780) (lf 129756332400780)) (node (lf 2039929) (lf 8560289124092278980616) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 9150449837458353291292) (lf 8191327255104513048646) (lf 3288604689)) (node (lf 3691421747) (lf 8264979114614571089974) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066955) (lf 1130514567479771162) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 7010483406417541988374) (lf 3260687) (lf 3260687))) (node (node (lf 50031738740763) (lf 1008906378532012072) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356211743) (lf 981886980462428218) (lf 35738356211743) (lf 35738356211743)) (node (lf 57731139018789) (lf 1130507971886301232) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211583) (lf 8191093047033168429088) (lf 3211583) (lf 3211583))) (node (node (lf 2885984291) (lf 918828887084269612) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 119860458373196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076604459) (lf 828744803935240200) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391851) (lf 792724798446108710) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9463472261) (lf 1008892084880736284) (lf 114362766786634) (lf 9463472261)) (node (lf 59926403915789) (lf 12482723892) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107586579) (lf 1130488178260787212) (lf 6107586579) (lf 6107586579)) (node (lf 1007723) (lf 8781442889593360089100) (lf 1007723) (lf 1007723))) (node (node (lf 29139004465157) (lf 1026906483659030556) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638307680295) (lf 900819988146356278) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332690034767) (lf 138002669240352) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277083) (lf 7453277321781414592534) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 1008911876090232872) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926222913568) (lf 918839882871832640) (lf 175926222913568) (lf 175926222913568)) (node (lf 65428391780391) (lf 111063023444042) (lf 65428391780391) (lf 65428391780391)) (node (lf 3211591) (lf 114359947264032) (lf 3211591) (lf 3211591))) (node (node (lf 55528894275619) (lf 9150404810258172526636) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259986953) (lf 14630469718) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676909) (lf 828753600028393480) (lf 15906676909) (lf 15906676909)) (node (lf 3252619) (lf 7453340380972290916390) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205152083120300038) (lf 837755296490618908) (lf 7453376422963449479230) (lf 9740205152083120300038)) (node (lf 103915460010125) (lf 112155958018100) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106488855) (lf 1130494775867523092) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249018081) (lf 8781650055176219508748) (lf 17249018081) (lf 17249018081))) (node (node (lf 12215050386) (lf 1035913683316555804) (lf 12215050386) (lf 12215050386)) (node (lf 105015642742935) (lf 119858981978166) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401457348696) (lf 101166210785318) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260711) (lf 7969903249436533407766) (lf 3260711) (lf 3260711))) (node (node (lf 88521223348365) (lf 1035940071326973992) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 9150611986836148224064) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 1130534361105285182) (lf 1908841) (lf 1908841)) (node (lf 3277139) (lf 792723698934480932) (lf 3277139) (lf 3277139))) (node (node (lf 125355399856260) (lf 900814489246040108) (lf 125355399856260) (lf 125355399856260)) (node (lf 1044953874766045382) (lf 125358956118106) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 974899) (lf 855785093397463048) (lf 974899) (lf 974899)) (node (lf 3539325) (lf 909828291207708714) (lf 3539325) (lf 3539325)))) (node (node (node (lf 112711552835717) (lf 819740901202378780) (lf 1044943972181000260) (lf 112711552835717)) (node (lf 1958055) (lf 1117012562409111604) (lf 1958055) (lf 1958055)) (node (lf 1777865) (lf 909809596355919894) (lf 1777865) (lf 1777865)) (node (lf 3547567) (lf 909808493555908628) (lf 3547567) (lf 3547567))) (node (node (lf 14564139157) (lf 100059182432296) (lf 14564139157) (lf 14564139157)) (node (lf 11585104751532957909034) (lf 8265042167208377647162) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1153045214564843680) (lf 1130500274902138922) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3244337) (lf 909828290133966874) (lf 3244337) (lf 3244337))) (node (node (lf 6375596055) (lf 1117015860944044072) (lf 6375596055) (lf 6375596055)) (node (lf 11953940561512800755778) (lf 981894677043822664) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047028777) (lf 1130534361910591562) (lf 7047028777) (lf 7047028777)) (node (lf 3318163) (lf 999889283538518052) (lf 3318163) (lf 3318163))) (node (node (lf 26940786663433) (lf 1116987273641639980) (lf 26940786663433) (lf 26940786663433)) (node (lf 119860459299010) (lf 136354743648356) (lf 119860459299010) (lf 119860459299010)) (node (lf 1859763) (lf 1044909887320522760) (lf 1859763) (lf 1859763)) (node (lf 425991) (lf 114361558761520) (lf 425991) (lf 425991)))))) (node (node (node (node (node (lf 286725) (lf 12482723851) (lf 7453340386469849055280) (lf 286725)) (node (lf 57727112224777) (lf 119858310889516) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 137999850315814) (lf 1679437) (lf 1679437)) (node (lf 958517) (lf 8560181037701221892104) (lf 958517) (lf 958517))) (node (node (lf 112161730035853) (lf 8264979100320919928860) (lf 127557308317764) (lf 112161730035853)) (node (lf 35737416605713) (lf 15033172020) (lf 35737416605713) (lf 35737416605713)) (node (lf 16711885001) (lf 1130491477735243802) (lf 16711885001) (lf 16711885001)) (node (lf 3260681) (lf 7969903248337021779988) (lf 3260681) (lf 3260681))) (node (node (lf 828750302433935496) (lf 5771788328) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9224227824150619963546) (lf 8265060181606887161914) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6778806339) (lf 909820591069544490) (lf 6778806339) (lf 6778806339)) (node (lf 3473717) (lf 909811792090791962) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293649) (lf 15301640232) (lf 53330676293649) (lf 53330676293649)) (node (lf 1630279) (lf 9150611991234194735176) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 1130534362850115672) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539297) (lf 936859784173928484) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1089541) (lf 868363) (lf 8560289146082511536176) (lf 1089541)) (node (lf 12550758563) (lf 918834384642424884) (lf 12550758563) (lf 12550758563)) (node (lf 7449731143) (lf 909801899371872264) (lf 7449731143) (lf 7449731143)) (node (lf 136905775456441) (lf 6493992581253686394892) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1812127763) (lf 8265042150715703230492) (lf 1044949476316086346) (lf 1812127763)) (node (lf 3691405331) (lf 102266795671606) (lf 3691405331) (lf 3691405331)) (node (lf 1126021967331868826) (lf 1130534358689366042) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227925) (lf 828752501456273430) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897410068490) (lf 12214255656) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1432179320012849182) (lf 9150611983537613340730) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 129757943210210) (lf 1130514568956166192) (lf 129757943210210) (lf 129757943210210)) (node (lf 3375425) (lf 8191120068630932701216) (lf 3375425) (lf 3375425))) (node (node (lf 6644129827) (lf 94565113954348) (lf 6644129827) (lf 6644129827)) (node (lf 13423403202) (lf 1026932872340865100) (lf 13423403202) (lf 13423403202)) (node (lf 893035) (lf 7453178234893030866952) (lf 893035) (lf 893035)) (node (lf 3375473) (lf 8560081975002093977638) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11074183301) (lf 10469310492) (lf 118761215950936) (lf 11074183301)) (node (lf 11068532859376786243596) (lf 1008911876090232884) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698569923) (lf 1130500272888872972) (lf 14698569923) (lf 14698569923)) (node (lf 1007725) (lf 8191210129628363997196) (lf 1007725) (lf 1007725))) (node (node (lf 1286293) (lf 981870487788011548) (lf 1286293) (lf 1286293)) (node (lf 65425170161687) (lf 8412634131997808754742) (lf 65425170161687) (lf 65425170161687)) (node (lf 12913153249393756454942) (lf 1130496975964553252) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3490077) (lf 891813891356016662) (lf 3490077) (lf 3490077))) (node (node (lf 51129505521685) (lf 109956934729768) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115557171377) (lf 1008911876090413120) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777095) (lf 138004280049768) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457353) (lf 8781559994178788212768) (lf 3457353) (lf 3457353))) (node (node (lf 55528894308389) (lf 8412553061706957799468) (lf 55528894308389) (lf 55528894308389)) (node (lf 12101532535098123534344) (lf 15301640278) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7449927759) (lf 828755799051681800) (lf 7449927759) (lf 7449927759)) (node (lf 3473785) (lf 7969903258232626429990) (lf 3473785) (lf 3473785)))) (node (node (node (lf 352267) (lf 981870486713958428) (lf 7969903271426765963326) (lf 352267)) (node (lf 8707709976289488486540) (lf 112157300195380) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53332287348809) (lf 1130534358286712852) (lf 53332287348809) (lf 53332287348809)) (node (lf 3187075) (lf 6493992585651732906004) (lf 3187075) (lf 3187075))) (node (node (lf 10805764233) (lf 819749693805658152) (lf 10805764233) (lf 10805764233)) (node (lf 9076653869361651826838) (lf 9150611981338590085174) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 141302345490649) (lf 1130512369261789222) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195179) (lf 8560289131788860375062) (lf 3195179) (lf 3195179))) (node (node (lf 846764701413228684) (lf 123151745466408) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13624729795) (lf 918844280918343752) (lf 13624729795) (lf 13624729795)) (node (lf 7047274537) (lf 138004682096708) (lf 7047274537) (lf 7047274537)) (node (lf 3293529) (lf 8191147092427720228900) (lf 3293529) (lf 3293529))) (node (node (lf 10847144904496058220550) (lf 109962706092076) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663051) (lf 1026943867457142880) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 1044936277747367944) (lf 811059) (lf 811059)) (node (lf 112155286634507) (lf 7453376411968333201450) (lf 112155286634507) (lf 112155286634507))))) (node (node (node (node (lf 548875) (lf 112157300195339) (lf 7453376415266868084784) (lf 548875)) (node (lf 10920940892388331929608) (lf 123156845821996) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12249124504285601153036) (lf 1130484879457419272) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986798679) (lf 8560199052099731406856) (lf 7986798679) (lf 7986798679))) (node (node (lf 647185) (lf 7379562406379015110684) (lf 936859786455629894) (lf 647185)) (node (lf 4362477609) (lf 15301640244) (lf 4362477609) (lf 4362477609)) (node (lf 51133398212635) (lf 1130500273828397082) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195149) (lf 972891878654148628) (lf 3195149) (lf 3195149))) (node (node (lf 972878685320429704) (lf 126450682724392) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12685107357) (lf 981886979388653626) (lf 12685107357) (lf 12685107357)) (node (lf 15369789635) (lf 138002669322282) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 936859783502839834) (lf 3424567) (lf 3424567))) (node (node (lf 12953329821) (lf 136347495776296) (lf 12953329821) (lf 12953329821)) (node (lf 47834058006599) (lf 136352864600136) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355080093896) (lf 6493884492663606050824) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457381) (lf 8781623046772594769956) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630585349) (lf 85765396955164) (lf 999903583229689918) (lf 4630585349)) (node (lf 26941055131661) (lf 1026920777309929524) (lf 26941055131661) (lf 26941055131661)) (node (lf 123159329734856) (lf 138002669043720) (lf 123159329734856) (lf 123159329734856)) (node (lf 136904835801273) (lf 828753600296828940) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013707411) (lf 918820091662532636) (lf 8781695125257353756746) (lf 12013707411)) (node (lf 12550824099) (lf 8412580088802280210486) (lf 12550824099) (lf 12550824099)) (node (lf 6241869901) (lf 101165808132128) (lf 6241869901) (lf 6241869901)) (node (lf 3227927) (lf 7453232285785140805654) (lf 3227927) (lf 3227927))) (node (node (lf 120409073868947) (lf 981886979388424232) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325111) (lf 12483117114) (lf 12819325111) (lf 12819325111)) (node (lf 129757943210148) (lf 1130525564072607792) (lf 129757943210148) (lf 129757943210148)) (node (lf 3506497) (lf 909828290536620064) (lf 3506497) (lf 3506497))) (node (node (lf 15235063971) (lf 7379517379178834346028) (lf 15235063971) (lf 15235063971)) (node (lf 15436669122) (lf 9150621000632472748108) (lf 15436669122) (lf 15436669122)) (node (lf 893029) (lf 6125057697579801018376) (lf 893029) (lf 893029)) (node (lf 3482023) (lf 891813892429758502) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 7527046286976412385308) (lf 1044953873154637912) (lf 581639)) (node (lf 130304007577771) (lf 918844280247222324) (lf 130304007577771) (lf 130304007577771)) (node (lf 14497235092) (lf 138002669076492) (lf 14497235092) (lf 14497235092)) (node (lf 2105595) (lf 8781541968785162420236) (lf 2105595) (lf 2105595))) (node (node (lf 47832447049751) (lf 8486511165991677591580) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512780695877238806) (lf 1008906378532274230) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15034212570) (lf 138001058660388) (lf 15034212570) (lf 15034212570)) (node (lf 3244321) (lf 7305766419586253045782) (lf 3244321) (lf 3244321))) (node (node (lf 10478164982626875817996) (lf 109958276907048) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 141300197630113) (lf 8412697187890150195264) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143297191) (lf 909831586185822270) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293515) (lf 6494001601647080685604) (lf 3293515) (lf 3293515))) (node (node (lf 55528894275589) (lf 8043645201829859950636) (lf 55528894275589) (lf 55528894275589)) (node (lf 128107668906183) (lf 8412724223781565628506) (lf 128107668906183) (lf 128107668906183)) (node (lf 202317522370664) (lf 7305703361494888349704) (lf 202317522370664) (lf 202317522370664)) (node (lf 3219847) (lf 972891879862108198) (lf 3219847) (lf 3219847)))) (node (node (node (lf 80999653353768227677749252) (lf 10469408796) (lf 972891881472720958) (lf 80999653353768227677749252)) (node (lf 1450151) (lf 123151745466420) (lf 1450151) (lf 1450151)) (node (lf 1549291054346977352) (lf 1130494776001740822) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3260675) (lf 7453232284685629177876) (lf 3260675) (lf 3260675))) (node (node (lf 14563860617) (lf 94563771711528) (lf 14563860617) (lf 14563860617)) (node (lf 16711622839) (lf 136351656640566) (lf 16711622839) (lf 16711622839)) (node (lf 141302345490593) (lf 114360350318630) (lf 141302345490593) (lf 141302345490593)) (node (lf 3375405) (lf 7453223280784909303834) (lf 3375405) (lf 3375405))) (node (node (lf 2214846487) (lf 1008926169741606952) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 8486421118188385828936) (lf 15235375299) (lf 15235375299)) (node (lf 7047258185) (lf 1130525565549002822) (lf 7047258185) (lf 7047258185)) (node (lf 3440987) (lf 114361558663204) (lf 3440987) (lf 3440987))) (node (node (lf 15503515811) (lf 918828889097732140) (lf 15503515811) (lf 15503515811)) (node (lf 58829979639883) (lf 15033253984) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023651) (lf 7453340364479616499720) (lf 2023651) (lf 2023651)) (node (lf 94561490010123) (lf 8191264189316566958122) (lf 94561490010123) (lf 94561490010123))))) (node (node (node (node (lf 77978150488493595035746308) (lf 704519) (lf 8781541988576371720240) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 125355869110316) (lf 58827831877675) (lf 58827831877675)) (node (lf 114362968260748) (lf 1130493675550572552) (lf 114362968260748) (lf 114362968260748)) (node (lf 16712130743) (lf 1044949471886901256) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473613) (lf 8265006121918684200988) (lf 972891882009591878) (lf 3288473613)) (node (lf 12953460909) (lf 7379535399074901999670) (lf 12953460909) (lf 12953460909)) (node (lf 104576584825608357357961290) (lf 1130512368456482842) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162383) (lf 7453178242589612261398) (lf 3162383) (lf 3162383))) (node (node (lf 32437539397651) (lf 900819985864507432) (lf 32437539397651) (lf 32437539397651)) (node (lf 1564735) (lf 12482953274) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1130534359763107882) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 8781650062872800903194) (lf 3440955) (lf 3440955))) (node (node (lf 123158188531868) (lf 837764092583641132) (lf 123158188531868) (lf 123158188531868)) (node (lf 56630151012419) (lf 13690912844) (lf 56630151012419) (lf 56630151012419)) (node (lf 59930565173323) (lf 7453151213295266594824) (lf 59930565173323) (lf 59930565173323)) (node (lf 3424615) (lf 7453250308979743342630) (lf 3424615) (lf 3424615)))) (node (node (node (lf 2483200005) (lf 918820090991149084) (lf 909835988728627270) (lf 2483200005)) (node (lf 26941055082509) (lf 1026922976333217844) (lf 26941055082509) (lf 26941055082509)) (node (lf 15034097864) (lf 1130534357481406472) (lf 15034097864) (lf 15034097864)) (node (lf 1121531562716496056) (lf 7453277316283856453644) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14161240211) (lf 918820093004709916) (lf 1071978771064406110) (lf 14161240211)) (node (lf 11363716796102272647188) (lf 900819986804178998) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241755165) (lf 909815093511405600) (lf 6241755165) (lf 6241755165)) (node (lf 3162395) (lf 828759098526138390) (lf 3162395) (lf 3162395))) (node (node (lf 981886983818403986) (lf 918839882200645672) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 175926223028272) (lf 8265042170506912530496) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731273252903) (lf 1130534360165761072) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195205) (lf 936853186835628064) (lf 3195205) (lf 3195205))) (node (node (lf 1351717) (lf 8412535047308448284716) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 136353133035596) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 936838891573641224) (lf 7315693613) (lf 7315693613)) (node (lf 3424627) (lf 999900283486847014) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9740205138888510980100) (lf 774704904928591900) (lf 909831583300091966) (lf 9740205138888510980100)) (node (lf 130304007577765) (lf 1026930672914726964) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106587159) (lf 1130485979774369812) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105533) (lf 8560199054298754662412) (lf 2105533) (lf 2105533))) (node (node (lf 10256777044239291965446) (lf 1026906484061798428) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015777091735) (lf 8265123229802647207990) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690051105) (lf 1130534359360454692) (lf 53332690051105) (lf 53332690051105)) (node (lf 3162407) (lf 8191210135125922136086) (lf 3162407) (lf 3162407))) (node (node (lf 88521223397517) (lf 981896874993221672) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602264933595480224) (lf 1008911876761583680) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076843046387410583718) (lf 1130522266477199422) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490125) (lf 8560036937906308562980) (lf 3490125) (lf 3490125))) (node (node (lf 94569074278532) (lf 9150449846254446313516) (lf 94569074278532) (lf 94569074278532)) (node (lf 119311039013001) (lf 123159932829786) (lf 119311039013001) (lf 119311039013001)) (node (lf 202317388120112) (lf 8191147077034557440008) (lf 202317388120112) (lf 202317388120112)) (node (lf 3441021) (lf 828759099868315690) (lf 3441021) (lf 3441021)))) (node (node (node (lf 81000834017453136196747268) (lf 8043600157037493141532) (lf 909835981346619460) (lf 81000834017453136196747268)) (node (lf 1564843) (lf 1008926169741606964) (lf 1564843) (lf 1564843)) (node (lf 16711950553) (lf 1130507970141470742) (lf 16711950553) (lf 16711950553)) (node (lf 3416479) (lf 909828289731313684) (lf 3416479) (lf 3416479))) (node (node (lf 14563942549) (lf 94565113888808) (lf 14563942549) (lf 14563942549)) (node (lf 34638576115739) (lf 105565599039546) (lf 34638576115739) (lf 34638576115739)) (node (lf 1153045214564909264) (lf 1130525563401519142) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522861) (lf 7453250302382673575962) (lf 3522861) (lf 3522861))) (node (node (lf 4228112411) (lf 14630469672) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150531) (lf 109958277021768) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731139051561) (lf 1130522267282505802) (lf 57731139051561) (lf 57731139051561)) (node (lf 3162463) (lf 1071957877390688292) (lf 3162463) (lf 3162463))) (node (node (lf 26940786663461) (lf 1008900880974135340) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385855918090) (lf 126459138850916) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056403) (lf 909801896486141960) (lf 2056403) (lf 2056403)) (node (lf 11543085067) (lf 101166881472560) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 1335443) (lf 15033171979) (lf 8560199074089963962416) (lf 1335443)) (node (lf 10994736881380117200906) (lf 136350985551916) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302214727) (lf 138001058430984) (lf 5302214727) (lf 5302214727)) (node (lf 13872496543863466164312) (lf 7453151215494289850380) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1204243) (lf 105563585773596) (lf 8560262136579375169606) (lf 1204243)) (node (lf 3959857203) (lf 8412553067204515938358) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066907) (lf 138002669191194) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 7453205264187376533526) (lf 3293455) (lf 3293455))) (node (node (lf 50031738707987) (lf 1026920777309929512) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576148511) (lf 119859250413626) (lf 34638576148511) (lf 34638576148511)) (node (lf 107598678076773038304280644) (lf 138000521003056) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244351) (lf 828753601639006240) (lf 3244351) (lf 3244351))) (node (node (lf 3422855203) (lf 94563771777068) (lf 3422855203) (lf 3422855203)) (node (lf 98531217785703672605851654) (lf 8412724216084984234060) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261609034) (lf 7305586267904576503816) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3441003) (lf 7305703377987562766374) (lf 3441003) (lf 3441003)))) (node (node (node (lf 10000343173) (lf 1026906483658653724) (lf 972888582535184458) (lf 10000343173)) (node (lf 11068262641749675245580) (lf 900825483422728244) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12470404365078690807826) (lf 1130491476795719692) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1007707) (lf 909828289194442764) (lf 1007707) (lf 1007707))) (node (node (lf 10182836931262867980292) (lf 85769021210652) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638307680279) (lf 109963377180726) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332690001999) (lf 1130522264463933472) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293467) (lf 936845489583030294) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236557) (lf 1026926274868150312) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389105) (lf 8043699256020504772672) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808136231) (lf 138002266783818) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227975) (lf 7453376406470775062560) (lf 3227975) (lf 3227975))) (node (node (lf 29140078370853) (lf 100067101294636) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745221) (lf 1026943867054456918) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906480301) (lf 7453232278088559411208) (lf 15906480301) (lf 15906480301)) (node (lf 3375481) (lf 936853187238281254) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13490004101) (lf 864776894657495068) (lf 936857586895470654) (lf 13490004101)) (node (lf 130303739076749) (lf 981896874993221684) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641372183) (lf 1130496974890811412) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018049) (lf 8781695091172493295628) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805764245) (lf 126454307012636) (lf 10805764245) (lf 10805764245)) (node (lf 7010591510958326464662) (lf 8412724203990356328502) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12986944728738600517664) (lf 101166210834470) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309863) (lf 8560199059796312801302) (lf 3309863) (lf 3309863))) (node (node (lf 103914654638221) (lf 112157300195368) (lf 103914654638221) (lf 103914654638221)) (node (lf 4765294659) (lf 125357211287616) (lf 4765294659) (lf 4765294659)) (node (lf 7047274597) (lf 138001997414468) (lf 7047274597) (lf 7047274597)) (node (lf 3359063) (lf 7305703376888051138596) (lf 3359063) (lf 3359063))) (node (node (lf 125355869642884) (lf 8043681230626878980140) (lf 125355869642884) (lf 125355869642884)) (node (lf 972891882211819656) (lf 1035947768177016922) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1007715) (lf 891813890416492552) (lf 1007715) (lf 1007715)) (node (lf 3383707) (lf 114361558712362) (lf 3383707) (lf 3383707)))) (node (node (node (lf 112711552966797) (lf 100066027552796) (lf 999910174259494980) (lf 112711552966797)) (node (lf 1958079) (lf 14630469684) (lf 1958079) (lf 1958079)) (node (lf 2040025) (lf 1130514567211335702) (lf 2040025) (lf 2040025)) (node (lf 3383707) (lf 114359141957652) (lf 3383707) (lf 3383707))) (node (node (lf 12416458889) (lf 102258474123304) (lf 12416458889) (lf 12416458889)) (node (lf 11585104751532957909018) (lf 8486403096093294919738) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1153045214162190496) (lf 138001058709546) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3309873) (lf 114361558581274) (lf 3309873) (lf 3309873))) (node (node (lf 6375858207) (lf 15033172008) (lf 6375858207) (lf 6375858207)) (node (lf 11953832472922519257092) (lf 119860189937736) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500509225) (lf 118761215451224) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408225) (lf 1071946878650187812) (lf 3408225) (lf 3408225))) (node (node (lf 57727649128487) (lf 11543429164) (lf 57727649128487) (lf 57727649128487)) (node (lf 13691871426) (lf 15435907174) (lf 13691871426) (lf 13691871426)) (node (lf 1728691) (lf 7453376393276635529224) (lf 1728691) (lf 1728691)) (node (lf 425995) (lf 972878686393663536) (lf 425995) (lf 425995)))))) (node (node (node (node (node (lf 548869) (lf 105560230330375) (lf 891809487940780080) (lf 548869)) (node (lf 57727649128457) (lf 8412724198492798189612) (lf 57727649128457) (lf 57727649128457)) (node (lf 42336231399437) (lf 138002266234954) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 936859782294880264) (lf 8121147495) (lf 8121147495))) (node (node (lf 918828892453707908) (lf 837755299711893532) (lf 999917870841004100) (lf 918828892453707908)) (node (lf 4362477613) (lf 1035953265466703924) (lf 4362477613) (lf 4362477613)) (node (lf 1794139) (lf 1130493676758532122) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 8191264177221939052564) (lf 3293449) (lf 3293449))) (node (node (lf 972865490509791368) (lf 119852807651368) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9224218816401005428890) (lf 918836585679126586) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7181492323) (lf 909820591472197674) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 114359544610842) (lf 3522869) (lf 3522869))) (node (node (lf 10625612834976808796176) (lf 126450951569448) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 43435608825923) (lf 125357748158536) (lf 43435608825923) (lf 43435608825923)) (node (lf 1117020816129425608) (lf 1130534363252768862) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375461) (lf 8191264186018032074788) (lf 3375461) (lf 3375461)))) (node (node (node (lf 872488965) (lf 16643981319) (lf 8781695110963702595632) (lf 872488965)) (node (lf 102266125508770) (lf 100061329932340) (lf 102266125508770) (lf 102266125508770)) (node (lf 7449862223) (lf 909801899774525448) (lf 7449862223) (lf 7449862223)) (node (lf 141303956185305) (lf 7453223273088327909388) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5570256915) (lf 8486403079600620503068) (lf 1071971074080358474) (lf 5570256915)) (node (lf 12550856883) (lf 7379562420672666271798) (lf 12550856883) (lf 12550856883)) (node (lf 1126021967331803290) (lf 1130494776672829472) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3277077) (lf 7453223278585886048278) (lf 3277077) (lf 3277077))) (node (node (lf 102814874558611) (lf 900822184887795752) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405495) (lf 125356808634426) (lf 106115691405495) (lf 106115691405495)) (node (lf 1062977070778040484) (lf 114361021456432) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3408193) (lf 7453277327278972731424) (lf 3408193) (lf 3408193))) (node (node (lf 11208532131) (lf 1116987273641361452) (lf 11208532131) (lf 11208532131)) (node (lf 126457260597442) (lf 9150611993433217990732) (lf 126457260597442) (lf 126457260597442)) (node (lf 7315742821) (lf 7453205256490795139080) (lf 7315742821) (lf 7315742821)) (node (lf 3408241) (lf 8781442903887011250214) (lf 3408241) (lf 3408241)))) (node (node (node (lf 73735) (lf 774704901304713244) (lf 122059750834270) (lf 73735)) (node (lf 97318390292645) (lf 1026926274868150324) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 1130507969470382092) (lf 14698569875) (lf 14698569875)) (node (lf 1007709) (lf 909804095509397516) (lf 1007709) (lf 1007709))) (node (node (lf 1220741) (lf 9150566931048665137180) (lf 1220741) (lf 1220741)) (node (lf 11437260579116744491030) (lf 918834386655871030) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12913148743045081579550) (lf 792723702222815268) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522845) (lf 909828289865531414) (lf 3522845) (lf 3522845))) (node (node (lf 51129505521677) (lf 1008916274136809512) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557105825) (lf 105560230510656) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777063) (lf 138004682702958) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162443) (lf 972891879459455008) (lf 3162443) (lf 3162443))) (node (node (lf 55528088969221) (lf 837764095804915756) (lf 55528088969221) (lf 55528088969221)) (node (lf 119311039013063) (lf 15435874390) (lf 119311039013063) (lf 119311039013063)) (node (lf 1958118) (lf 7453250292487068925960) (lf 1958118) (lf 1958118)) (node (lf 3506553) (lf 8191264187117543702566) (lf 3506553) (lf 3506553)))) (node (node (node (lf 614411) (lf 1008892084880834588) (lf 8191264200311683235902) (lf 614411)) (node (lf 8707709974640019669132) (lf 1117004865827602484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526963769431) (lf 1130488178931875862) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195139) (lf 7453223277486374420500) (lf 3195139) (lf 3195139))) (node (node (lf 12416458903) (lf 864785690750451752) (lf 12416458903) (lf 12416458903)) (node (lf 9076653868811560468630) (lf 125356540198966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025179297) (lf 909818392046288934) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244331) (lf 7010483408616565243930) (lf 3244331) (lf 3244331))) (node (node (lf 846763051944411276) (lf 125351037157416) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161600707) (lf 8043699260418551283784) (lf 14161600707) (lf 14161600707)) (node (lf 66527500754985) (lf 1130514570432561222) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342681) (lf 8560081973902582349860) (lf 3342681) (lf 3342681))) (node (node (lf 88859811120682653817520134) (lf 8043699245025388494892) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033081294923) (lf 125359358771296) (lf 50033081294923) (lf 50033081294923)) (node (lf 679987) (lf 1071957875511640072) (lf 679987) (lf 679987)) (node (lf 7113867275) (lf 936857585553293354) (lf 7113867275) (lf 7113867275))))) (node (node (node (node (lf 286739) (lf 13690830855) (lf 936857585955946544) (lf 286739)) (node (lf 10920940892388331913224) (lf 8486529189186280128556) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 114912724082829) (lf 1130485978969063432) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798647) (lf 8781559980984648679432) (lf 7986798647) (lf 7986798647))) (node (node (lf 9961593097067841011718) (lf 7527136358968959959068) (lf 8191264204709729747014) (lf 9961593097067841011718)) (node (lf 3288670225) (lf 15435874356) (lf 3288670225) (lf 3288670225)) (node (lf 52232909905947) (lf 138001058578458) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244301) (lf 1044949472692207636) (lf 3244301) (lf 3244301))) (node (node (lf 972878685320413320) (lf 136347495333928) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953559213) (lf 1008908577555529786) (lf 12953559213) (lf 12953559213)) (node (lf 15369789603) (lf 1130522265135022122) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 7969903251635556663322) (lf 3522871) (lf 3522871))) (node (node (lf 15100813469) (lf 868392) (lf 15100813469) (lf 15100813469)) (node (lf 56630151028807) (lf 981896874993303628) (lf 56630151028807) (lf 56630151028807)) (node (lf 136355080077512) (lf 7453115184498247565320) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539301) (lf 8781650068370359042084) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1409392645) (lf 819740897712603164) (lf 111063023042628) (lf 1409392645)) (node (lf 59926672416811) (lf 12214255668) (lf 59926672416811) (lf 59926672416811)) (node (lf 123159329734856) (lf 1130522262853320712) (lf 123159329734856) (lf 123159329734856)) (node (lf 1153058410315186392) (lf 7453232280287582666764) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14161191059) (lf 8043699236229295472668) (lf 999917878491463768) (lf 14161191059)) (node (lf 12550824083) (lf 864791191127326774) (lf 12550824083) (lf 12550824083)) (node (lf 6241869853) (lf 1130507970812559392) (lf 6241869853) (lf 6241869853)) (node (lf 3277079) (lf 936839992024809494) (lf 3277079) (lf 3277079))) (node (node (lf 102265051635858) (lf 102261695397928) (lf 102265051635858) (lf 102265051635858)) (node (lf 105565935583414) (lf 136351925076026) (lf 105565935583414) (lf 105565935583414)) (node (lf 1892455) (lf 1044931878828441648) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 114361558630432) (lf 3522881) (lf 3522881))) (node (node (lf 12013854883) (lf 7527091331768779194412) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 126457528238156) (lf 1646665) (lf 1646665)) (node (lf 893005) (lf 6493992579054663139336) (lf 893005) (lf 893005)) (node (lf 3539313) (lf 909828290939273254) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1122313) (lf 8043555121041219354652) (lf 1071978769453793374) (lf 1122313)) (node (lf 95119232770189) (lf 109956934729780) (lf 95119232770189) (lf 95119232770189)) (node (lf 14497235092) (lf 1130525561656688652) (lf 14497235092) (lf 14497235092)) (node (lf 2056429) (lf 936859782563315724) (lf 2056429) (lf 2056429))) (node (node (lf 10256632915856606773254) (lf 1008892085552283676) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503480342) (lf 1026920777310191670) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1835231) (lf 1130514568150859812) (lf 1835231) (lf 1835231)) (node (lf 3277089) (lf 7453340372176197894166) (lf 3277089) (lf 3277089))) (node (node (lf 10478164980977407000588) (lf 1117002666804314152) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7121298999747529801888) (lf 981890278997311552) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076870068535266394310) (lf 909831586588475454) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342667) (lf 828753601907441700) (lf 3342667) (lf 3342667))) (node (node (lf 88255274378863047984037892) (lf 8265006130714777223212) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119310502125705) (lf 8486511200076538052698) (lf 119310502125705) (lf 119310502125705)) (node (lf 1657385143260479536) (lf 7453277314084833198088) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3375485) (lf 999913477626380326) (lf 3375485) (lf 3375485)))) (node (node (node (lf 81000833945388945089052676) (lf 7084369465202851627036) (lf 999913479236993086) (lf 81000833945388945089052676)) (node (lf 1564849) (lf 125351037157428) (lf 1564849) (lf 1564849)) (node (lf 1549304248486510664) (lf 1130496975025029142) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3293443) (lf 7453250299084138692628) (lf 3293443) (lf 3293443))) (node (node (lf 14564139159) (lf 1008900880973791272) (lf 14564139159) (lf 14564139159)) (node (lf 16711688377) (lf 7379562422871689527354) (lf 16711688377) (lf 16711688377)) (node (lf 141302345441489) (lf 114360350367782) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391789) (lf 828753601236353050) (lf 3391789) (lf 3391789))) (node (node (lf 4228128799) (lf 1026940568519524392) (lf 4228128799) (lf 4228128799)) (node (lf 1017928978064261315) (lf 918844282260521032) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 7047258153) (lf 1130531063107223622) (lf 7047258153) (lf 7047258153)) (node (lf 3473755) (lf 972878685588357156) (lf 3473755) (lf 3473755))) (node (node (lf 127005875298467) (lf 9150503889449974857772) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979607107) (lf 136354475212896) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023635) (lf 7969849198544423469064) (lf 2023635) (lf 2023635)) (node (lf 819749693805658123) (lf 8560199070791429079082) (lf 819749693805658123) (lf 819749693805658123))))) (node (node (node (node (lf 1204357) (lf 704523) (lf 936859784979234864) (lf 1204357)) (node (lf 10994520700901422022666) (lf 126455380754476) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1062963875027697804) (lf 1130494775062216712) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16577781943) (lf 8191327221019652587528) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731785) (lf 8412580074508629049372) (lf 999913479773864006) (lf 2214731785)) (node (lf 12886352044) (lf 7527109351664846848054) (lf 12886352044) (lf 12886352044)) (node (lf 104576584825608357357961242) (lf 909811794976522266) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211535) (lf 8191048005539336503318) (lf 3211535) (lf 3211535))) (node (node (lf 50031738724379) (lf 918834384642424872) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 8265123232001670463546) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731139264549) (lf 101166881923120) (lf 57731139264549) (lf 57731139264549)) (node (lf 3473723) (lf 6493992592248802672672) (lf 3473723) (lf 3473723))) (node (node (lf 1335331) (lf 864785690750517292) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 8265123241897275113548) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076801099) (lf 936830095480487944) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457383) (lf 936842192121839654) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630683653) (lf 85767678656540) (lf 114362498351174) (lf 4630683653)) (node (lf 59926672416805) (lf 1035930175722176564) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728595) (lf 1130484879725854732) (lf 1728595) (lf 1728595)) (node (lf 1153058409375531192) (lf 8191147079233580695564) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1220629) (lf 112160655638556) (lf 1071984268622545000) (lf 1220629)) (node (lf 1387172460461588500) (lf 8265042165009354391606) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1826911) (lf 909815093914058784) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 792716002353086486) (lf 3195163) (lf 3195163))) (node (node (lf 119859250946194) (lf 105558888153128) (lf 119859250946194) (lf 119859250946194)) (node (lf 175926223028256) (lf 8486403099391829803072) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808365607) (lf 138001461477438) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342661) (lf 8191210140623480274976) (lf 3342661) (lf 3342661))) (node (node (lf 29139809902627) (lf 8486322023603420708908) (lf 29139809902627) (lf 29139809902627)) (node (lf 57730333745223) (lf 1026940568519524438) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315497005) (lf 8560027915313891016712) (lf 7315497005) (lf 7315497005)) (node (lf 3506547) (lf 1044936279760633894) (lf 3506547) (lf 3506547)))) (node (node (node (lf 79791760605864921497911300) (lf 94568469331996) (lf 972881979022803006) (lf 79791760605864921497911300)) (node (lf 103915728511117) (lf 1035937872303685684) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232775721031) (lf 1130488178797658132) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941693) (lf 8781559983183671934988) (lf 1941693) (lf 1941693))) (node (node (lf 84023517546408279781031942) (lf 9150611967044938924060) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 8412697182392592056374) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690018337) (lf 1130496976098770982) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211559) (lf 909809593067536406) (lf 3211559) (lf 3211559))) (node (node (lf 86322065875085) (lf 1008918473160097832) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933327044768) (lf 123158187999296) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870068535266164902) (lf 1130525565012131902) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408207) (lf 7453250307880231714852) (lf 3408207) (lf 3408207))) (node (node (lf 125355869642914) (lf 105564659515436) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107132035209) (lf 1026940568922259546) (lf 128107132035209) (lf 128107132035209)) (node (lf 1007735) (lf 8560081958509419560968) (lf 1007735) (lf 1007735)) (node (lf 3473789) (lf 7453277332776530870314) (lf 3473789) (lf 3473789)))) (node (node (node (lf 95118293049477) (lf 8264961085922410414108) (lf 114362497417284) (lf 95118293049477)) (node (lf 1958059) (lf 1026940568519524404) (lf 1958059) (lf 1958059)) (node (lf 1843417) (lf 1130512368188047382) (lf 1843417) (lf 1843417)) (node (lf 3449251) (lf 114361558532116) (lf 3449251) (lf 3449251))) (node (node (lf 12416360585) (lf 1116987273641295912) (lf 12416360585) (lf 12416360585)) (node (lf 34638576050203) (lf 7527172404258653405242) (lf 34638576050203) (lf 34638576050203)) (node (lf 1013431976446263456) (lf 1130531060959739942) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178801) (lf 828759098794573850) (lf 3178801) (lf 3178801))) (node (node (lf 6375596059) (lf 1026943867054456872) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 13422477384) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121032777) (lf 1130525565817438282) (lf 8121032777) (lf 8121032777)) (node (lf 3211615) (lf 7453340379872779288612) (lf 3211615) (lf 3211615))) (node (node (lf 22542605918217) (lf 1026915279752052780) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 1117018059967381604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056371) (lf 114358336651272) (lf 2056371) (lf 2056371)) (node (lf 105557411659783) (lf 891813893100847152) (lf 105557411659783) (lf 105557411659783))))) (node (node (node (node (lf 1597587) (lf 125351439925259) (lf 8781560002974881234992) (lf 1597587)) (node (lf 11611234467) (lf 837769590141796404) (lf 11611234467) (lf 11611234467)) (node (lf 6375989323) (lf 1130507969201946632) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264583272) (lf 7453160222693544607756) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1543675923) (lf 7527172387765978988572) (lf 8781650087062056714310) (lf 1543675923)) (node (lf 3557187603) (lf 8486340043499488362550) (lf 3557187603) (lf 3557187603)) (node (lf 122610245001371) (lf 1130522264061280282) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 936836693489877014) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 1035927976698888232) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732417495893935570974) (lf 1008908578226700346) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 107598678076773038304280612) (lf 1130512369932877872) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277119) (lf 7453232291282698944544) (lf 3277119) (lf 3277119))) (node (node (lf 2886000675) (lf 981879282806980652) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 1008918473831350348) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288176133265261609002) (lf 7453160220494521352200) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3457387) (lf 7453277330577507614758) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074084997) (lf 1035913683047612444) (lf 999910180299456586) (lf 11074084997)) (node (lf 11068532859376786292772) (lf 918839882200645684) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1794259) (lf 1130493675819008012) (lf 1794259) (lf 1794259)) (node (lf 1007675) (lf 114361558466572) (lf 1007675) (lf 1007675))) (node (node (lf 1243008891726479364) (lf 10469687324) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 30239992635415) (lf 918834385313693750) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690001951) (lf 1130525562998865952) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375389) (lf 8560081966206000955414) (lf 3375389) (lf 3375389))) (node (node (lf 15944730714125) (lf 105560230330408) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389089) (lf 8265060184905422045248) (lf 106115691389089) (lf 106115691389089)) (node (lf 108203214782563847118798918) (lf 13960151163) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260743) (lf 936859783905493024) (lf 3260743) (lf 3260743))) (node (node (lf 24741763391493) (lf 7084387488397454164012) (lf 24741763391493) (lf 24741763391493)) (node (lf 48933166948361) (lf 123152416637014) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 936839991085285384) (lf 1957999) (lf 1957999)) (node (lf 3408249) (lf 909818389160558630) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13422895236) (lf 900805692213329948) (lf 7969885257028256448574) (lf 13422895236)) (node (lf 6936768500368374268044) (lf 1008918473160097844) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 103367511432038939215151174) (lf 1130500273425743892) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248821441) (lf 7453160227091591118868) (lf 17248821441) (lf 17248821441))) (node (node (lf 10134659209) (lf 10469851164) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651925158) (lf 1008906379203444790) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457348640) (lf 138001058676774) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3408169) (lf 8781559988681230073878) (lf 3408169) (lf 3408169))) (node (node (lf 103914386137229) (lf 1117004865827602472) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033730115) (lf 126456722931776) (lf 5033730115) (lf 5033730115)) (node (lf 57731273498665) (lf 16846028868) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490135) (lf 7453277329477995986980) (lf 3490135) (lf 3490135))) (node (node (lf 1368103) (lf 8265042159511796252716) (lf 1368103) (lf 1368103)) (node (lf 1044953874296258696) (lf 126458467762266) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1007699) (lf 909828288926007304) (lf 1007699) (lf 1007699)) (node (lf 918820090991050763) (lf 1044936280029069354) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 94568470126724) (lf 7379535384781250838556) (lf 1044946171204288580) (lf 94568470126724)) (node (lf 1450033) (lf 1026943867054456884) (lf 1450033) (lf 1450033)) (node (lf 136904298930377) (lf 1130525562327777302) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178761) (lf 7453376399873705295892) (lf 3178761) (lf 3178761))) (node (node (lf 14563942537) (lf 105557411659816) (lf 14563942537) (lf 14563942537)) (node (lf 11585104749883086422042) (lf 109963645616186) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859683) (lf 1130507971483648042) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 999900282681540634) (lf 3375413) (lf 3375413))) (node (node (lf 1318945) (lf 1035953265466703912) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 1008916274808094792) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835916005) (lf 138003609157726) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440993) (lf 7453376408669798318116) (lf 3440993) (lf 3440993))) (node (node (lf 57727112241161) (lf 8265123224305089069100) (lf 57727112241161) (lf 57727112241161)) (node (lf 14631403723) (lf 136354877866086) (lf 14631403723) (lf 14631403723)) (node (lf 1126035161941164210) (lf 936857583271591944) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 100062672109579) (lf 999900284157935664) (lf 100062672109579) (lf 100062672109579)))))) (node (node (node (node (node (lf 155659) (lf 105560230330379) (lf 909823886718697520) (lf 155659)) (node (lf 10920940892388331929636) (lf 1008900881645305900) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 51132458639373) (lf 138003608412254) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121147479) (lf 7969903241739952013320) (lf 8121147479) (lf 8121147479))) (node (node (lf 139275) (lf 9150422815860589019164) (lf 1044953867785797700) (lf 139275)) (node (lf 3288702993) (lf 125351439925300) (lf 3288702993) (lf 3288702993)) (node (lf 52233044189259) (lf 1130494776270176282) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326217) (lf 8560199058696801173524) (lf 3326217) (lf 3326217))) (node (node (lf 972878685320429716) (lf 123151745187880) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953559227) (lf 9150503897146556252218) (lf 12953559227) (lf 12953559227)) (node (lf 6913024067) (lf 1130514568553513002) (lf 6913024067) (lf 6913024067)) (node (lf 3359031) (lf 7453376403172240179226) (lf 3359031) (lf 3359031))) (node (node (lf 10625756950164884652048) (lf 1117019159478976552) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 47833655337027) (lf 126457259802696) (lf 47833655337027) (lf 47833655337027)) (node (lf 136355080093924) (lf 1071984262515638376) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391845) (lf 1044949473765949476) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409359877) (lf 16643981323) (lf 909831590682116158) (lf 1409359877)) (node (lf 1417261) (lf 981884780365135924) (lf 1417261) (lf 1417261)) (node (lf 12322920488879339946054) (lf 1130514566271811592) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 141303956185273) (lf 936838891842076684) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10134659219) (lf 900805694495195164) (lf 8191327257303536304202) (lf 10134659219)) (node (lf 12282388643) (lf 7527136373262611120182) (lf 12282388643) (lf 12282388643)) (node (lf 1126020317460381850) (lf 1130496975696117792) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162391) (lf 6494001593950499291158) (lf 3162391) (lf 3162391))) (node (node (lf 120407060603027) (lf 918836583665713192) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575611) (lf 1035930175990972474) (lf 12953575611) (lf 12953575611)) (node (lf 127558718603428) (lf 138002669371440) (lf 127558718603428) (lf 127558718603428)) (node (lf 3440961) (lf 936845490254118944) (lf 3440961) (lf 3440961))) (node (node (lf 11476967587) (lf 11543150636) (lf 11476967587) (lf 11476967587)) (node (lf 126457260597442) (lf 125358016593996) (lf 126457260597442) (lf 126457260597442)) (node (lf 7315742797) (lf 936836692550352904) (lf 7315742797) (lf 7315742797)) (node (lf 3441009) (lf 855785095410728998) (lf 3441009) (lf 3441009)))) (node (node (node (lf 188423) (lf 6715389547731715719196) (lf 127557308973160) (lf 188423)) (node (lf 103915728511147) (lf 1116998268757737524) (lf 103915728511147) (lf 103915728511147)) (node (lf 14564352149) (lf 1130512367516958732) (lf 14564352149) (lf 14564352149)) (node (lf 893021) (lf 1071933684510654476) (lf 893021) (lf 893021))) (node (node (lf 10537312389) (lf 119857237147676) (lf 10537312389) (lf 10537312389)) (node (lf 11437512784544503578662) (lf 9150503894947532996662) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15034212570) (lf 792723702625468452) (lf 15034212570) (lf 15034212570)) (node (lf 3178785) (lf 114361558548502) (lf 3178785) (lf 3178785))) (node (node (lf 51129237020685) (lf 1026930672914726952) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115288670369) (lf 12885606464) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805324288199) (lf 138001460527166) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195211) (lf 8560289137286418513952) (lf 3195211) (lf 3195211))) (node (node (lf 29140078338053) (lf 102266124582956) (lf 29140078338053) (lf 29140078338053)) (node (lf 128107132035271) (lf 868438) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976881) (lf 828759097586614280) (lf 7449976881) (lf 7449976881)) (node (lf 3539321) (lf 8560199068592405823526) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1155085) (lf 1026906483658752028) (lf 8560199081786545356862) (lf 1155085)) (node (lf 8707709976289488437388) (lf 13690830900) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426882121) (lf 1130491477466808342) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227907) (lf 6494001592850987663380) (lf 3227907) (lf 3227907))) (node (node (lf 14563942551) (lf 900814488306286632) (lf 14563942551) (lf 14563942551)) (node (lf 12953526455) (lf 126456051843126) (lf 12953526455) (lf 12953526455)) (node (lf 141302345490641) (lf 909818392448942118) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260715) (lf 7453205266386399789082) (lf 3260715) (lf 3260715))) (node (node (lf 846764701413179532) (lf 7114244136) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15235342531) (lf 8265060189303468556360) (lf 15235342531) (lf 15235342531)) (node (lf 57731273269289) (lf 138002669551686) (lf 57731273269289) (lf 57731273269289)) (node (lf 3359067) (lf 855785095276511268) (lf 3359067) (lf 3359067))) (node (node (lf 10847144912192706764806) (lf 8265060173910305767468) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 50032947060803) (lf 126458870415456) (lf 50032947060803) (lf 50032947060803)) (node (lf 111830139851395718072385586) (lf 855758700554993672) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 327687) (lf 936859784576581674) (lf 327687) (lf 327687))))) (node (node (node (node (lf 548883) (lf 13690830859) (lf 7969885249331675054128) (lf 548883)) (node (lf 1400875) (lf 1026915280154820652) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 1130488177992351752) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986667575) (lf 972891877848842248) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 864776896133988380) (lf 8560199086184591867974) (lf 1140957193)) (node (lf 4362477585) (lf 868404) (lf 4362477585) (lf 4362477585)) (node (lf 52232909840411) (lf 1130507970409906202) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 5903651740395191353366) (lf 3260685) (lf 3260685))) (node (node (lf 1269787) (lf 426024) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 1026922976333447226) (lf 12953559197) (lf 12953559197)) (node (lf 15504007363) (lf 1130525563669954602) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 8781559990880253329434) (lf 3359035) (lf 3359035))) (node (node (lf 123708011454621) (lf 16643981352) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687899719) (lf 1008918473160179788) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030211084363) (lf 8190984947447971807240) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359079) (lf 8781695104366632828964) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483134469) (lf 837755296490520604) (lf 13960151108) (lf 2483134469)) (node (lf 24741897609229) (lf 981886979388424244) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027423944) (lf 1130525561388253192) (lf 14027423944) (lf 14027423944)) (node (lf 1153058410315186360) (lf 8191102043237306908684) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10403111059) (lf 8265060165114212745244) (lf 1044953874765250648) (lf 10403111059)) (node (lf 1387172460461703204) (lf 105565330604086) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510321741) (lf 137999447261216) (lf 6510321741) (lf 6510321741)) (node (lf 3293463) (lf 7453250300183650320406) (lf 3293463) (lf 3293463))) (node (node (lf 119857237680274) (lf 1116994970222805032) (lf 119857237680274) (lf 119857237680274)) (node (lf 1581121) (lf 7527172407557188288576) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 1130531061630828592) (lf 61029942616135) (lf 61029942616135)) (node (lf 3547567) (lf 1044936279357980704) (lf 3547567) (lf 3547567))) (node (node (lf 15235080355) (lf 819749695953223724) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964805) (lf 1117004865827848268) (lf 48933166964805) (lf 48933166964805)) (node (lf 892973) (lf 828752500516749320) (lf 892973) (lf 892973)) (node (lf 3359091) (lf 114361558679590) (lf 3359091) (lf 3359091)))) (node (node (node (lf 40134926016521) (lf 8264916049926136627228) (lf 1071984267011932264) (lf 40134926016521)) (node (lf 103915728511141) (lf 981894675969933364) (lf 103915728511141) (lf 103915728511141)) (node (lf 1720468) (lf 1071933684980760588) (lf 1720468) (lf 1720468)) (node (lf 2056381) (lf 7969903243938975268876) (lf 2056381) (lf 2056381))) (node (node (lf 10256777031044682629126) (lf 9150593952646429409308) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717107957927) (lf 100062672371766) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827034) (lf 1044925281758674980) (lf 1827034) (lf 1827034)) (node (lf 3293473) (lf 936853186164539414) (lf 3293473) (lf 3293473))) (node (node (lf 10478164982626875768844) (lf 13422362664) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 9445602264933595545776) (lf 119859653066816) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870068535266394278) (lf 1130514569895690302) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391821) (lf 7453232293481722200100) (lf 3391821) (lf 3391821))) (node (node (lf 125905692565667) (lf 8412580083304722071596) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595147913) (lf 1008926170412744794) (lf 128106595147913) (lf 128106595147913)) (node (lf 202317522370608) (lf 936845488643506184) (lf 202317522370608) (lf 202317522370608)) (node (lf 3391869) (lf 1044949473900167206) (lf 3391869) (lf 3391869)))) (node (node (node (lf 81000834017446539126980612) (lf 7379517370382741323804) (lf 8191327250706466537534) (lf 81000834017446539126980612)) (node (lf 1958065) (lf 136347495612468) (lf 1958065) (lf 1958065)) (node (lf 1549304248956297288) (lf 1130500273559961622) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3318163) (lf 7453277320681902964756) (lf 3318163) (lf 3318163))) (node (node (lf 10805747849) (lf 1026915279751708712) (lf 10805747849) (lf 10805747849)) (node (lf 136352328261814) (lf 8043645209526441345082) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709622460577) (lf 138002669289510) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440941) (lf 7453232287984164061210) (lf 3440941) (lf 3440941))) (node (node (lf 6375612447) (lf 119853881704488) (lf 6375612447) (lf 6375612447)) (node (lf 42336097181763) (lf 112163608428616) (lf 42336097181763) (lf 42336097181763)) (node (lf 66527500738633) (lf 1130534361642156102) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490139) (lf 999900283352629284) (lf 3490139) (lf 3490139))) (node (node (lf 15503646887) (lf 112161729380396) (lf 15503646887) (lf 15503646887)) (node (lf 99739700883462732043010058) (lf 1035953265735155812) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023603) (lf 8191210127429340741640) (lf 2023603) (lf 2023603)) (node (lf 1026915279751708683) (lf 8781559999676346351658) (lf 1026915279751708683) (lf 1026915279751708683))))) (node (node (node (node (lf 1335429) (lf 14630469639) (lf 7969903263730184568880) (lf 1335429)) (node (lf 10994736873683535806474) (lf 1116987273641803820) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 129756131049612) (lf 1130496974085505032) (lf 129756131049612) (lf 129756131049612)) (node (lf 136356019617974) (lf 8560262102494514708488) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 3288473609) (lf 864776897476165660) (lf 1044949476047650886) (lf 3288473609)) (node (lf 1466419) (lf 8043618185729653817398) (lf 1466419) (lf 1466419)) (node (lf 104576584816600607743361050) (lf 909811795379175450) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244303) (lf 828750302432985110) (lf 3244303) (lf 3244303))) (node (node (lf 32437673615379) (lf 100061329932328) (lf 32437673615379) (lf 32437673615379)) (node (lf 35738356244511) (lf 8486484160886587736122) (lf 35738356244511) (lf 35738356244511)) (node (lf 55531981545509) (lf 138001058758704) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522875) (lf 7453223284083444187168) (lf 3522875) (lf 3522875))) (node (node (lf 2617548835) (lf 900814488306352172) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 981896876067078220) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030076801067) (lf 6493929528659879837704) (lf 61030076801067) (lf 61030076801067)) (node (lf 3359083) (lf 828759099599880230) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630814725) (lf 981870486713860124) (lf 1044943977549987910) (lf 4630814725)) (node (lf 59926672416781) (lf 1116994970222805044) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107619411) (lf 1130485979237498892) (lf 6107619411) (lf 6107619411)) (node (lf 2056315) (lf 8560081960708442816524) (lf 2056315) (lf 2056315))) (node (node (lf 29139004465171) (lf 981870486714236956) (lf 8560289168072744091736) (lf 29139004465171)) (node (lf 1499191) (lf 8486403093894271664182) (lf 1499191) (lf 1499191)) (node (lf 53332690034775) (lf 1130514567882424352) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 7305703369191469744150) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 981890277923356712) (lf 1286173) (lf 1286173)) (node (lf 1441187619047604256) (lf 109964048269376) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 65428391780423) (lf 111063023394890) (lf 65428391780423) (lf 65428391780423)) (node (lf 3162439) (lf 909815090625675296) (lf 3162439) (lf 3162439))) (node (node (lf 29140078338083) (lf 819749697295401004) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166964745) (lf 119853881704534) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676941) (lf 6494001586253917896712) (lf 15906676941) (lf 15906676941)) (node (lf 3539315) (lf 1071957877524906022) (lf 3539315) (lf 3539315)))) (node (node (node (lf 9740205152082650513412) (lf 819740897712701468) (lf 999903577189679166) (lf 9740205152082650513412)) (node (lf 130304007577741) (lf 13422362676) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775720983) (lf 1130491477332590612) (lf 52232775720983) (lf 52232775720983)) (node (lf 140754267504828) (lf 8781623033578455236620) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 12282159251) (lf 125354795368476) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 981884781439172662) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555800609) (lf 1130500274633703462) (lf 53332555800609) (lf 53332555800609)) (node (lf 3227943) (lf 936859783234404374) (lf 3227943) (lf 3227943))) (node (node (lf 103914386186381) (lf 1026932871938015272) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602263833815416992) (lf 1026926275271098432) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870067985174806694) (lf 1130531062570352702) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457359) (lf 828759099465662500) (lf 3457359) (lf 3457359))) (node (node (lf 1026915284114751620) (lf 7527172396562072010796) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906121) (lf 9150612001129799385178) (lf 128107668906121) (lf 128107668906121)) (node (lf 974947) (lf 8781442887394336833544) (lf 974947) (lf 974947)) (node (lf 3506557) (lf 8560081977201117233194) (lf 3506557) (lf 3506557)))) (node (node (node (lf 112710479093893) (lf 8412535038512355262492) (lf 972886377069330500) (lf 112710479093893)) (node (lf 1564839) (lf 119853881704500) (lf 1564839) (lf 1564839)) (node (lf 16711885001) (lf 909809595953266710) (lf 16711885001) (lf 16711885001)) (node (lf 3482023) (lf 7453340371076686266388) (lf 3482023) (lf 3482023))) (node (node (lf 14563844233) (lf 11543085096) (lf 14563844233) (lf 14563844233)) (node (lf 32439015923739) (lf 8043681238323460374586) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564909216) (lf 1130534359494672422) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3211569) (lf 7453277323980437848090) (lf 3211569) (lf 3211569))) (node (node (lf 4228112407) (lf 123152416636968) (lf 4228112407) (lf 4228112407)) (node (lf 42336097181701) (lf 8265123239698251857992) (lf 42336097181701) (lf 42336097181701)) (node (lf 8121032745) (lf 1130531063375659082) (lf 8121032745) (lf 8121032745)) (node (lf 3277151) (lf 909817289648930852) (lf 3277151) (lf 3277151))) (node (node (lf 57727112241189) (lf 94565114232876) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410282221763) (lf 15301689444) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859795) (lf 972852292208853000) (lf 1859795) (lf 1859795)) (node (lf 105557411659787) (lf 909828291610361904) (lf 105557411659787) (lf 105557411659787))))) (node (node (node (node (lf 1597603) (lf 15301640203) (lf 999913478297468976) (lf 1597603)) (node (lf 12550774955) (lf 864791188308672564) (lf 12550774955) (lf 12550774955)) (node (lf 7449731147) (lf 137997836648456) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264583256) (lf 7453178237092054122508) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1812111379) (lf 900805693153017884) (lf 8781695123058330501190) (lf 1812111379)) (node (lf 3959873587) (lf 837769593363054646) (lf 3959873587) (lf 3959873587)) (node (lf 120410684874907) (lf 1130525562596212762) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 8191075027137100775446) (lf 3178773) (lf 3178773))) (node (node (lf 85232590831888008332066826) (lf 100062672109608) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1432179870104240158) (lf 123157785346106) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 107598678076773038304034852) (lf 909823889604427824) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3309887) (lf 936839992695898144) (lf 3309887) (lf 3309887))) (node (node (lf 3422871587) (lf 1008900880973856812) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768159698950) (lf 9150593979034708475980) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 109412288167125515646877738) (lf 936831194992132104) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539307) (lf 936845490656772134) (lf 3539307) (lf 3539307)))) (node (node (node (lf 10000375941) (lf 85769020833820) (lf 1044946176573243466) (lf 10000375941)) (node (lf 11068532859376786292748) (lf 105558888153140) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1728707) (lf 1130494775330652172) (lf 1728707) (lf 1728707)) (node (lf 2056411) (lf 1044936278015803404) (lf 2056411) (lf 2056411))) (node (node (lf 1220755) (lf 8265123215508996046876) (lf 1220755) (lf 1220755)) (node (lf 34638307581975) (lf 8043699250522946633782) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909938767) (lf 1130534359092019232) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391773) (lf 8781442895090918227990) (lf 3391773) (lf 3391773))) (node (node (lf 51129237069845) (lf 1116998268757737512) (lf 51129237069845) (lf 51129237069845)) (node (lf 141300197744825) (lf 918839884214009920) (lf 141300197744825) (lf 141300197744825)) (node (lf 108203214782563847118798886) (lf 16846028984) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293511) (lf 7969903254934091546656) (lf 3293511) (lf 3293511))) (node (node (lf 55528357437477) (lf 7527109346167288709164) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259970569) (lf 15033172054) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960551) (lf 8191102041038283653128) (lf 7449960551) (lf 7449960551)) (node (lf 3424633) (lf 7453376409769309945894) (lf 3424633) (lf 3424633)))) (node (node (node (lf 106507) (lf 918820090991247388) (lf 8191246185913173721150) (lf 106507)) (node (lf 8707709976289488486564) (lf 1026932871938015284) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 103367511405016791359471638) (lf 1130507970007253012) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141303889002688) (lf 7453178241490100633620) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12416376981) (lf 136349911810076) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651925142) (lf 123157516910646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401323098144) (lf 1130507971215212582) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3457321) (lf 972891878788366358) (lf 3457321) (lf 3457321))) (node (node (lf 720662262378037388) (lf 13690830888) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5570601027) (lf 12885770304) (lf 5570601027) (lf 5570601027)) (node (lf 8121032807) (lf 118755510911044) (lf 8121032807) (lf 8121032807)) (node (lf 3178841) (lf 936845490522554404) (lf 3178841) (lf 3178841))) (node (node (lf 56628540153895) (lf 8486403088396713525292) (lf 56628540153895) (lf 56628540153895)) (node (lf 8560262142083443769480) (lf 14630600794) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1007667) (lf 114361558433800) (lf 1007667) (lf 1007667)) (node (lf 10469212171) (lf 7453340383171314171946) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 112160656171140) (lf 7527109337371195686940) (lf 118761215164484) (lf 112160656171140)) (node (lf 35737416605737) (lf 123152416636980) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101272265) (lf 1130531059885998102) (lf 15101272265) (lf 15101272265)) (node (lf 3211529) (lf 936857584076898324) (lf 3211529) (lf 3211529))) (node (node (lf 14564139169) (lf 109955995041832) (lf 14564139169) (lf 14564139169)) (node (lf 9224227824150620029098) (lf 918836584336949306) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6913040483) (lf 138000118349866) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 7453340374375221149722) (lf 3391797) (lf 3391797))) (node (node (lf 35736342732817) (lf 125351439925288) (lf 35736342732817) (lf 35736342732817)) (node (lf 11953940559313576148996) (lf 123158724870216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608659657) (lf 127557308473448) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490145) (lf 8191246171619522560036) (lf 3490145) (lf 3490145))) (node (node (lf 26940786647049) (lf 8486484153190006341676) (lf 26940786647049) (lf 26940786647049)) (node (lf 119860459299010) (lf 16643981418) (lf 119860459299010) (lf 119860459299010)) (node (lf 991349) (lf 7969885227341442498568) (lf 991349) (lf 991349)) (node (lf 864793387331960839) (lf 1044936280431722544) (lf 864793387331960839) (lf 864793387331960839)))))))
set_option maxRecDepth 524288 in
private def p36973 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45646a051b1833a078a8b2c63f22c946be327864b0c8217d42f482e106ae0cb28d6c63f099d46ae8c88ca8a35318fc20f8423234f348c8848d1ca34b44246b551a39926442464c51a180a20004066519f807a43ca37bc7cb0ded46763dc86aaa3371aac8ccc7b90d2d1bee33786faa32f05c40ba8c7ca31b00141cd517b80c2018c6445179812e30aa8b7c04103a5458e0ac914a838b1f2435341c18386269a0dec1bd038a07044d05153808e00a404a914d80a24516046914d0cf944fe3d086b8a27319041098930a26b00e402e83d70891044e089826d1a65044e08991450c9e193413e827304bd360e0248641011a453c34b832f0cd20cb436b82b703c11c3615b832c822709dc8a99135026e45f4651918d228a0934689863f1a8a044c65f833d22b2320407f817122c644e46c14113a31a45141288d33227e30cc04b824d1a2633dc0ce804922a644d409b917d1946010403f8063044e1904386832d065e0a4437a8d810cc6103433086e11ac635e410a802b06ba044c0095169a2de1b4a89fd135026e45f489f8ca2a2a744d409b917d194646348a282511a6609dc67b81f9186644fe6a280fb01ea32fc09c8c62a26b46348a282511a6645e46199169227e07e489a8cf6a27f46348a98cbf2322328c8b482b722f230cc0229145049a344c8bd86630d4e1b4c8aa8cf705b2320489f919582e203328bdd169231a45141288d3322f230cc04b804522a632fc2fa85e90cfa01448bd802718c603c48c9c27705c146460a9917ca2d3454c65f864122d20cb28bdc04501b601440138c62a2f3454c65f80fb1a89455e2bf81d8a2a746348a282511a6618fc8ab809904ee33dc0249179186645ec15b8d4505a604046408d83227e033435386630d8e061c26884d522a545ee13b8cf7009246348a282511a6602648ab824d1a26018c320863f065a0cbc0c286c70cc61a4c0469149226d45e68c6914504ee33dc1288d330c821c34196832f22f51c368c6914504a234cc0fc824d1a26067415b91790e19463e3e486d2a31b45141369188a3171f2c35a51898c9e193413982628e6f1f2439b51878f961a528a2d1451a8946163638186a30702648c0c185011a45fe8a686c6a2fb190431f8130a2eb198c33e8050a28b45141398d130c9e190413b826d19ee34cc114822b19a63144020807d026e45d4196832f067a32fc8bd8c3303a603d400d913b02c145ee0fc809922ae01240c286cb0cd21a04028802b1ac545d61398d13228a09b4699822919a608ac628804100fa09dc67b819d056e0b4c8ba8c80a2f301240f086d30cc619f404b915722f2000402851758082074c00d913b194605c4051917522f203d46195179809207e406681e122ef1ab43d086d8a2eb328c05181710092193c631816101f630cc01381f9012e45ce066805122e31a9c8b7c7c90cf945b63e586a0a2d7100c1f75169867a35128b3c7db0f5d459620683fca2c7458c89fc09b014644fa8b1c0470c820cb415b827701aa33dc357819d03c2458633786daa2bf03ec61947998fa21e628aec6db011a19bc34d515b8c8218fc8a841d583aa005c0ed51598c820b4c19e832ca2af190431f816902d6328c8a88c80a2ab06740f0515389963612386c70d190145460578134a29f0a4404686f5229b1f24349514b807e01f28a4c63f084210748a3cd6f221235e28a2c27704da33dc69988f703f230cc6a287a9820244f233bc6770f51450e3268522a283006400f81d2a27f44ec65147cd8f9a192289ec5f3089144ee320863f026944e622b9137899e361289ac2d11a891c361698d448e130bac318467b88d215d43be46798cf21c32339c2fb0e1e1c4433d86730dfa1eec38482af0c3a07dc163511da23a1c3a0d7c1ad035e17f2899c477226316043165117a22e1c3a897c7bd0dff1f4437f512d887a112233ac7bf0cea44ae3938332a253182c1c7845ca24310f422544dd8c92137489087cea24f184c32d82e90c61449687c8020a247118422547238cf61c8a383c7db0e0d44863e8877aa23f05f40618160a23b1f6c37e511b856243ee32490fb0e01187e2ff861e8f671ecc2f347678ece1f6c35e51198fb61d9a88bc7db0f751d6e3ed875aa22b1f0438051138b6e1042888c4730cb218b2887c37b00261cc43e486608efb186c26c87bf0f821df2886c1a9034e440a885c30104e6440a884c36308012eae2ad85691755441e32c8634a20b1f2437a43058c820c2418251038c820c12880c30d0cad43fe39e85478f421ab22a0c5410a8e17f287ec6490f1243ee3e087d2a1f306a40d585fca1ef18b430883aaa1eb184431947738f921dca879c3d500b943c62748432a1df190459550ed89e2195a273c4e70cad43ae613848f185d43a627484caa1cf0f241d150e5879210ca871c64906661f3c3e88724a1c30c4432b50df861e195a86ec49321b719243b390d98fb61f3286bc5ff0c3a147486ac7bd0f0f1f443c350d38c7612ac2da90d1847a433e32486f10f561f52866c5f3219716ec32b50c98c7612ac1f48496a18f196417590c5890218c2861c0b3025d43062ff86090c3d42fe21f8441004142f62d782850ba542ee31e829f062a0be25a1c4a90c7612dc21b849296632cc4232846716652cc6598846916852ace85d8ab308d22b2a85dc46508ce2ad285cc2850b5e08f230dc5ff0c35) (ReplayFast.packedGroup 6 0x48ba168c63706260b4488e81ff03ea09b466b521ba2b6486c08147118fa21c42923c6a70f9248f634f80bca467011404a816b030a033464ed19d0d9531563d086e68ce719cc62a8c9d01e2323264ec67318aa327491e8c0e993b2634098867318aa48cc6418c8b040a07e46468ca1190e0b9c07c80df05a231946478c9d06622d1291ec0f5191948d63259246a46748d49199235026217d42f4923d246a19cc9258c54a46b09b43398c55026217d42f4826b05ba037c91a525d80d6496e37487790d21327664e863f0c96115c22c8c9f192613242a484fb24230f1c1d4467382620adc4c680b5191a0b9c92d80e501f603fc6328c0f193a011c0138673191e48d40bb92110d4e1f2433e925d04d6322a92ec09700a60ef4648467385a209b4339525ba4b6322c32780b502c2237461a924d190a49741358131191a0b9c4c68c87246a07d40748c0ea4bb48ec92dc0b50be6112c6418131191a0b9c4c68101181e07e464382d1191e0cc45af524d84a2475a91dc26d191548de0c884fa98ff1efc3934673990e07e46454131a49a04c431f8bdf0be6112c23a8beb09922f1c25b8c9e82632634339924d247604c45744c038dd2004c3bc866c8263456c098864b0c9e48c491b831302fa0d4c89d801504d631ac0ef8bfb248a31a454781f5038607dc6068bf718fe15fc02e41318c96193c9189237062605f41a98351057e0b0c135817d0c9e18fc320813102ce2f7c2f886370c9a300c1768a8f248a2ffc66081bb038628645fb807b0a4a2ec42ac84ab0b5a496630e92578c921ef43e887cea4ab1c0c929c7ab0dbd48ee3399231246e0c4c327864b15d248ec1a98c8322b6319c15f826b194948ee3399231246e18fc320923f249a48ec6465251802a00e4927c1670265493631f8641243e19cc91892370626193c325924d069e03c41a9524d8ce60c4c9189237249631945748673057e09ac643524b8c9e192c06f80db06a1492623a844a8ce743bc3398ae8a48b18fc32081350262193c00d8015015249140e9524789aa115c25a84f71779491612881668cc7198c66b47698fa21da2921c57d0a4919ce14f898d0c6e490c5ff85ff0c1219cc5475243853e2a3c301898d0c6e0bec38787db0dfa490c69a827704da2a3c66e8d1703e60aba921c5f10c9a17cc54782af056206cc0e180b517ee1494315844aa4830a2c199523f831604c291ec2e705bd1efe3e087be8d371a6c0464c73991e456c639523b8be603fc22552398c060a6c1585231865e48c487751058dc2441414852378c8248da8e9c19d23a6455291bd23115e148d66438c8f0bea17a43208c6505ca0afc9188a9ea4670cec646523195d20c545af522f86661c8e391870ea45b086c37287b90dae48ae8d892298a5a1712913c29b055d48966a7841f1ab1488e32082252443006c89d521f815204d26a1c63f0c8202a40aa81329987330c47b4ccb9912166464c4cc384ee330c66e81f303f207ec6658c1b1a86467c69f50eba1d6303a8ffc421083a47fa90ec1ff1981486e054913a9987330c13d866298af06940e94c3598ae486c61a81391871486e0a0813b18a9315e62b8c83027a30ea909c10124254476301911ca433190417682eb0659485e65b816b18f5447614d911ca3cb4794632816918cd4856653816902d632248ad8c6ca42703d42255211819a028c04e8c54a41f085c906c08d230e1b8a8f4c7c90dc1330e32088f7138e07cc0fd8cc313760cb414f82ed1436269c2ff860923d1330e173828b13a930f66618c3d1881482e31f8d07221234026c1c19d1b0644e44c652098c7e0ff46238403004a01b2903c7b90dad481604b8093181147f60f981f91825330e119822b198547e636591ef8f721a028f1c63f184e44246105159809207e48f14663822609dc32092010cd247bc331915b05a64564643832d194a0cbc0b480e901be305462c804502724602331c27723de19a431f8c6b0cc605ac0bc91fd194947be03192048cd302648fc8ca48cc709dc63591ef008e044c9008641011a1a4c34b86630cd21b1c355827319aa481c652833d065a0adc0665207a3de011c320863f019a033c15b832d065e062426884c919e6116c25b8ce317be44242cc8ce8a40b09cc66a5203826e0612900c63f083e108c8ffcce92212338a8feccef21d233ca8fdc047011a466c06a51f9812e47de07d8c14a3df026c05191eea3eb18fc22d91f3899e33ca88ec2af223a0bea8f8c7db0e1d35b6298853b1ad945e604b809322f2459460451efa276321a623c63f22120ff4623840d1acd47b604c8097182147ae30191e9855e44bc30e51e781f6305a8f2c16b02e2320a61ec2291879478e0138050a3c333a429d8d64a3bf1f2c34551dd99de459461f51db8c7e321c64c853b2212324a86cc5e70c9243643d751678d261b84046811904351e1628e85e722ce1e128ecc5bf17bd475e020807ca3ab018c024819d2362474e10b86d523a31f2c3715199a3321b5a8e7c04923614736046806d23971a4c3e48688a39300e403e51c78c822ca28e2c64f01c6470e06e8160a31b193c01c803b02c91cfe20f84231ac919be36986db0cc619bc33e873f2319470633491bf8d2e02328dec08d0d261a5c33186690cfa1cec8c6d18d00a946ee046839b0d2e46e63dc873aa36f1b4c8d851b58092012c67151b3997a)) (q (ReplayFast.packedGroup 6 0x1c7494f83229aef0464247914902ea0184022827304e209a46a78ce91a46025c04686990f421c746bb8323063e0afc19892ff25b535de08c914900c205d4022848f04d2348c04b827119d207e46bc82731a9e4bcc6028489091a18dc17993010a5a14c48f092111aed4c0604686970f721b5c8ae81e703420b042e390d8a5ef025c97b52ff996e4bbe0728d3a9abb35e42f885e90c8235728e0cce91a46360e0fc8d829abb155c8f08b2882330184022863f023235748e0910904ea35ac6878d6100560ecc6be9165189a023c13782791a5633cc115819d03f2085402a922da3de1b928e0cd5d023201840228d7504de09e413d82751a5633cc6aa8d0f012e06740fc817323820fac91651c1808a4be26aec0610c7e05d4247826f04f209ec13a8d5d19fa4b546a78d190802025c1ac922919c135766ae827504f209bc24781750232018431f930122124594200835925de4c0c02285c50a5a338467192ff1a393386022842123823382981c097011e310a670c0450e761b5c1cd83b319c2346c0ce81f903c54bbe247817500c201149738cf92416335467f808f004a10840fc92eea60309d413c826f008a341c6918ce925ff07e40ce85c50a5a078c36b87b90dca1c6c10a8285063d357613c826f091e18fc6b8910924523572977c3b325de02326aec17500c233bc6938d671aba07e404b842125fb0ecc8de52fb83f2457297cd22922b94bde1368d22a5eb08ac4de52f3891e35c28e6c2291985046608c91cd04f635528e6c2f504ea343a08cd2f3023209ec96a4119a5e6123c08a811900c2011431f842104f64abc8e68d4ea5e70bd4979827525a54bce17a848f022a046403080450c7e108413a8d0725ce47361fe808f004a100c8e652f184ea342a977c69723de0152976c4ef08654bae6c2845b19014b3e31f92cea5d331348b28d7ca55f35546a88c45091e4aba973cd0f1882342c24791651a0d4b96128916e9807011401481991806086a96bccb125ae1cfa002c00500a50fb61f683f49a1b1a643d087770d2a1f2c3a38d012416329c68783ef0806130c26884d51a1634341e2842ca5c718fc32092c985ea2c6a925c63f194e4b2468784c30302492c5a752e18d3a023296fc2f525bb190495e52db98fa123c63d51479b0a123c8a352d99902107c63d52d78276311a8a3c63f228d4b5631f8d491aaa44242478d4ea5a7482c2478d0ea5a30ecc67f52cf98da343c22d8bb8a59b18fc3208b1b05ea31b4687845b09894b2e20183fca593329c09c8c5aa58f011406752c585a2332e6658ca287eb16641fa52c3862a0612960c63f091e231a95fcc9100560ecc02952bd8b322caa1f6c2f5001e004409183ed043546f602291bca5770bd457952b985860aec86c52b7a21235d295ac22d21b14ace140828512811cfe39f8d6f083635e2958c69301194abe8b28d4e937b0cc417a89bca55b45ec644819d22b9468e31f841d0842468a955cd2f0a863472954c63f083a10846a791091a914a9e62891651b0146968d28d74a54b0cc45a752a3891e2d3a950c63f1a0e123c5ee528d8a764a3294fc2c1057243628aed15d03c54a762cc8bdea5134a24046529b8f721c6c19047b18fa21ec42f352998f721aac9315297878a10ca945c63f0c824a2c18a8b1aa52b18fc5a75293808a07d40148050a5230bd418e5269812a07e48b94cd39a2649a46694d4380c6017c0328c411a0e45946854c59804a009c61f8d4318b14a3e022802b077e014a8ffc63f23fd4a361d9839aa2e701148d087790db60784006800322e5468602286850d5e46828a4c425229146668cc81e6a51718fc56c52898d324a1e3d0871ca2ff02348bf8188a50b107404652839a320afc6375281868e49fe1288294a4fb028c0b8806305ea0afc08e9263233a1ada918d23115e1461e009808d230e199293dc7790dd149a60d39268a4ef05cc0309276a4f309a466a47418e421d0293bc31d023a49d638f87790d75472e8e5808ca4e701041269271834e074a937c695011949b667c82f51a3149ae63f8338a4d319041228224a3f347e40c24c578086315a933c045011e01ac0299265a3de1a32931c0a30199497e17a8214892b12a421b84b7092948be25b8be4a437018c10a42d1951e19cc16891910c822cac90d915b026248bc50c864f0bea17a431b864d223a0c4c172827104d6098a917d13b002a006c8c8915b0bea17a4113922303a630f4664826d04d60b9290dc673131a06cc16891910e1e2a3c0dd8a188e1f193c380c64d0dbf099c134826485a304c4339804d24360bac173915b131a19045958b5f151e2ffc301829b05a21b7c15882af016a07fc10181050672118439686210e5e1f1a36fc2d10c6e26340988673009a486c3208b2b05ce2d7c54782eb17fe0a6c301915b0c9e193438286fd0e021cbc3ed87c10f8e1c3c39382fd0672083c13e820504fe188450c846104c6350c08242d18c6e26340988673009a486c3208b2b05ce2d7c54782eb17fe48bc8ad85f50bd20b4417281dd0536180c2f8864d0662497c15787030f561b7c10385590ae2148c5fb525f8c6e26340988673009a486c3208b2b151e0bac5ff915b0bea17a416882e50536193c32681b3040606ec50c925f0fb61c3c17e820f24c309ac12f525f8c061bf43dd82b10c4202d42308104a45f0a6c88e82fb03fe) (q (ReplayFast.packedGroup 6 0x1c431f864104ea49b2974c2f5057e2a5a8d3c63f234d198e0fc8662a5af0674965c5970b894ae61c185e90be2155c31f8cd7236634ca95bc06119aa07e491491dca55f18fc320926da4da2c6a955cd2b08b631ba953c74107314a7e9718d18800b09ac002528d86c20fd28e0c63f0c822c6a8dec45b019d46660b981751aa9001613680049ad346640464005800a01c431f826f1ab2356c6a491091a9e09a48e04d5b9ab2337c297c63f0be217a41c191bc800b01c431f8005099e14ba678c63f099601c4087864f0e7e359c1fe916521d2138421481631ab64b5c6b483bd114114be31f826f22923614211841f256e4762002d1ad00e218fc320800516360bd493c400582e60184022826f011a1a643d087770d2a1f2c3a386930f9219f4038863f0c8214bc964838319e20014134920a99e309a4687400582e601c426184d104d2342c00283ad08650016268807100c200141f78403086114d609d92c08a5f01c431f85f10bd2155c8ec91b30a6913162628bdd08aa0e3c2978cf116f60f4467a453580e218fc32092c90a6948263e58746a3b318fc2f885e91ade155c8ec8bdca3bb011404686930f9219f402a800322b9470694e8cfc800b011400251bd8aae46ce29d8bdca33709a467e519784f635626b0c08d2336033a038d1ad00e1346e31f8d5121d232b267fc63f080133860fc898899a718fc65490e91a4d311e1348d0a980f09a46894c0586622bc22cbc0450a5a45740fc81fd255504660b980610231165631f84cb07fa0f8c189810f0c9e192c9058cff08460ecc6898d0b22ca43a42148c4102c609bc6538353027633e4198888a8b23000c028453989c2132a29ac6930f9219f4689827119ee4a4c66942f3857e45ca15cc41b04ea341a08cc0a3057e47ea038c63f023201c415c91091ad616442ca82f31aaa14d48cb8169236514d66c2853908460184022819d04da14ec29a915c85e71654030817305e5165604792e885e7361431f91091ad6108c022808d0d261f2434482f31a5635f48b28c0118990bce31f910905e636146b58423008a023434987c90cfa1a5c3dc873b04d636146b58423008a33cc29d80050735164608c80711b0a18fc15c91091ad6108c0308d0f04e233cc29d859504e635540b985908b2b01c4687809704d234aa2c8c27119e60bcc31f91091ad609a48de853583f234aa179c63f221235ac1d98d60857304640388d851aea0ae404b8d2b04da355413482f2857304640388d851aea0ae46aa82731a1e166429a853984ee33ca29ac07104da34ac0fc898c857304640388d85057209c4179d2df1a1d0b0610d800d02390ae608c80711b0a107c0308173008a023434a87cb0dc633cc15c8d0f0b320bd40ce821a857301c467981191b0a107c0308173008a023434c87a10e3a122c2488c070c6e09a469581f90b8e0bcc19190ef05820ae42ca90d885e7171c030817305e64c0429c853521b101c608c859100e2165c6028c47011e09dc9574c4780e204642c88597180a45240ba8061008a18fc04686930f921a2462382771a3230049574c4784d6165a602c17500c20bd41358c050c7e10041ac801f04d6083c8849149008a193c3268641011a1a5c34c87b90f421cec38e8323063e311c8b28263138e346c67082851a39346e15b852d03e13386022839b050a0ecc68d4c478c82349c1458930980308ac9658d768b2f01c42c881190b2e311c04b808f255e09b46004c478232164403885971ab218fc2008359221245240ba8061008a023434b87b90e76311c136920919c214ec3314c478232356402292d519be4a346a345978c7e17a488485f10aae45240ba8061008a190417a8597011a023c62392a7165214ec8ee45978bd217c42ab81750c82470434c87a10e3a17a42f885570b2e33da331c66319b948266a48ce31b0634722cbc64116520c8c0ef893080e301c42cb827104ee33f22cbc11900e235648a4817500c2165c139826925aa337c68c853b012e07e497e8d469ab3044c6ac40718b2204648a4817500c20114327863f0c9a0ff42008403003e00641ac807104e209ac9698cff19f200ac1d9809725ce0234033869304c61f24344873100de0df461e851303ad01c62c8863f0802007c320859704d208940388c05812e300698191651a4d01c611381190bd218fc2c891090be2155c1fe8489091a45240ba8061008a190404686930f9219f46b18c0522ca47040308045011a1a4c3e486890c7e0ff42018637022a0bcc0389209187e3004621853b03f24c02602c64d0c82106403d929f1809358e0228cf71ade34cc6b181f900560ecc02a45978232344c2cb808f25cd4a7e08a91c1965616fc5944d77804a01ba602c8dd0b7e236a2cbc119229201840ba8045011a1a4c3e486890bd218fc2c891090be2155c32092d319aa14ec594811525ce0094965806c8b23123c08c914902ea01846bb8d070b22353c13b826d25ee47022c8c48f1aee341c08c8d79180a1224246914902ea018402286370c820bd459585910b2e4a7c1358d23012e023434c87a10e3a0c8c18f8331196e34ec95c80e525b54a7e08c848f1af235dc68382f5229205d4030804519d248440468095196e4a7c15f92ef25b54a7e18985f50bd2190455182e501ca0b72908c48f19d2190417a8b2b0b2e16446028489091a05d431b86990f42) (ReplayFast.packedGroup 6 0x314c62ecc6b23ea033a629c63f0c8204d4054809b22b601140ce8013004e317462981f9057e45528cbc63f0c8204d40548cf918b6456466a4d11800a326413c83f3000a322c31f84cf000a321c0fc82751912067420d8065012e011403892f887e70014168863f0c8209bc1f98c8f1ab204d400e8d110b3245ae2008d4e9a23466c1f9c26b000a18fc32083f31a224424697c4011926007409a4d1187e609bc31f8d2f099e09a431f8641026a026c8ad800505a201140388c39188e482c6748c7b033a0afc06686ad0f421b642df81e8988f18fc32081350136456c00282d1008a019420f859919aa31b415f80cd0d5a1e8434c808d012a023c6539191188130e600280710c7e190409a809b22b601146898d8519a6018c8a486ad0f421a64623808c87e718fc26785e904de17c41c18557000a011431f80711a220f8c200801d06b244ec6488ca323b60ecc211839b10421cec3dc8697011a023c1f99165187134462f4826f0be20e0c2ab800505a217d439f8d2f22b60b9413484f300c6358c2cc91e11aea344463d4d638c7e190409a809b22b600140388c8125d633dc15f91fb188f02540478c469a5f09a468bc0052589344622d8bc489e717a42f883830aae27fc2794cd3808a32046258cf6998305dc6408c7b18a316646364c4b857e0332623ccbf232231424ffcd130a763352279ccd518da0afc57343f3800a02540478cb91896464464d43ed8e6e19f2038c17702f631f48ad8c9e800b18fc0388005012e0fb41f993031a4e459497b827b022609dc4ff8cd71a3a09cc67c859912de013c0fe8cd316f10fce13683ed800a025c03884f3253e09ac2798071000a025c04783ed07e618fc6238c451ab2337c8b28d4f0b322f6c4b784f307da35640388005012e023c1f98c4522ca353c2cc863f009e07f45bc83c71aad2f6e66f8d590c7e17c42f485571a9214ec5ed47ad8f5a1cbc3968338988f33042794c0781ca0b92279c071000a025c1f683f30c7e13cc67c827119ae4ae468e8973000a025c038863f009e07f46698b7a89e709ac002927907da301c038809707e618fc29791d904d225cc00280710c7e013c0fe8b7b078e34421f9c63f0c82349c6a892c9188d0fb6002809700e218fc32083ed04de0fcc68c82f504f2335c2798d1d1256001404b80710c7e190402781fd15ee334e1e38d2e89e709bc002809707e6346417a8005012e02546548cd300e218fc3208d1701ca4aac58543ed800a025c6938d511982311a15cc47f09e50016038800507da0ae48b5811304ee0fd46b19200a2d709ec15c47479a46107469542b980e218fc32082b925921d1a678c33115dd1d1e1f68747229218fc9128d591aaa44242118cf08e8f09e41f6863f0e8e4aa4600c4cf1aa91d1e8d687470c8218fc03882b905ea49b467981f912551d1e1f6926d23fe07e415c82f50c8201c431f892a89874a2c94a42b987da001403882b922920fd426184c50846107c8d685948cc70cc494a45958c7e4692262c64f0c7e192c6ac8d131b0a09c48748cf706a632fc0fc8331126d130e1f691490c7e36046be8423083e33c48848d7087eb46a469942b987da09d467e82b9241610748d68d0e8573108415c85951a1d0fce13a8cf887db001403883ed07e60fd413b86630c7e25ca1fac27b07e70fb40388061008a18fc94e808d0d2a1f2c35a86e30e8e13142618c0125c635646a491091a9e16641fa83f3001e0044201811f042e04dc113822b01063112600c4c3098a4a74030804507da023434a87cb0e8e1a4c3e4868900e218fc8b58d511ab24a346a79165180231128b5c4c31983190431f80712591130e26283ed098609c46898d0b19f63304680916b0b9234428b5c3c719df15241d44cc1898609c46858cfd253a01840228005011a1a643d0877700e2193c31f864b19824a2c94a835321d203949664cc184e218fc16a84cf259d131613c84c3898a4a7403080451982023434c87a10eee01c48b58cf719c646b467784c319e545ae1f680711ac718fc0fc8972898b01c4660916b0bd217c41c18557253a0184022808d0d321e843bb863f1ac633dc8d684c519e5358e660929d0bd217c41c1855700e218fc8d9800507060184022808d0d261f2433e8d62a2d717a42f883830aae18fc67791b31b01330694e800500c2465c8b58cc125ae337a660c061008a023434a87cb0dc61ad41f6800500e20bd40918121001a04dc10a8227045608a49658cc0a2d74bc494e919707da09d49058cd5256e0eb40308045011a1a543e58747000a01c42e28597085e00448b5529d82e605a468d9198a32f465c1f6807100c2011404686950f961ad4371929d19be0bd40918121001a04dc10a8227045608a4660cc3f23ae330294ec6970f721b5c02281f92455465e1f6827519fa05cc96892b6962f100c21743ed800a01c431f8d2707da465c69989ff234e09cc94e8cf893ff09dc66b8d330c9e18fc2f885e90c9a19041c1853b0aae2f6c58b92af041e16641098d2313fe459413152af84e633e28cbc3ed062616f48cb43ed800a349c0388061008a34640b9926d1a66023434a86990f961e8435a86e30e8e1ddc9578d1d234e4bbc13883ed19f14bbe68c8d3302e601c48d68d2b0987130c268863f17be17c42f484330b7e0f1c2a78bdca55f00149368071257209c4957526d800a)))) (q (q (ReplayFast.packedGroup 6 0x190460a8c0d183a43ac9744009801209bc26283f301c6002413784c50cde46b41c183f30c7e16546a78cad25aa35642cc8d510792471403888c3027631122cad1ad070613148bd867325be33a465b8595009245249718d7124220f24046807101223122339d1ad0706451c971466f87e6038c2f485f10aae0fcc32786410cde353c66f8d491ab2356c29d8599164e04548e188d88cdf0bd46ae852f8c7e133c17a8641257a0b446c244c5999619ca1f9c0050c7e190460e8c2718660bd42cc8b19235a43aa168c2f5091e47020f3c005185500260028c1701c6341c1378d13083e33540248005182e32248bd864f0c7e17c42f48ca7001202340488c411a1600e403883d50792153c6b692a11a1e132c21491c300fd01c601c805c801318fc26786990f421ddc34a87cb0d6a344c20f8cd51a1e123c925811f0a5e003c6864005801209dc31f864103ce1314004800500e209cc644407180e200146458c8703f218fc0f3910907c6002416885f10bd219bc089855723b644e4478918922ca326a0f3c00904e618fc32083f3026a005400d915b00e2002400282d10cde044c3a381e72322462466181d31879165e3d086a483cf079c00282d1242a166490b41e78012165c13b81e68b2f1b6c00441e78b2e18fc32084c50b2e01c431f9109001200140228c871926322c0fc81e70226108c29d82732559165e00482770b2d1cee0c583568b2f00242cb86db8db609b48cd46db812e0024002923a8b2f165c004800505a219bc2e081128cdf09ec0044597801209cc2cb806300ca341a2cbc00505a201c400483f304e609ec3a38113008a023434987c90cfa465c2cc8d8319d10fce004827304f6345a038c26d0013001431f86410012323c09a801d22d6001400482d100e2337c1388cfd0b3209e46ac4071800a0024639807102f205ac68d8d5480e30fcc0048d19000a323c31f8641026a02a462f919b22b219f43e4869300ca0114046841d180100261f980050c7e01c4004827104f2469431f9109000a1904697863f0c82165c2628005008a18fc6458c6522f6328c04b8423011a1a5c3dc873b19fe0d6464883b30732116c2678c9e8b2f0014022915b191645ec65180970846023434987c90cfa4afa004c63f000a46941f9863f00e244241f180050012469c6498ce3012e456c0fc86da80130fcc038863f0c820024262c13507eb0074200400983ce0f8c00280451946322c64391db0846025c0fc8c9107664774337800903c5079e31f9109000a011413a8cff003a44ec6488c8b1926321c644802b0766025c0fc80550cfa1f24369922a80e30014168807103ce09c468b915b198201c40f382711a2e18fc3208135015200741f9919b0b2e01141fa8d6518c2341c0138063098a02348a48811899e35d2262c0450d261f2433e84c487eb01c40f382711a2e18fc3208135015200741f9919b000a0b443a38597008a01941fa808d083a107c89b43f5800a0b4413880450d261f2433e83f50b32340462d8027098b014c1d683a287eb1a4c3e4867d008a318c6b7802700a2014c10283ad1b1215241d341e7800a18fc8d283f300e2165c408919b22b6079c8d991a683cf01c41f9881122b617d42f482e5000a0b4461c820f03ce0fd420e841f07d613146c041e7a446089c032863f0c8204d404d917d026e466c8ad8045011a1a4c34b87c90f721a2433e86ab19a6311c0f38c5900d630fc028824d2439079e0328045011a1a5c3dc86d70d261f243448227000a0b440fc914f0b7e4a2c8ae81e707d2000c0cb82bf00de31a41268c36988f01146378c4b19ad30e662391ad187120460028ca3191632646438065083e46a404b8045011a1a4c3e4867d03f2025c002804500a200ac648459780e20fcc00282d10b2e09c468b915b233633048d6881098a70cc40c248119a2e18fc32081350136456c1c1873f000a0b44022881100ca023434b87b90d563144629859925d6033a629c045237a343a628cc51190120460228d0718f635d4031845b1ac11d1e6918cf90b3234ca2cbd1ab0c7e133c03883f30b2e456c8cd863f0c8204d404d83830e7e0114408808d0d2e1ee43558c5d00e20fcc2cb915b102218fc3208135013617d42f482e523360e0c39f874718a6488c1138c74902317a41c185f10aae01946bc8c7b1aea478422d881098eb07e41c185e90be2155c0228d63229e14ec8e383151ad1314e691928318de4aac03291fa8e8f165c8ad919b07061cfc0228c5309e630e46918063033a478497d4597870617a42f88557000a328c643853b000a3384645407184f246ac31f84cf07e63444038919b0c7e190409a8275003a01142cb8cd719aa338c62c8cf300c60eac8ff8543011a33d4349820522e9165e1f98d1100e2456c8cd863f0c8204d413a801d0e8e07e48ec86db0756165c1798c7a8db70bcc63a4597833a018c022852d0b2e46c420e86db18fa1de415f91a08e8f0fcc6918d1d00ca1d1c1d551d985e631b23a3ccf90e8e06742cb4071800a18fc64c8c87099e001413a8c89033a0194645809700e2327c8d192ca9a2309e4688915b23560fcc8cd827518a6348c8d9cce918f607e417951ab800a46a631f91a5899e01c28cdc095012e46ac9814c5386c2106c032863f0c8204d404d915b008a023434986950d2e1f243e587b90cfa199435586d7232e) (ReplayFast.packedGroup 6 0x193c32682630c8234cc65f8c3d1379075e0d281d695e7192c327835304e233e46898ca706622bcc1e48071194e193c0b18c0518812bce1388cf9194e0cc45798d0f0132107c0b9917b0c7e34040258bdb0119198e33184c895e718fc95146db883e3602168c2150a6a192c3278353153a09c45778d0b05ea2214138864b0c9e0d4c168863f00ba1b6c31f847f09910b4668582d105ea34ac65e833110212bbe13c8214910b18fc3268641007600e48c68c35082e220444283e910fd2a761388005183209e4593453584d60852112d20d043508561128215191a001407d8c0e844b46b40048215191e321c6458c83013205b464f91a3000a303c64d8535153a131465182250b92328254ec0490b8a09d429692ac8a6b001460781f303f632148cf8ca0842b085429a8d350d4b001407d8c1c8a6b08540048d4f00c232b40b48535244a2a7469a8d19195a026466f8049011a1a543e586e31ab2001460e8d510d4a089467e46a5800a3074327819d0b32085c113822b188a1a948e44a9d9ab23464478c5c91aad0896327864d0c820f548cf805d002e00e413382248a6b337c8d685348ce700f402e4535995a05a4325864f06a601846aa841d091e354413a8d190132012404686970f721b5c67e853500920a2c915453599fa001460e8d190092193c31f864d0c822bbc5a682131396453c12f81fb233e355a10ac63f0a6a08548748d3f0a6a18fc10a90e90ce51ffe87481e68eef190417a88f08923124424590d88ce703ec0f342158a6a08540028672842b085429a8009000a1ddc61c8c2e8eef17d42f4848f153a301c261471d800a305c87592e2842b14d400480050c9e192c1a7821501f6309a10ac64b0012193c1a785350ffe001410a91f715e630fc19780490e3a03ec00290eb0c7e25cc93991fc8e3b107c61f817300c203ec902808d0d321e8438e8321056e03943bb4c3f800a03ec60c4af3800a457a408c63f0c822bbc578848f0b32361229ac64b0c9e00241a987ff0c7e14d46748d23196e01241988099102232dc0b980610c7e19048a4808d169e2bcc34981150f9230ee36381848a6b002462191ad0a69198e26881888a6b192c327800906a61ffc29a8c4b1876198c61f8cf29877192c32783530bea17a461d8cbc8cc700e4325864f06a6198c325864f06a630fc1988c4d07e6311a626c5f10bd2155c6b5853b16b9198e6c2848f0cc5312e002863f182243ac95245358c96193c1a981630a6a312c32781630a6a32f424792c1153a03d461a4c4b866230fc6028c4c988f192c3278353187e35f229ac005182214d46174c438c96193c1a980050c7e306461f84cf1a5530fe2fa85e91875301609d889a964f00143208c33182e30442cc82f5180919ce3398c268fff09d410a43f38792017210ac009000a085461383f30ce703ec69d43f39a0e0bd4691864f0c960d4c65b83310c822bca10ac009042a19cc3ff83f3164e18fc874848f187303ec6a04c378c9e192c07d834e87e718fc8748009000a0fcc87580e515391ffe31f90e91a1e123c54e800523cd19ce004817300c2193c31f864b0c820d4c3398cd519ae329417a833101321ffc5788aef07d6123c0468cf317b71a4c26587c909a21b1c0c446738c7e133c33949c18d320232339c0490c96193c004835302e601843208bdb138230dc17a8c3f1872123c65e833101322bc41f5808d0d321e8438e92910ce603a46a04c398c96193c1a985f50bd230e261fc5f50bd234ac61dc48f18732a7460084c2986f019c325864f06a633e465392e70cc5300607482e49383193c326864104c6058c60082f5186e27042478cbd25ea31324e0c63f0c822bbc4e08331045630ea61bc63f0c8232a46218d2b0276123c4404c018c7e33e46208ca71a1e04ec198848f11212f6e002863f0c82305c60c8c1121d60bd4678421583ce08545ed80fb19b92f6e10a8cd505ea002466b864f0c7e192c3208353194a0cc4577848f23e5085600481e7042a46b46be848f164f03ec54ec64f0bea17a432582dd069e130a10ac00903ce18fc54e84cf009205cc0308d0b05ea06745ed86950f961ad43718215044e472459381370242047405192da97b7349c65c8d7d01324a12593c64f2386472254ec64b0c9e00241a9863f0c9a10540b184cf0c9e1934131863f0c96190427c8d0b05ea35f4247888116022c5457789c100d2060461d49ff81f634d2478c59924612366024927c8eef001431f8c15181a43ac15f8ad88a6b14d460446db89f61322352c0f502c1002613480088cdf16fc5744595879e0172297d1cb00dd0026004826f253a1312004c0050c7e002413784c50b2a14bc3378c1d1a9e35642cc8d3501f6133c0028c1d070618fc96a8d510792017401d8039231a30d4461466f8bea17a4172864105ea19bc6748c7b057e2a8a337c2f50bea17a4172863f0c8219bc3528b1918a2166415f8cf68d4b19bc31f84cf0ce7123c96d82bf19e519be17a863f0c822a5c54f848f0b3244da297c59504de13142978d4f1ab216645ed848f235a3552297c5e904de17c42ab8595098a17d400482e50c820bd42978ce918f635e48f082bf153914be2ca826f0a5e13122cac26f098a17d42f4800905ca18fc67e8cd518da0afc2ca8383099e18fc9698ad88b2b17c42f48d010aae27fc57343f38bea17a417280050c7e)) (q (ReplayFast.packedGroup 6 0x1a2e15f868b1d251a96352806f00c205cc36d8f9d1f2636ec7558e2d05ea0114115821925321b9236dc17300c2012436d8dcd1faa3ae471982f5033a028c047802504361b9437187b90f96199c36b8695002607a4046873f86b20e4c38fc52d0756402a36dc17300c21b6c38ec2f5033a086c387c6e30f961c6419146db82e61a5e7578dc503f21a5a359c4bf011901be7dc90031dfe3f7c6f58ecd1c820124030819d03f2025c05180250456085c37286e90f721de433386810d22004c02a806f06de414a352ceef1b463bdc70f8ef3009207e402f822b23a51a76349821a8d3313942664697812e45ca349cc550d711a2e0308049057e3ae46ce8eaf1c3a07e404b82f5033a009410d86e50f721a0402846698ef21c7a29ac04902e64a448aa84f38dae1ee438d43eb9fee07e46ee435589860faa1a6c3550ca60d32261c3cd1f590fae2528ad6879b0afc76242d18e421d3210ac26d03ad076e3e486b283af0b4469d81d705a234d20ebc1d722b60b4408785f50bd20b7c09881db04e209e410a41db83ae043c2fa85e922b60b4416f81310c96076c327834f079a464432686a5082e1c721e6c2d11a6a075c0ed82d111e20fac08785f50bd2456c16f81310c96193c1a7877722761ffc8ad85f10bd2006c05481f1020e09e402e83d707990fae0eb87ff05a2456c31f864d0c8204d4054810700ba0f4c20842d183b6075c00282d101f6309c60e806522fa054409b919122b6001431f8c19181a48146048c0b008e05dc01683eb00d61a2c3e58695011a30ac20e90e9185d0fae00282270456488c60b42d1800a0b441f58c1d0202354c0eb810f18e632b40ed8d190132353c0328005183a1ffc0b580471aa201741e483ad0a6a351c6a4808d06ba1164953869c87d7076c0eb800507d6309c6918cb701ea026419881011ae6456c63d8c61013a011c65b921722fa04dc0c286cb0f721aac0678457235a35d21f5c1db05a2075c1f5810103ae076c1f584c302ee011c3ff863f0c8204d404d805d075a14d42798669019e1ab43d086990e7a1a4c1e48caf19620d741cc46699976115c8d68cbc8a6b09e436d83c90e7d13ce0eb917d026e130c0bb804700ca13cc04c8331230113ce0ed82711a5209e43a39235235a34aa261c06503b6192c327835303ae456c6338c6f0662130c29a827925b1130e138880504f231421f5d15b000a30648f68c0d182205dc198800522b6303402380650c7e45f409b81850d9a1e8434c808d083a133c61742d1800a0b443d48c1c85a300142f982d12426309a168c1d703b6456c2fa85e905ca192c32783530986043c09883eb09e604043ff805d05a20f5431682ee85a3456c16880650a6a05dc349915b05a218fc320917d026a04dc04d86688d2701940468d27013232e2334c1770d261a5c3e487b90d8e1aac06682bf19ae32943348c528a6b456c6338c6f02da0264198808d0d261f243638185026e45f2279c4c3021e04c41f5806522b60b44002863f0c82305460c91ed181a304415f81770662023434986970f921ee436386ab082a302c05492030265105604e80cc83b709ac13481d703b6456c2fa85e905ca001429a863f0c8204d400a801b22fa4644087813122b617c42f4864d102223c402e818b0d4a09bc20a83d50792148c20b854f09e6076454e870f199a35e462491e1045e26d220ac64d082a26f238ec71d09851a963528c7091e3001460d481181f600146138c170b3209bc61941db83ae076c6a78269021e456c2fa85e905ca04c467e859904de35623bbc7770985085667d85991a89076e13481d722b617d42f482e5042a1ffc02e826f021e04c432785f10c9617cc0ed8351102206c447883c907a6041c1b68885815200823ffc03b0ffd204631f8641243e22120edc2150bd2192c07a810113fe1ffc02e83d50c5a076c17747ff8c9e18fc320925089e713cc68041db842a0cbc2f885f513fe076c0d880f522b60b4408781310be6204401c805d07920db4010809b0ffe33a463d82bf15dd1ffe1688c510ffe2bbe0bb80cd25361aaa408c64f1021076e10a80f50be2193401e919f0a46076a54ec4c318a20fa43ff8ac883b7193c31f864103b2076c00d8251249d27fe08788f1026126f66b884c318a20fa46c08ac90b320afc66a48f19ae2342c2cc8d80910b193c14a82511023059c8be47ff857e33542cc8cf68eef0fa463886a515911c761f48ac88d4b0afc66e44c58386435a168c047009231aa10ac10f02620014613826f186616641348c1683af085413881d704f213120ebc2d11a6a0b4435281d68a6b27fc60e42d185a2075c10a85f50bd21c7429a80fb01c60b7c13c87771a8914d60eb871d0a6a30da1e6c3cd0a991c760eb821504e218fc3ff871c8eef1ddc69d42d1842a075c0028271182e03ec67d41d7842a09c4002864f0c9a14d40eb8c1d1a9e346467e82791ab21664168881100ba00ec01e8039231a097c61e8c3510a520466ac8d19000a30741ea88f085a335440ebc64b0c9e14d41a9821504e219040eb8d23196e341c19892ba83af085429a864b0c9e0d4c54e8aef05a22bcc17a888503ae2a7417a888504e2193c31f85f10c9a01741ea8523102226f412f8081085213224dec1a503b1204617a881121de1d1c2cc8331197d075e32782710c9a098c17a85f100ba0f5429181d725ba) (q (ReplayFast.packedGroup 6 0x30fe06d8063187e397c7778da31c3e067411582170d031b943dc8681187930fe03180db02e60bd43bc819d04361b943dc80e5187d31366c9813d1b191de60318e2d1cd608ac04f813d04321a4c08e4747811a1d1c374cef71f3a3f54030817305ea067410d86e90ef21aec7fb80e51e4a311c06f8e6e988f018404f813902391d1e579808d0e8e3bcc7c98dc502e6310c7908331188e312e73680df1fb1311e04b813923f24562621c0e51fb130de38186f18f561bc23a3caf3011a30dc62186d71b463b9c3708e5f0dc7037c77c46d7833a018c0b982f50dae086c37187cb0e32311c06f87471e55311e17a81730e8e3982621cdbb1dde3c7404b817305ea0cc46218e6b01be3eb2370c33102da025c0ce806322b219f434087c90f721b843658217030a089c114813723ae3baa36bc063033a0bd410d86e50f721b5c34086670092027c34e81391b4a025c0fc80272362004c02a852d06b20e241d68c45874a3cea621c13918830b040c24c3780c62bcc0468c37033a039406d8c3f0f721b9410d82f51df130fe3408ddd1ce630f604b91589873103c8764c37811a30d60728fac95e7023435a8af3185703a47ec4c1b8b76097a579c0e315e5302e049822b02763012603cc07027604e470d4c079c4204f47304c0580c60bd410d86e90ef21a4434e800100d52bce5798bdb81d23be2579c19d15e61a7404f8b2781d203747394af381d20374577cf2b027239ca4dec09906620a4234ec06302e60bd434e811c8d6b03a47d642c180c61b3436487a10f961b9c35a82c08def1bdc371471ba4ba0862355c65d05770c34865408d85761c6c7dc90031dfe3f7c7668061033a1ea47988099011a3904115813b042e1ba43bc869100d600b473b869581ea409a046d02700723bfc3d48f31033a028c0b8806100921a5410b86e50f721aac04681fb00ba419c08083cf019e418c22c9058811b026404646958072089c11491c91eea19cc07a81610caa0c3c17781d303aa14342c18522811b0674024821723aa1b94371852d0f721f2c3558695019e02341cb905907520f2483047a981f6409a38dc71b1dee3e747ea89bd1d711c6e34b87a90e363bcc7578e3101261ddc790833102762a760b9868b193a061238dc063033a1c6c7498e1d02e60bd4049822b04361ba43bc86910d763b1407d8e9b027601ac000811c8e3706740318177057e26f470f822b042e1c6c37249ff8d6626f60ce89b580c60bd410d88118dca1ffe3dc86ab0d151ea67c98eef1d5638b4031817305ea028c11582190dd21de435d811d027604f478e80ef1cd51a9e7e083c91f7d1a5e14186971de61a9c75746f58b761042353c17300721a2c35387c90d8e1bd43bb8f2101320cc40c281372392089c14881fb00ba3fb41ea8fe68eef03ec7ec46978d2e3a4c359877701323b9a3bbc2bf02ee06743598ee706621ddc38dc7b90e363be23bbc0630d961b940c28217026e089c8e4471b80921aac20a86d381ea397a359c0fb1df11a5e0ce8063009205cc17a821b0dca1b8c3dc87cb0d561b5c36487190d2e026435982bf22aa0a2494846b39d8a03ec74d469782e61a2c76280fb1d360cc40c2813901ea3972345c17300920afc93142839f263bbc755806305ea05cc34580991f823c7407e8fc30d2e026478e8eab01460bd403182190d720a0c09b927701f6130a34bc0a3008e1b9437487b90ef21aac35d80cf0246115c24290e91f891a2e755804702e63e4c17a868b026e1ae437286e30f721f2c355871924c6130c07d87471e391a2e75580a3008e05cc17a8063023a1adc35a87b90f961aac3649263098603ec6298f1c85771a2c15d8fb920063bfc7ef8deb1d9a1c6c04b819d00c207e402486970d6639dc0ce81f9009235346a5813702b23cc4369874d814605c404b80610cfa1a043e487b90d4e1b8436592c7042e061c1168b430952436a369c0970cc51ace0518097033a01840fc8049004e456433e87c90cc21b4c8b3801303c60e4e1ac83930d66416238dc097033a01840fc80490d5a04dc34bc71b042e1a5c372471b844e08a48eb8f748d67012433183ab0cfa14b43e491b68d5b028c0b880610092047c35b86978f721a04331c051091b00ac82942c381e239da15dc68b0d2e3e747c98dbb1dde3aac03182f5008a025c0b980a30b220b0c15d86ad0246047424284ad0e363c7419881391cd612347e286b30dc61f2c36486628d6700fc031821b043206540cc822703a63d3a246c0a300c63394673848d0d66086c10c81a325691c6e09b848500c61ae438d8fc5098e13a47e0471b812e011435946b980c6086c10c8199044e475c7a746b38dca1b8c3dc87cb0d561a5435980ce8d5b0bd403186b90f421b9c10d8219032a0664113916f1e9d16460b98097008a0bd403192630d4e1ab435587c90f421ee433e85910dce1c6c10c827f25211646022806323421de4374859104351a9625f928906451a5e34b84c3057e3a4c75c8d9d1d5e01840b982f5033a086c37286e30f721f2c34087190d4a3a6c3a3c331063d1a9604b80f10d491c76030813702b2047436dc09f1cb91a968ac8e5c8d2f1a5c6d18ef71d26025c0fc817722e51a5e03081730e3a05cc34b8fd48d1701bc35284c30d163e747c98dbb1dde38b403182f5012e009411582190dd21de4348806b027604f478e80f11cd5) (ReplayFast.packedGroup 6 0x1b9c943828900de1de40748f2b0d2e409a3bccc0b1bd501be141808d056e067417186630dca481c0f081f90dce4a1c8ce828905b61de4605806e8ef31de43e98c5f1d991f4e049822b180a03d460347799c42390434bc33118c9198e10b86630456387a144c08d05060a2477982e31c62310c34b471981e239b234bcfdf05b63abc07d8dc503f20adc0b980fb1b8a024c8b946718f0219c2144c28305c6023415b819d0d2e0a2470f822b042e1b9490381e103f23be407d8da28513067433186e50dce481c94381e103f20a240718dea851307e40ce8c6504fe0a240718d8d07d630140788c4c8d2f0a0c0ce82e3011a0adc34b8eff1c3e3a4c11589ff042e368c37281f9240e318234bc19d0cc61b943739207250e07840fc86970f5237aa34bc2f502e60c8a331c21b042e0bd41158e4085c70a0c04682b705c6400c77b8fd505ea067410d86e50dce467489f8ff70cc63c946238e6f18be037c75c4663856e400c77b8ff701ca3f5417a819d04361b948ce8c5f1d710b8e1718283011a0adc3318ef31fbe371434b8f2106621ecc6318c4b1d5d1a5e04b81f918861a5a371c62b0b151b86013809f0db31a8461e46b9886630e421746979fbe05cc15b91731d5d198e14182e30092023415b86970d7237ac0fc809718c2458434286628d73067415b86b903f236946d1833105ea319410d91d10e311ae60ce82b718c21b548e8821b05ea368c77386e10f66397c3718e928d2f067415b86971bd607e463086d522c247443428217044e458c61e8e768d2f0adc34b86b901ca0faa35cc19d18c21b548b091d10d0a086c10b82f5044e368c8b18c3d1cbd1a5e0ce869703f2368c6ce82f504361b948ce8c5e8d2f067463086d522c2474410d82f51b463a4c04b817723410b8e14182e30d2e400c7928ef71faa0bd40ce821b0dce44fc6238e6f01ea3fda34bc2e305061a5c6158bdb033a03740748e731e56409c09c86b5813e1a7234bc283011a0adc34b8ecd1fbe3bfc2c881f303f63dd4833919f20c1164663086d90a8e317a171c08d01f6038c16dc2db0bde0b8a141c08d056e3bbc7dc8f931f3a0bd40b982831c5a1de411582190dce4a1c63283311e3a0c760788fac85073bbc7dc81731f260bd47ce808d056e0a0c6dd85911e3a0cc418e871923a2086c0069277026e1ae22c8ceef0b2230d475542839f723e7435a82828d4b05ec352452f80be14ba3e8c04922b91f3e0318c028f9705ac8a947c980c6497a3e0c05f24cd1ee6320910a882b05ac20a47b582d64b1a3d9c16b24d11eae02f8d768f4318f488e4055808a0152028c04500a1015e022805680a701140294059808a01622cfc6390b3d167631c859c8b3718e42cd44938c76124a08ec0610239078602481e080e7017c039421780c6085a08fc061023d048e03081228737012c1cd406b80be01aa1f8c06507e10e660258398873f012c1cf439d80960e72090c0610241079602481e483d301240f441e38092078a06ac04701a9033e02380ce81a3011c06840d3808e034a066c04701990fbe03283ee80db017c03642b38c060aca158c60305610ad630182b4855f180c157421b80c6086a30ec5ff0c390be631e82f8892f18ec24b42fd8c7a0bf217dc63d05f518862ff86208433018c10c451f8c02147a28dc6010a351476300851c8f3b1f043d947938f821e4a385c7c10e151e263e087888f031f443da474f8fa21d3a376c7d10dd91afe3e886be8ccf1ee433346a38f721a8a3a2c7c9256119863e486608e5f1f243a2472d8e5e1cb238bc72f0e2d1c1639787048de71cbc37946c58e5e1b123bfc7810efd1dbe3c0876e8ebb1e043ae47538f021d4a361c7810d85109e3d584268f2f1eac3ce47958f561e523a8c7ab0ea11d0e3d587428f171eac3c547558fb61d523c7c7db0f2d1d963ed878e8e431c843b247358e421cd221dc7a108751d863d087608d9b1e8436646658f961992399c7cb0e6519263ec86488f6f1f5c32447b58f9e19223d7c7d50c911d663e986488bcf1edc2f347578f6a179a3aac7af0bcd10ee3ac843a884f1d5c21346718eaa109a009c671002519b633680128cd719ac00946678cce004a332c66500251986330801298a702540228c5298cb0bd40b9831c98c701140b4809703f2009c09c8c5298c301248aa4c5f8146011c8ca4c4782d2311a62ec603244d125631d849498b7184489943018c820c02251c63f0945129631f84a4894f18fc25344a18c7e1282181c64106050bfe32082fe842b0f8c10a4c59800a478a61fc363074530ce0028c32985f00146174c2d800a30b2613c005184d30860028c20983f001460f4c19800a306260bc005182d30560028c14982700146094c11800a3042606c005181930260028c08981f00146074c1d800a3072618c00518611b5e13d8fc908461a9a046c08d0dae3ee480186e91e623bfc38d8deb0e8e39dc06f902695e7441410b47478132027c09c802722b21a8633f87cb0d4202f238dc0e9204d1bde83083c920b11ba607290268daf023457987470dd230fc36b8eef1b46387c7798ee703f2017c115819d042e1bdc4de46d782e61c6c02486d71b8a38c4790809703f20094198813b18a53156285836c98a747e40284c0b9b4a302c6c6471b80c23e4c6dd8f1d1c5a0bd404b813b004a08ac38d4c3f987e310a628c22703a5))))) (q (q (q (ReplayFast.packedGroup 6 0x38ec739822b187a48b410b4c6f890a04dc08f46f98cae16dc0ea413f827e0234076806f0df23cac04b80df1d36028c0b8819d0092018c79b802b00a209ec33e8f43231e1d143308423239e0d6479d852d075530e632b8c7305e21a4e08e869304351f6663986568df304fc04687d31e2e0104076819d1872398209fc08d01da01bc04b813f00821d5c3ec8c6f22c6056411386f9065e00142f3903898df1f6409f8041033a39cc61cc09f187a009c33e867f23d245b410b822700fa04dc05e47d9827e010407880e5012e067402480630dc219f433f91e922da085c113807d026e09ec3ec809f004e02f23ecc1db1cba3a240b880a30e8a047c21284851d0243a4742413f8fa63da43e9819d0092018c0788261027e399409b8227013e30f4013807d0cfa198400c918f1eee473c1ad852d07563df2370c097187a01440158e788d030bc41964261827e08a43708e64827f025c0ce8c71042e1a04732408d827e024c0468e211b1a024c07d8e3a811b04fc04480ed011a369479e82611e2e1f64143c28723a91f668cf8f410a6631ba130c19d00c608a410b86e51e56467402480f501d204047308e9b1e7e027c01980cf0cce11641ac90e71e750236130808d044e458c3ec408d81da09847028089033a475410b852d0dca46740468ddc8bcf01fc61c8192811b03c46c9809f01ca03fc6ce8e07019e115c22c8e091bf643a404683aa84c303bc143806f01da179c07d9039233e098263ec40f010131d681f8531084d179e0ce82170dca46748ea852d0112012403180e301fa03ec7398ec51ed240ec04f8033019e1164333903306b20eaa09fc0ed033a01bc2f3813f1c423694115821724f61a4463a85c79c42301c2e38e60827f06740248063027e363411591d5042e14b4372927b233a1a4463d80db1b3a05c405180cf0d360e5c6fd83ab06b219b40188df298f7363462685c71b25319e3968648827f03bc18980fb01c603f471d822b033a0124031821715e61b948e8927b233a1a447398e3b027e171e016806a84c3171c81f425d84c2195412e45e78bce319c6d28c7581ea3caa633c0ef01e237722f3c0ed00de179c6338da498d3058432a81ab83a607540d58523233e1042633c19d13fe19e40ce804900c6475410b8c6724f631a2637cf3b079219ca634c69b02e23a6c0748f2a98cf170c13d8f4298c716ac3c04c2b833a08a463349ff80c60cbc579822723920c3c0b045e78bce1f663ec8ddc8eaf010412c815b00f91a9e178870c8bcf179c11391c9031619e6142893c8bcf01bc076819d042e1b948ce80fb007239cc04f85c7207e038c02e8ec501fa0f3c0b880cf2076116481945c78b92109e13d904084233a1c2998e81079239f209fc063066a34dc69c8e731d8a40ec3928729013e04fc0b880cf0f0249bc22b84590b8e109a076c06f13fe3c7410886a71b763eb404c8ce719ca0c4c0768e2d18c608ac09d802501be01ac75586890bce19e2076c6a71b7608147e38fad03fe3d3c04c8ce9008203b4113827f0eae39ac06f8eab03aa028c290807d026e05749198c038cae0adc3ebc33f0fad1d5e0b48139013e009c0c281a3986a1b2a076cfad062603b473580df1d56068c33cc0f91f85068e6738ce50bce19f4601867900a503b67a78c691f5a01140b48ce719ca018c04f8c6f1f8603b43158eab185631d40e281db23d21d1462f87b5188e047c10b860f071612fc21b82f7034611743ae875698eb009c04f923c9857009c0b480530cfa1a0c0e286cd1856061419782ee98df300c013809f0d431a840294c699f5a04dc09c8e6b01be3aac07c8fc30cf231a22f3c1c50bce317a634c04119d201f412d82591f7a195c1de833f0c4e014c177867d056e071462f4c63813238b4115813b1cd6027c0168c628cc7446425c8492842327fc78e809900de31a46dd82111c5a08ac09d802500d6198c346421184223eb254ed1ef00b11be6031829115e61be400186628e9b05a409c802718a5084604c831318de39ac01f80df1d5603e47e18a9d0e9a089c6738ce5042204dc03e4a9d82d2339c6728a9d0bce19f43a6c0510cf300ac7de45e7814607148f487b50432085c307845305ee068c16386790bcd084605181690cfa076c08f811d04221d32639c33f065931c60cc80290e1d31be04c8c6d8272027c0138c6b8d420142634c9ff1e3a1a9c037402f805e066436bc06b24b6085a353cfad013205a403180e901ea04047558e6b1f86011c051813918d23d3c33986d7237e467406784590d4d31a6114819918cf00cc10b8c350dc93196031822903322bca631c06b18971a3461ac6a3017930ae15b82d318be3aaa605c6490e5a0cd2601c3bd1f792a768d08c5f24f6151c10b8683000601424ffcfad0fb703c43ecc0ff08a11f5e31382ee8fab0b1c38386fc8fa7025c014822903321c3e10b86e50cc747bc028428381f63eb2046c443094d01be04682b7050601bc8018ef71faa0bd40b9819d0e1e086a171c0ef01e20faa144c13d0d6901be1718283051201bc7ef86631fb11de63db877f09b1198e7188f2106623bcc09d81730cc637140fc802518a5198e7188f211de6198c34bc0e91d5d198e09d809306622a72037c28905060b8c04682b7033a198c373928700de3bfc773833102da0c82037c283011a0adc0ce82e30cc61b9490381e103f2) (ReplayFast.packedGroup 6 0xd6c06785470cd503fe03081710146067402480ff00ae19f40e2918f0cc2033c8e78359072a1c7a07fc0ff202e06ae1de9006811b19b4613806f011a3e4c7798dc500c207e404b81ab1cda00fc06f8eaf02e2028c0788f210f660adc1308f55057a3fb43eb822d03aa01f4290815d0cad0af62e4827b1fdd09860248197252600a433e867f0cca07148c78359019e078c1ca852d07563f8a12dc4a7099d06ae779809f004e06ac79081390db106ae7f38ef3013e025c0308049067a03947578171187a19f40ed874504f63fbc2128feb09d243a46378192811b19b40378063187201240ce808d03e607e40fd8db11b46382c171809903560a0410b8da301be36740518041184e1b948ce8c5f056e1f5c116807d026e1642116c25b04b2195a0d5cda31b2604e404f809900c61644579408d98720674336806f0626023404c81ab192a325c6d1870b1cbe00fc06f8e930f6605ac15e838d044e08b403e81371e0600ac028867d0d0647a436680f90436061c78682fb09ae47c43e641ab8d36023461c866d184e01bc0d5826101be00fc0b48671071a089c03e8081026e057420786791daa00ac1428c528cf3300c3d9438d813206740248063042e475437291d10a5a47bc937805100b200ac1d6838d075241ca338c0df007e05a404c804900c619e4113822d00fa020409b840f0dc231e463b8ed51db64a3c33e8683231e1d1436680f9239e061c76c85330a62135c26a86708dc3037c33c803f044e01f409b8169033a028c34982f10f660adc0ae87d88cf305a404c819d0092018c10b8a9d23aa1b948e88edb0a5a47bc8ce926f01461ed402c8397075a0ea4847426182fa098402086e1044e01f40b0830f0cf11a6e61c866d0d3607e4702469b9e16023461c81ab0d3600fc02082608d371a6c11380810f42444c0ea47a18fa63e0a34dc169013206740248063042e475437291d10a5a47bc9378059071a0eb41d4908a811b30e40ce866d00de0c4c0468da31dce1f4c07880e51dd6397c74986e10082009c61e809d044e19f433f807d23d245b409b869a8e1706740138c3d0fa619f433f8eeb231e47a48b6804103c2473c10b821b0c1a089c3d0829f00fa0bec09b871301761c2c04e82c884c31f4c13081391cc91a6e10d87a1017519b601c869b0cda3e7477b8fd50092067403080fb1e4a03d47378139013e017480383c9006a171c805466d8d3600e43368ef301f63c840b480f5020203a47368fe91d5e04e404f86a700b91c3e26a8457030e327406746a787923f847f1803508b202f406781c50d3d19b634d8063187201240ce870f01f63b9c07a810101d2397c3538f0d1d26027410b816b0dca49ec8ce80cf08b23c1c1e490e70ce60d6477580330cd91c3e61c819d0092018c34d8039009a0b8c0d581fb00ba03d41ea83c91d0e41f484781390e1d31ee01a85c6987303b4777469ba02a1a6c7f349ff8e8a461234dc69b1e151a9e01c8227045201f40408c691dd51a6e031803901da0b8c024819d02fa026407a869b042e089c03e808102c21954208469b82d21b9c8e8913f0d9a31ec937468185c602640be80ed033a01bc4ff8679033a085c37286e7240e44fc73981e10d4e311a169d10d03a506ae03780ed05c606ac06f803f013205a40ce804900c603d46138d9d014603e47038e0505a61a6c8df927b233a085c067822708ae01f40408e0902ba139e20784e709990b4e16980df1b3a028c613803f033a1a04113807d010204dc0ae840f18711a068ea85c304f638320d5c09902fa067402480630356364c09c809f185636c40208591042e089c03e8161061e0b4c0ce8d93013e05a409c86810d251c360d181868b2305a437391d1227e1b34937811f030e121425c84d1027d06ae04c817d033a00e44ff80e90202321410b821b044e08a4178807d0102058432a81ab1d4a1c342c84c85813205a402480630dca1b9c8e8919d240e44fc366926f239e14b463d8c850272027c0c3811f09a2121425c8c2b0a5a09ec6468c8b098e429a646cea51dba467c2988eda9917033c22c84c719064232642ce831cba028c06784591cfa320e1e483a898f705a47408139013e061c08f84850972134426390a085a70adc16985911b391c3e01a809f0b8f0d6c05e83eb8b2e19aa171c0ed033a01bc04681f907d60b8c7108da51e5608ac049821724f61a4407a85c685c707ec0fc81f3033a0b8c3878e3b1ce608ac049813d005a1b5a387cc83042e49ec3488c7b01261c3c6c68e25233e394a63dc0fb18f5320e11580fb1b191c3e07d8e0487d707ec0fc81f307d6369478b8f41233e3cf21f5c70f03f607cc1f58f69207e467c81c470f851a03c419e81f903e6067402480fb01ca309c6d88d9d00821d5c70285e7031a309c3ab80410bce04dc6c9809f00c609ec706870f15e70a0410b470f82e21b9c8e8913f24de047c2128485027f131c704408d81da0674031806f0626023404b813f0e1e32cc65a8e210456009410b8af324f61a443d5806b0b5a12cc6054c7381e238ea387c13f011a025c076819d18e603c471d822b004a1c3a54ec097033a475410b86e50ac22a72639c13f011a03b4639819d0092018c07280ff0dc208ac70d8e1d1c9e027c0138c3d02e219f40e2918f0cc2033c8e7835908b2320629683ab1c911b860ce82170dca47bc3704c73833a)) (q (ReplayFast.packedGroup 6 0x3f041d68b16863b3bbc25f8e2d027604f478e831d1cd5139e2748192897f008c136869b1f263bbc7dc85c71dde3e4c25f8f1d1f721a6c0378dbb012a0bd40b482c1030e164433e8053075a13442198fc0897f1a6c0118f931dde1a040ac8e6b097e027c273869c8d37008c1368023026e3bbc3408f1d027239ac01f807d044e01bc6dd809502d249347a78fad00523e4c0cc804500c23ee417a87c90dca47448f7926f00a61a6c05180df1d551a6e1d68f930f9e0d641c283a31f7d1a060118fad19d20d1c7e084f183260a54278825504ae195a336c5910cfa01442e3c00100061a722c8c2f503b647a4141800d0435139e0ca819925ca3d3a141c2f502e6047210cc2550d7101be777802300de3eb47168f93097e086407a8e6a843304f404f82f502e60a2408e819503321aec7a7927b007a314410c406f80463bbc7c982831e3a3eb403784bf84da3ee2213c16918810b8e1ad839880df0bd40b4803901ea39ac04f81390d2606540cc8f4f04a2074a011c02300de3fda130c0a701b1057629683a481db061c03691df0d9101be011806f1fb10236012813b18a501be0118ef901da0674037802305c61b64018902c80df008c77c80231c760b8c076802300de02346ee816902ba07e401f809900c6012481c826100fa04dc816802b00a219f4341918f0e8a1b348e7827b030e31d482084d1084610cc1e3903284c306740318049044e109a0aec7471ce5023601c80ed00461644130808d00020b8c0be80ed004601bc06e80f7235e0e3401c8169013240ec25f82272392020409b815d09cd12fe0ce80630092109e10b91d523a249bc2e18426811b008c04680352059098601185c7071a171c01180ed05c6098411391c902ba00e404084bf02d2028c0be806f019246bc04c80f72076139e387903d09ce40e22e3c03901da008c340859183f6017481f83d5207112fe17180ed004604dc09c91c9044e0234130838d81ba3b12130c0490132018c0b4819d042e474493786e5233a028c067866707220d6481990e720710236739802380de0c4c04680231f3a3bdc7ea8d1f1a4238cc0ce82611e4a05a409d8091071a37340128211046212fc73780df1d72028c07c9007202e0ef4029867d072e135e0ed811e897f067409d821104620094048802f02d201840248d211a3e0c4c04f869305ee19e40ed86610e8a047c1ac839700a60eb434d4397812219fc34191df0d9a01b40c284ab21c50e3607a8e331dee3c9409d8091005e39bc0168f9d02d2067404f869305ee018402483130cf207140ed8745023e0e3406780e91d710e3624284bf099e4062017c22f005d09867ea8ef71c6603ec6e6826101e239ba130c19d027a027c012808f00c201240d581fd2036039475c8171186a1a340368403202a09842174211804a023c36b41ab827a027c012808f18d5008e046806f01da06ac04c80231de6387c0ce822b042e1b948f7838d1de6387c0ce86d30132050401684d68047008c1088e31004a04ec6818d0503f205a404c831318a6014433e867f0d06076c8ef916d0d9a01ac0368187046e12bc3248717072e39b406f8eaf01461ecc85d811c872f027c62380bb05f30a6c17c4211833a084401286d8842307e40b4806101321d1c70d80df1c3a028c108802b1c8908460ce804900a219f40e2918f0e8a19843da91cf06b20e5c64040238046371434b80231b8a08440f981fb1eaa3fb48cf8fe68423008c718813b1b8a05f407a81011cda057c7f482111eaa19cc051816904bb1a9c7f34211836608cc12e88288047067410881f303f61b8401185910e3219b401680f51d0243cc7434591809206740f981fb02d202642c885c7045604ec10b86e70d9a0a2c0c246e18db236342e3ce531c4a467c7264211813205f42e386e10e32084438547199b1a367401680df1b251c2e07a8e81005a19b2370c5c7033a1b646c6866d81d238722e3c19d013205f402485c70b221b84108c0f5004643cc603866d0e1608ac01691d5042219cc732470b9c3600d472245918146018404c8d8d045604ec2c882168dc303d4740802d1c9919b6114802f0066386a2e3c0a3033a01840be80490db2363407a8c070cda386c6158e250ce60f2472285c71c911b6604c813b09ad19b60ce809902fa301c72684d784561b5a0d5c0ed011a06ac7798e1f1dce06741158093042e1b948f780fb071b368c0fc802500a106ae076808d05c638c479080fb1b8a07e404981ab01ca3aba0d5c02500a219fc8b680a30e3203fe09e80bc81db3bbc0768f92811b01bc189866d184e02347ce8ef71faa3734024819d00c203fc7928169012a40541c681f503fa406c26b81ab1d72037c737809f02721a4c17b86790e8a19841ac827b203a108c80586c7878e0e8a0d5c0a3012a05a403082610356014c33e81c50e8a1984067835907220e8c80541ab80c205a40518261012a0c4c0d5901701f239bc09c869305ee19e43a2866106b21a6e1d18385201519e634f86c701760614338c2af0dfe1c94199438d812a05a426b80510cfe45b41c68eb901be39bc04f813901790e3603080a30719135e0159006871b067402480510cfa463c3a286610e7e473a15ed0f903b103fe77b80611faa067402480e501e23ae473781710146009c80a80ff03ea07f47ae901b0eae1ae4130c3c707a2402c80b900708b2) (q (ReplayFast.packedGroup 6 0x3baa08cceff05e603fe0728e92814b4994036408d811a05cc1aa86e902310236004806f011a07d40ce802301fe02948138e41004a0b0c798813b0422089c08886cb0d9247bc8ef805300da0eb4201842f20c10b0e1a382c3027a0844144c22705290296011806f001202340fa80ff033a0bd410d86e50dce49ec8f7919d227e1b34348868b05120d241c880a50506000402983ad01be38ec795806d030e100c268842d2071029606f80a51c750e4670e8e9b004a04ec0c3805300da13441d68403085a3b5a1a4cc070506000404f80531c3639841d6806d030e100c268842d1d010a26037819d05ea086c372919d0d16008c004808d03ea03fc0d580db01e23b120d5c28901ca06ac71d42899c3a0a2472e40ff800a03fc7ba9027046309440208081022e1b4c37c411786920a5207fc19d05ea086c37286e723de467489f86cd0d16045c11883910506000404f805301fe0e4c197927f075a3c5c0c384d108663e0a1c9c2f5084e061606f8f2a81ff3984732818504a203fa1c8c137249a3da478b813901be3992118c005046204dc0ad82830002027c02983ad02b21ae47404231a49a03947b4411785ea3a949268251026e1c7474d8111830a03fe1978294811b0024037819d0046023407f817306aa08c4720802500a219f433f91e922da086c088811701b602f473b423182e60d540ce848d22c639dc04f802700a219f433f91e922da086c08880bc81ff008c0378009011a067411882f704360bd4720802500a219fc34191df22da1b3407f8e7701b63cc409d806d030e100c268843120c10bde37291ef00a200ac0128e448463008c0378009011a08c48138231091a0bdc7988c6d01be39da17bc19d00c601248b18e77013e009c028867d231e1d143308393239d08c60ce82f50cda086c09b86e5249a47bc949805100563dda07fc09f01fd06ae1448e72811b06740468ecd05ea19b410d81370dca47bc94980511d4a00942c8408d8232067413e9173057e352c6a681ab1e62023472080250276014410886ad04620e5a046c11922e60afc05182f71eea023493f41ab823245cc15f902701460bdc7ba808d24fe39040d582c285ef45cc15f819d00c6012401492930cfa07148c787450cc2033c8e78359072214b41d59058811b0cbc0ce82f71d9a0bd43368535043604dc1e686e5068e47bc74d9293011a3a942c8d24d1c390bde1979173057e409c1a38f310e9a39dc0468e4105ee1236113825118e23dd217bc03f00fa04dc2468c528013008c1368008814b04ec795400980de008c0048eff1b4604fc0528e1f0d663b9c02482bf005e397c0168141082a027492340a5827e1acc7738121014a3bac77c803904a2020407a8c68814b0afc0908137014a0b060ce8049082a00cc04e86a90d5e45b48e891610176085c0dd8c60824306748e48227042e1b948ce8121027f2f6c749412180920afc20a80a59cbe00be07a8ef8801301bc0ce80630092008c004813f06aa12fc0178c23184a37ac6d282f50d3a30142c882c10436000405282310d12061c37391d100da12bc89f926f0f9a198c090402f805e09f42e38f750ce61c6c17b467989521d6217bc02f06aa067476680a30d260bdc34a8ecd01463cc41aa8e77204e00b4080867920c6071436b45c7833a0a2446c8680897f019c0ce813b180e369479882f504361b948ce868b01ba3a6a09fc19d097204fc6f5828911b2171a09fc7a9033a0a2446c813e8973019c0ce813d044a37ac62682f504361b948ce868b01b63672112c7a9033a0bd410d86e5233a1a2c09fc0e301de3972004c06f033a018c0248009044a0d5425f8deb1b4a0bd4160821b030e1b9c8e884d1227e49bc0908485097204fa25fc06f033a12fc03780230d361c6c34d86950d363b340ce86a5204d1b5e06784590ded1a9679880a306aa0404831870f20ca1a9410b822723920584369c34305291a9605186e7227e1b3408f8187090a1344263469b833a1a7446c809f0d032c9c72e80f51d890896004806f033a08946f5869d11b2027c2e3cd9d01b6364a112c00900de067411284bf9c821a7446c809f1c3a037470d4225801201bc07d822502b20c76813819d0d3a027c739422580de06741128e4105ea086c372919d0d16038c70e4225833a472411382170dca467407180fb204e1a2c762411982e605c47664009826e01bc0ce8023001204641128deb1b4a0bd409c821b1b261b948ce868b1b3a037c6ee4225833a012418e84bf044a390225fc35504de04dc031924d239200e42e3822704aa095c02e90e5042e0c0c1ea91d10a5649bc25f82f520d2108c82c44bf925a2bc458e8b21030215b47a0431d9c9a04dc0ce91c9044e085c372919d06390d560b981691e610c768308f3d0d1604e476b80dd1d0104660ce8293023239046c68225980e0bd406e821b1022387208cc137239201f46d2803f0272364a004c02304de06740318049097e064c18e84e9001237ac7068e0905ea05cc21282248013008c137819309d20024031804901c603ec16d85c71c8239547288e1d05ea130c1aa84250d4a04622e3c03900ba10a403f431d804641847028e4d063a0bd407180fb04aa0b6c2618303153d12fe14983471c7647246ee431d9c0a4724726406f804609b40378dbb1f263ee425f8e2d011e0c740128eef0b2219f4029868900da) (ReplayFast.packedGroup 6 0x1efc30f42578a02167a118c065083e1d12112c01503a5086e17a83228423010c0ec417b82f605c4108417b82f63a440bc8f0082f705dc0b9817b1d2908460ba81731da5078601680470122078420a81c50d1107860a0806a83b700ac1d9839b07da014a08cc033023106ae01c807e834702bc09641858b76105a0afc49b2185057623f84f4827f00f41eb805c81ff0f44371408d890a131a037c4e1099900be24284ce80470d9c1b285fc8013008c0378009005e02346e28095011e3c847f38e311de6341c07f8f55249a04860208111022d03fe13681f5032e3f7c07f8c431d5d03fe15f868b22ee0782046c02f001202240468f21012238c47f380ff01ea3f6207fcf211de639b404f81391fb200e4074805d1d5e04043538fe8811b1ddc017c009011201bc011802f000a0254047808d1dce3c2c70f80ff1cbe00fc8b181590222095409f85e681ff048413680fe824300141a140ff9dfe03fc15f809d18c245dc066408d801200bc047809500de008c0468e2118e604841368e408243067417a821b0dca467434581aa811b0024017809500de008c046812104da0572090c00503ea04848b1815904a23da47c1834709e105760468009005e0254037819d02ba3cc417a821b0dca467434581851d3505760ce9163044e085c372920718c2036c07884c3204d0236011826d0119048678b82311e550236004802f012a01bc0ce808701120124011808d1e62398417a809f004e086c34986e5026e47bc9038667249a0d6478b81f500ae473c1d683890a5a3112046c02f000a01bc0ce80090112008c04681f50242409c7398f6905ea027c92681370d250486090809f02ba08c47ba415d833a0bd410d86e5233a1a2c34e8137249a0394752412184623992046c009005e021c0378023011a39cc04f80270242409a08bc117027f0d2c1a286568243067402482f504361b948f792070cce015c8e78359075a0e2429683a5206502360468347000a048427880750529048608884f1022f056c876829500f610c2046c19d20c20bd410d86e5233a1a2c76b80e5207100be004806f004602346d1802f04da3bfa017c02f022e387c04886b31dcd045e72f86b31dce048409b82891dd604fc15f82c0811b008c136808c8223095c63e408d82220234037815d022e37720aec0f5204e23641c6411180de02340af8ddd016a044425f813701ba05720afc0f5022f037c0af4111844a068c6ee408d80de0674004808d0222045c10881db06390a26926825102c20c3c14a42118422027c34e8e4101223cc2108ce610122386a0edc19d010e0124074803900ba076c73b809f20c20f248298c7b20b1076e0ce88d90db61a7208bc06f011a0c74037819d011a03ec088cdeb0d6a364a046c19d03b6023417a821b0dca46743458111022e03a457741db826e12e40d1815d01c637720aec19d02ba057a0d1c0e501f6057e0ce8deb136a36720aece3b2392089c10b86e5204e1ffc76241179b2604e46d241119d3604e472e408d9cee04e47984009804609b40048fd900123bcc7ef806f011a341c011811703ea3d541188e31022205740af868b01be3aba0afc0250d52151c8ef868300da014c20183ad085e3f9a0aec13b01e23c82088cd071eaa08c47188ef302e639b404f813d02ba1a2c7578ef31a0e3d541188e311cda04f40728f2102be089c088813d013e00940d1415f804a1f0403583ad0d1e1b340c38fe709a210ca0aec025248d045e7798fdf02e60bcc757815d1c620094028867f23be0a24035806d0b6a045c028867f22da19f40ed817305e63abc13e809f02be02ec08e831504ba0842144c13d022d05767ef8ef302e60bcc757815d022d09760cb929322d207820aec17305e63abc0ae809f004e014433e81db231e04740af831503c206540cb92e51ea9057e072874d1e4105760728f210272045e06f8e6c811b008c1368023001237140378fdf022e3f64779817304fa03d40468e6d1c62027c016813d02be477c8b6918b02ba01ac03680bb023a16d4108cc5d186e08f20afc6a90d161a5a0aec02d23be45b40358119837602ea08bc0091fbe37147ec8ef301ea39b40468e31027a03d407d815f107d023607a8e6d013e05cc01c80e901f6017475781011e423fa409c825c8013008c136808d1dfe00240b681771dce03fe74980e51df10026004808d004601bc08b8eff01fe3b9c08c81f51dd6387c012819d02ba014c33e867f0d0647a439986cd042e089c088806903aa144c1c08f0282bb3be40ae8f0301f20ef4786415d9dce387c012819d1cbe0504108822702220eb436491df00da100c2178f0a81ff3bfc77c8e1f004a06741a380f101fe014c33e91e90512085a07fcef91c3e009472f80ff075a06740318049057e027406686a90d5e151c332916113820d641c281e902ba3c1a08cce1f004a067417b82f300a2086c749867d231e318418a8ef901ca3b9c62981410585045e77f811702da3b9c08c81f51dd64a0477c411982da3b9c08c867d252601447758027249a056472f4119833a463c8f48c610636086a08bceff000a04647738117068707d477582311df1045e77c82f31d26067408b83430cfa1a0c8c791e90d9a3184961821a8687014401382c381be397a08bc005026e49347758c71044e020c08b8f0b081e0a541a1865682333be408c81f52502)))) (q (q (ReplayFast.packedGroup 6 0x9d465185f10bd234e26a0c129094617ec8814d3b80c2018c1a14d398a76155c4104d37816a113a18ec7fb063a208a405c1c904811f8e05a82b48fc31efc30e431d8b420c7431c860300ca017c3d7875108150c7618e85b7101d08fe867823e863b207c2d08d370fc216ec405831d0a021e6c3c487d70fc534de2d0806300be072412086ef222a1bcc30182af0bbe19223f0c5a10fe20c74280879b0f121f5c3f04d35854a0b723ebc1c30fad34ce0be827d06ad34be3288d2b889217b43184d2988e244b2693c01b002a0762167c2cf03e1348e0d281f09a43174c38f86209a3f17ec170426184c2043268ec19d03d1346e81f904f0b323f7268cc5a30b5a16ac5d140b38ad602ca68bcb870b7e2e225c1c6150a1215324a4c55f0aee25224a3c0b3170615dc4a340b38af215d44c040038166000a689c03921e534462888020893f02cc24f813490a3127426548299052344442281c310a134460dd81bf10cd20a6414883b039220aa687c29921b134360a9807e81db00b407647d1832e1f42387c70f09bd342e24e812e9a0f05ac04c86f89a0b13b432b4d038672137c3bf872a9a0305e422d80ce8ebb0a1419c42f382ee0bca0adc15b0cad12fe23a84fa88bb181c22e875d097d1ade0a0809100d91a8e35186b681db05040764cff8bda112a625c02d0122312a67ec52319f717dc2274cf98c421c7c2e54cf78f86188267ac213217533ce38282b499e3187489782b0876b0ed41dd8df099d333a483b83c120f133a61de83bf21350ee61d983b9076e421a12ec1f504b9339e1d78df499cb380c1d78df88fa307cc3e84ce3889210f42674ce18ef62bca66fc031045614ba66bd1cd182d335610a8c2699a704a41528300980b301491c4ccd83ea3daa654cca90891332e2ec82b099831ef437f8af2834306840cf8754800f1cf48dc8547237e001c0674cbf8a02169428e4c9b9936370265ec58d0b16142429445558dfe0ad22a8c5550bd6154265dc3b3205d312e0a08c4a99730d841f74cb78f7a32d637f82ae9967070c62e4c25984a1882625cc4b00d9325e1858c9699630df4657c7330cfd318630982e918c119c614c8670995b0a2c19c41db86b6076a654c43d098d329e59082ae994b0d6c1bd4c9f86b6327a650c5f70891327e33f873306f532762c181d8871b19041c64c9b83e6375236bc3110dad325e0948160992b07e40fa8f56992314242a94c8f83f23fd238dc5f70bf606c235dc2a506120c020f1c35b075e0e6208ec8b908ca2322035c19703c5003600c801f217e1132001c49b0269000617a822b00060474000800d0e35000e35d913f24f61a3c3e4800300d53236185865699170dac2fe40b181620362143c0650b32067464582870fa1322e140821723a20a3493747678f1e1bf236cc3070db1052e3b3814a869719041a5456f8b6215ba642c65d22010f761d583dc990311dc2244c7d8bc60aca63dc5010a3515be1ba856f0a3531e62b48c790f1614742eb85e30c3a44bc1594c798e061f0c15985d90c3931de3d285d2988f14246234c758b7e14142cd4c73862216ec03d826298e311d48904aef8c062bba637cdb91f520ecc7d54c6d9f223eb42cc8fb68f4f1e243d34c6b8a12148a634c61118c3196c3174c538eb2314688a82ae989b3f7471f822b1ffd311e2bf8522988b13fc30090d898871c3c26d4c4183220d5a61ec42909f530e61f48b42986b02d46114c2b84fa08fa612c7bd0dfe48e2611c46108a1301e1588c058e0a1f1c30f4c038b72195a5edc5a30ffd2c9e28e8b218f161c0a579c29905612bc6061816487cf445462e43e587ca0f9c8c34aefa1f6317254ec7bd0dfe31724dac6090fff17fc3ff48d98a0214723ffd2570fb315dc30e47d78ada14723e9c3e909251f3e3d786770b951f063d7878b0a350e161c2859c8f6b18f43c047ab8b5a1eda3bdc7050ef51ea614d911a8f43009402992650f551e1633b87ae8ef71f1c30e45e18bae178422e42398c061bfc3c0823905691dde032841d0e891db604b8f5e8eaf16ac364474da1aa18723a3c28521c50c6e18d859c8e7f173438fc6770f850b363908686858b0b142ec82cc8e3b123c1f7471b845601ac92d921a8e3344fc347806c8e1f1dfc3db470b806a02f2350c3bd0d411be60238d608def143c374c6150bf91b9e29485b70b720212371c1990452085a370c0af01b11b6e88a87268db30c9415282fe8daf01ec0b344f989ee13e423f842e8da71b2c486856d15111b2e2bb856912111a6e0c8869a8d9313fc28e46b989fe1e1235ac65b0cad1ace054812c8d5b16ac3e646a788921a962fb85228d3b11cc890469b86ae1a5e13683508d2b180c3d746938f5e19dc2e9469185321c14157468b8952136a340c5a5063919b62d687588cc701ec330c12902c9179e21e844e8b8f1c4c88a92388b2312d425145358d861eda278c77b09b1130e09484a2897f1f1430f44b98f7a187a246c5ad081510b6286850b00410b0e25882c2884f10f425043d782520f3621e84a2873731fc19a439788c2187a1c9c0c308950e46142823e871b0c2432b438988e211221c2c7970f5d0d9e32485d50c3d0d563e6829b23e20bf21a5c3070cad0d2692b861a868b1d443b6434385360bf218ec06500c6095a18dc7bf0f350bde92b861e8587018402f82c18302052a144c4950ed6) (q (ReplayFast.packedGroup 6 0x3f5605a84509b3b36742274f179eaa0f5c19b830b0c823c5c7ea86b49fbf2b4c2558ac09e2f0f5c7aa83370dd62fb477c8adf1e0718242db8f430532148c2948559036647aa76ad0f903a51bae1fe85b71c8210041b4836b08923c0c29183d108650cde5058b551daa0f5c19b86390c0616a432487051c922b7c31c86030b521ebc37890b9041e1f3488c86490e0a0c2c1f182a50dd6440c159810f0bca125c5e9433787ae0c2c3208fd916aa3b5419b4c518c260a941858f16866f314419b80b51ac60f5c1f1879b18ea3be45f385b718d50cde2d48337222a392456f4337866e17ec2274c5186160a943758c5105fe083c85c8d630ddd31461898d6318a13f7623d8f2a98a30a1489546eb854a16a418583e3016a0cdc19582ff041e42e4375878f0b3e178c6284337850a0c2c37787272172090c107806705fe059c189817d066d3f6632f86571fab16dc77c4fc98c762f7a7e3c48321e93f160dd8e489f8715d46904fc18c12387a790c7250671053e0c08f21029d3efe2d78a169e2f0bfc1388f169f7b17ec3dc4f838b6e14a27aacf55087a3e0c224847b17fd3ee611982b49f073d541eb8f829f3b12c425788b29f072fac7c18f938b5e28627c1c43d11ba12c47b44f7d896e2f1a7bac5ad0b5e27aa7aacbeb17be3d5450c85af0c76180c1f18f749eef18245744f758f6e1dbc5a18bc69ed3113c22480b508c2301a7aec465178d3d562548bde9e9f181c70f4f4386d610026a4c36906d6113c22480b508c23d0c2d08c079a9217542ef8c069e8714a429181b30ab23cea65ad0d70f7a178c65a4bbd940e2f8c0e485690b5e1f5c05a8bbc9e8317646534bbd88a211845de8d750c0e178c86b4f3fa10242541d98e109e7b02d42308f3b9aba188279bc3130ce93cc625884a911853cae06184509e4b28642d98bf69e43180c36086c5222a19242ef82b0829312c40a44b7388ca11a45b94f1d886e124a78bc2eb1a693c360e481c311d931f688a8c7c9e17030c2274bd18c2a14442fe48cf8392070c47a48c5918a2f4425688ce918b12a425888c494e729742558a729e0f09c417f4f03883205542274f019e0221942568a729e0312a425888629a9317fc6a44ef99df212a42578b9895ab2b6c2548ad49dff17fc17b4ef9974212ac5e94ef79f5e07e46ef4ef39de62cf42558b489de712a42578b3a9ddf181c5dc4edb8bca3b6a775c4a9106d2dc62348b709dcf18143038bc4912722442548892869317fc1a44edd86260c0a665c5ff0eb24454224844f08c202d46658e1e872f1efc1cb4c7f830231fa76dd1151a6e0aca76cd0d50c353b5e05a8af29dab282c0dd897a9d9b12bc4654d499c3e1d642ec8d489d8b18145d64eb9837625d2757c46714d53aae0df89069d4b0a9419582fe9d370a646ba4b9b88f2112a3e8c0990fa122c65cd84af096222c274ac0b522413a4e7448b3d0966224a744c4af09622232743c4b310712e6e5cd84b311913a167428ba109662342742c4af096222d2741cbe5095e2e9a740ce8114ba12cc4324e81895e12c442f4e7d887a39e6021844e8d23180c3484e7785ce34d233ac6750c391d362d2874d18f5394613e8e509ce7070c33848e58392070c4724e6fa1fa31ea735c7051cd512e614c87b1097139b60df90d69cd717641574e658c06314a730c1c311ed397e14c860d0ea9397659082b49ca717e43dc4e099c124302646c641191939460be83389c9f064427b4e4d8392392614c82ae9a830c2c6a04c8b86d2322a679ccf30c9127a62d289e89c8b16a42d389988d231a443244e41860e0a94192830097472e8c2d985b113d52e8e50785b5174527a62d485a713d138ee020807e9c430a647104e338302302a718c27d04bd38b630388bc85831b14396818106120c1417f810f06260b0419b806704fa098a5d2c5a70b4a2e92712d12f0c3538860d982ae9c3f180c17b4e1d8c820a9437b4e1b86c60fea706c6390a021694705d0fd0a39382614c8cb69c0f112421f843d0801381691c82b105322a6a701d0bf089137ee06080209bf344bc3104df38c122b426f8c4b70cf537ae2ff8601151137360c084de9b8b11a42338bbc9b830c541cd4dbb997a14aa6d8c479089136963038c9289e31da42784da3821e0d0a6b8c5ab1ae1367605a82b09b270c4c1634d8d8cb2195a6c2c5ab1781360e935861e9b03181c5e142578b4a095a6bec57113191ea631e86030f5135e616f8d77815e04ba6baccb70c4135ce3de861c9ae315a46744d6f8f7a18826b6c7810eb21ef488a8ccb0c3915362be85090a9935ae0c0814e98d715f46354d698a021ada2a6c6110a9935963cd8d63a22a0ad26b0c6fd055d35762aa87bc9ab71b6c19c44c58ae2131263fc33918fe18726acc5a516a1355e15a91150ed5355600c81d884c309840854d538ad2435a6a8c38f0a79353e30d8d4d8c0e29c2660ccc121810e6e1cd90c09a9707442944d49a22a0ac26a3c5ab0c9135161458692829306040a4455187a20f142a843558c7a0d5269cc5ab17e933a692b8620994718245164c998c722a3a649c46505ed32262d585a3150d31e60c0870e81db024407647d78b5631e235bc5ab0fad0ee61dc8ce88cc70c2c33142cf835a0b3a016c02d0d6d31d62d18c748eaf156c3ab4415808e1052643c0610c7e019464c91091926018c6448271190e) (ReplayFast.packedGroup 6 0x181c262897290173f7484d8a91095218ec845880b021e3f74254863b211618043e69119092a2f22405c6010616440c50d820f0c921bcc405806715e1426e7ee83d717c141e62d29078851311941444e6d8ae239b2847c6ed0e49422e2d985a5142d421e0e482f68d131cbc3444cf78f1633da46cc8d90c413aae2d289071d5615c483c44b98c1212e2840c5690c0e435a6b8c6011ae141f6378820f047941e630d88d9a1aa236283bc60f177d3c1e1a284089d5707247554d35854a3c1c69a507392aa12ac4b5506d8f121d5a730c1c91cc141a614c860f0f39398673089a6a0cf1e04832c7250eb9418e061847b089541860e18b20a0b316fc5464f258b463c92829c1bb12f939be31c8e6e847f0a1411f4b219c922c8446c4a018c7618e45004ca7994e23623d6c7ad0ba51e9e3d385d2a09f18ec31c8bd4a083141430685bf03be14fa629cc8b08012e8e0e48c5293d327a45d1503b80460eaa706c6011c1940ce1f18c748513181c144502d8aee0a2c69050278aee244a49bc285050224da80ec2810b99406e2bb82811a41406631d8639172d405e0dd8972a0170bac319500781e218c2801c3e918e91e8e3b287a29fdf16fc5f349399272273414588ec92730a1414089389fdb18e45ff4feb8532310a722c1990cce1b9490d4a638a12149a4d1ce4514c6268a7f4c08102c93f2631d8639179d35be2348d6e8dd3142437443678c723f2217bc3670e0a0abc2ef85d905ed3f9e7f385a70b52279a7f3cb9d0b6a281a7f1c5df055d0c6e18d861c9fc30a0411e4fd9853218241634fbf84fe0cca278c4a909e13ef6304860515cd29362328a4c89e3125425b84f09f2714142df859c94ef18ec31c8a769efb18241a4407787ae3f7403b4d4f88921944352433f94f612dc538407781860cfc729845108c201dc5418f751522326478985ff0f021ef46a78f038aea15dc47f46eb8bfe33a219fc6eb0cbe1bac2db830b0186062c228844f02ce05842fb85fb0a52148c09f8f030dc2040c939833f05fd3c0e1738f0294c716d45314f75895e12a452d43019dba0c027aad06d09aa3cca76ec2ab055a008274dc50d0361324e25784d89887180c88d4abf8c7618e45a647518c7618e456b43678f8e0d9a312c4af09522afa2e7c401082d121e30386091595102e3e69119219101de03b83d7899a0f5a03bc4c900ed0cde23d82ed0c6901de03b82238b463e4a03bc48704460cdc03b8ef908163f745f0440b9cee18ec301830b0f5e1edc3cb877f1eea102c2e78b9307d22f2432d8c75178a15f462d842b16ea25a42bc90a28b9f18ec3e6911906161892205c63b0c061ebc33b87970ea21ad45c983e917922d1c4fd828518ea1a4c2e7870f08162f142ac85bd02fa019c28486110a4e153c62b81668d6b18ec3e691190c4b12dc24a8c43021e447a03bc223066e16dc20b8077095218ec2db86eb0c060c2c32087b70efe324c25b86250d6a2f22312c65f0186189203bc0770dd616dc1858f5517c1122e232846916e9088e7be82231df2122a5a1c4b709e22d0a245ce770c72122c7778e1e891739dc31c830b09162e4c1f486030f5e1d44387840b02fa019c7de8166891718e47a742238b6e0cdc20b86190dd6197c74d8f7d0c72180c3ac87bf0446181c76e42238c321bac32f80770b6e39dc24582230a4615646f983489d3701dc2db8e770952122c11185290a462b640d985591d353ef605a8c069efb2f7c2548fc90c061edc3bf8e5309522dcc7bacf7d09b13da62d18fbe9eab122c312852902aa0b4a7a1c57d0c65324e18585b7082e1364230844919261142789c5a31ee93c3e2d789b69cef11847954e538186367623c8450996f10d42f28d9c890f2fac50585a90c722f4c19b8603061632dc5f68bbf086e121c77c8ba10f5e19243e683e90f2e1c1488c849718ea043c5f385090afa149c0d987b918d70a5c157448786162fac50585a90c7216dc375841718d618942e28be702aa16fc2434cb797a60cdc1858cb71df22e845058beb0c72180c2d487cd22323da421a85fb2192043c3dc4cb78c3216dc37584170cbe01dc111848b15be14a414c8609036632dc76e4dfb864a39da245c5f70a1a142c6fd844e891306ec1574487890e1ebc33b85cb0ab2394c29142239c821b640aa844f044642fa243c487215212247874487890e122c789462588a2113c31286a49e2f10d42244f039c821b64192815304d20d3276ec61f0c3a1184353c5590d4d35261d18552866f132c19b4c518b6e311a375c5b719190cde1eb8edd18a20cdc1eb830b0c820f8c50d8a030952352437589bb0c123c5c1ff801f0032380c2308f030c3d3c5e50183e30b6e3d0c29185590c3a3c0e3de8769168627ea6a4ca1b0cbe195c2db8d4907fd31461eb8c511dbb0ff418586410b6e3d0c32b85230c4a381a649c1551f7931467aa833718a216a41eb86390c060f8c76e86490f9a1c1488c8f0316862f8456c860919253c0e1eb8f0307fe0da422780b515e62b42781c5b71e8614a40d98e4915a13b762548ef917c23c0c56c4ccb841e3b72628c3d719960cac6284ccb8dd616a418586390c0619041f1865f0cae16dc1ff83691c3a3f643d78797199631d45fe433794160f5c7aa83370dd60c2c32085a91e2e3f8435a85b707f93f8630186390c921c145f68adf0c120a6417b8c350561))) (q (ReplayFast.packedGroup 6 0x14fc3b286fca42716fc2e54e31862a42ec199820f1c6112661b48499080137e605a923908c237e2359c6b3094d48460e488eca41b0884182520b838623b2903c509240b16dc2914f538b7214926dac7a70a3d13162b084c499373d4c64d8db49ea73d4c0fc81f51ec93d4e7a981ff1f45366e0228d9a9827193c326825f1825366e023804b1b353c9e04a8f26a407069410852018c7e195a3bec607096e1df2386c09d02d61c328ffc039010147e602080808fa710dc3e950d58c121f62658c5b70a552fc62f690d4930f00ac1ae84051962023c02a455ba3f22fc44c0855b130d47f64c0890d039223d28fdc1bb037e2a2238fc71f0ba547e62bb85690abe25f28fbd1f7145606ec4d951f7838606fc4c851f5807a3b525f8c56d0ac62fc28edc02923b547ce0148052a3cf028c06751e3a1f208428f0c30f02c54776242812e9d2305b474851db83fe01428ecd17d181d475e22c846aa3ab009402940b188ea0434082844b05ce02c217dc29f05f5474e01e81d903a647462dc8522a0d7196427d4f559eaa41aa8e7d24d049206c28e6c5092485472e1b183aaa38b109426c42cb808e01241654cb588ea2f92476ccb50bae23b265accb50c391a2e25b868a8973180c25c51c3838e31728e0c2e703160d328dec4ad0f0133a62ff84b319d146e62068430815f0c040578020a14b107421290a4975f168c2d6895a974b2e945fa85b1175d06be0d781f0859f0b3c1d5903b003e0b5c0f851b782f2115c88f41e38842078a8d9c41b06c20e628d8c09f02d2047a8d7c07f00320fea350c0270d4146ae1ad83af06f5466e8cd8724a3531e8c29e4c058c0e30128d3c0b50bcd46962dc8c46a34712bc3c051a1895213628cdc7112321465e08a84949737030c5cd51959dae11328c8c29b05f51c7e38f861ca31b11e489651858c7a0a6c3aa51818dfe18f414d8cb70ea9376e6dc853b1bb545ee14f8315058d45de2dc8cfb0a5145d603d8184866f196c19b514f8b76352a63dc5a518f5431e2dc914e9bd7180c6f54fb98c26431a687c6031a1d0f9603283e48d37197434d4007808e001a790c03d2249356e11b8fb88473356c91c42378c8608dc11c8f209f731e043ac8725222a3ee419c517389561d628b7c47109ed45ae816891e9c9f11d47274e17830212c426d4dff8b4616b45d742938526099a6fbc3b91bee37fc70b5167978e2fac25b8bde9eeb035c1704a739eea29ca8afc50b0a4500060498000a2bb17e42f582dea2b318542a95155895e27ca8a9c43d088204d28a7c50d039e14928a4c2a90269442e8858b60a28f12bc480513f842608f23b3c7670b3908ae60c822b181144e61c78bc8a26f08a419951338c7a18e45954b4389522d0a898c63b0c7a2c6a895c43f089d2c568958b1509562c0a895c4a9095e2c027aec5b50b522cfa66bc20f05f1304e60c81d719ae304a661c3151459049e0938f5c845709cc661822b182d089600d8224a23f02740674cd784e6335a88ec47508a1446e2fb8528850710f4785421b813e0a0c93a821aa2172cb418a8aeaa20b0fdc2084dff876237fa880c445024e43f61fd84a6a1df17b46a450eb8c2a374c2fe50a7804e014a811c5b5048538664918931062a250264ace191b5e32547a64fa1837631726e9c2a71ba53d1e5058a03096e27ea70cd0eb214d374e15480209b7f374c7d082051b7d374e0fd81fd1ba51ece70c8ee31e8e408c3d98fd0a1db12bc26f50eb83fe07cc6dc50e59bc63ffc0fc8fb4a1b704d40b250d58bf60b721aac60306a9429e7cb8c951b8d02ae05580ad0bf936966d28f9703fa371a851c2eb05b9426e14d82991531421e3038b92a103181c4b44f5d888a128a7a7c5550f493d062d686929d573b9c30e4e6d862a19c26d2c1fb040a36e250ec1df1439354e23a84489a23354c2ec8ca6987b2e242338bc6950310d45404159a25a05622b7c5010add0566214844908a210fc0ac865117d31004208415989f60564200841297ab299c2558a7a950f083c5434bbd8bda1122578caf11e552e8e21f844895e311d403b4a8787c6167a4ecc6150a9d13162df8d5088fb184432c847d22610f5e32c847d187901de262807717ca13147ee807713b22fd45788a8709520f5c5ea4af188ca2f02543c077098a27645e080771fba13144ec8bf50c0e2a1c1eb904f1e4a387a4ecc4c500ee276425483d717b12766262807713b216a450949d993b218e4262807713e62f0a540c0b5089527ce2ff8da493b301dc2628fdd17f1202e23083928d6b18045d144c5898a17ec78544c590161ad42628fdd17d201dc5de440b8c7212ac20548ed9e821472262c9d910161ad42d28501150227cc30384c511d92a064ec85010b4a202c35a81c921022efa287c50f1a21276635a8fdd17d9202e4ec880b0d6a29ac2338e5314a129fe3048e6c93b31ad453f880b0d6a267c53586071d55202e35a8fdd15011ad635a880b1eba3d3a35ac80b1e9e11a423286b515e212a431d90871ca62762843c5a508c218040e48759222a3f5415a4f4fa1361ad4578880b00ee12a431d908713ee3c947a750878c0216cc843509b8d6a2bc440585a5095218ec85185a52135428e7a789faa13718048434e6d8a02169473646b59cee2a3c578830b0b4a12a430086b514e133de67b851c95e3202c1eb80771e4a29ec5ef8bb90a02) (q (ReplayFast.packedGroup 6 0x3aca0c4c16d03121b3c3348320a63300f498c531d9dbe135474e4445888a110c010531b834a4a0a98cc1a522ad4a8e2dd92a2a62f05ac066425b9fea1164759415d84b6057298ac45920694c4e47a8285127d4c46211839ca61f003c1bf431b8c0a0c6a772c04103b13a1e2578e869d3318f45964e91833a085a747ce8f02e205ac0bb8ee49d1f3a3c0b481731d313a3e7488e8ea61b115c8f3489b91362222985c4b716e92a7654e861a8383398448781bf0381495692a820c8a6b052425885349d97115422b8ecaa61301ec2dd85cea117422c50885a917e931162d88c44a60f06cc62e5305a34e48e2981c0230aad4c0622485f71f050cd60878334a5ff0c4446f52fd8c7618f451752fb8c0216ac3da4e6f8c0239ba739c28b1ce54be63048cf09adb17fc6b645658c0a159430e519b8a124a4a19ad19b06694bde2d18a8ea5eb169490552c38b564b0a977d29f04ee347a44dd2ef1135330e6618a3896072c0c258887ea5e7263c1458b6085f70c5417d52f18ad223b2977c31510f514be14d81c3194d024e049852ea5d716945d852e994fa219c0c08a449ab335645a952e78b4623722c8c10f0b2128862348a20a4eb183c5754f07896e3c1a931c0bf018a008292dc16924c546260b580d2a27f0fdc92d47d38b5244fa0c8c4ab0fa502c60c880b082b311c40ac400182e6000265cc41b1971393e32e8e4e845746241154f27812e3c9a8eac08f23a9078e22a81e2a36304e48d8415182a24aba2a9c5e90be217142a9863f221209ec0eb4293861a0a4a653c5a5194d0bde30182f6843705cc10d4b218b4a2c82834c60320d1406e2d7901a850f0124143448d895e12325e8c2a717a144960219124a4c7024493151e782e2479a83ac4fb0ca2104268fc5ed1a3d339e83a9275076e339a83ad09320ea0ef46fe47198bd617e42f88718a5cb031c060850ea5c734dc6034d038302340a96fd2df00ed1c2623d8708a5bf16ec64652dd89621d6296dc47722594b661758fc6a5af10f483152d58b5a172a969c1ed03614b467dc80d8872711d41c9473f8e7e1872967c5091f054b362dd838ca59716bc3ac439b862a0bec09c839a9f8f16047e34fe18b5e3f82907cbfd0b7e2ffa867c0690966433c12151ff8b6a48d2820c063241d39762b190408d93397436447579cba1d5a424c4b11091464e8c982de820747fc08152c98c1249662ff9258a58f12bc7a052c583021eb2961c1c30f154afe31e829f0f611e2e30187af0c921e2c38292bea58316cc0e487870dfe4afe913851ca57b45c42a752bb87a210aa011c02307450d2e32e834aa44b108426a84550732489423552b98e7219fc1cc808b00a532be18a8b368407080c28c8057195e0dfa260c41d09aa1302350c09f0d411c7620e871ca56f058c01f8160a56b010c02081649023067440887c88bb71d642ed851aa56316c42d38bf6a55f02a409752ad807e01fa38cc023074d047e018809102761c6408f50e38c06438a955c4830c2618ca86bc5db21ad4aa61888160a54f070c4b94109808600f4084466d896619b2952c27105c90d3e3288655069d4a8e2148418a54316ac5f24351860e0d428a4c2a522914a7e2f685fb05bd4a6e2dd842e9e0f12ac2d383e91e0e1f4a11dc23b253330dc1574f938b463e4a94ac5bf0ac2172a949c5b90a5143ee87d8fc4a52319448edc07d082d45c62fc85eb05b9214604c91be8dc70c3c1a944e589ca2142114c0cd22e2476a02ac063008a00a40ff82290332015433e868523d21bec371921b05220c5c2e08744a51b077c8b4c5bf131907960f2802922d133be1e78ceea517121420040d581aa43fc8d95289812a014a003c00707314a16358872108d50e76358874107394a0e01e81d90a12474a940c3c5187d49fe1e892ec850f107c1435169a2d2015293ec063237d439e01190e6a4f30d8c87352778b8e464236dcfbf0db6122293ad07f0766383a933cb5d16520c54573511795ca2d6c18a8b248da305ac22c80d28b2f165c36847a1811e1e82681c4b11a05439637c80071b5f003c1cc41fd83fa3dc47da81f51bc507f687281fd03ee36ba872cf4d040636e26d2cda521c936ae51489b103922b6a64dcc9b222e499c6d58c9b222e499c6d64b1396262b4418a8b46a4db23f4472893aa22f326c100820303ee36da6d5c1fb1b55102e2d3840a8e1f12bc38750c1a182445c85d46a58d4a0e22935c47108a149a6238844a8e8f16bc3a34e33896238ca933c1fd040a080c7a552658b72321263cc4b118f1498e09d8186a4bf11dc2284cfb99f63e0a92ec6390b4e12cc3c050618b4a418292dc01d0886494609684a69db33b6463d524f8c8e482e2b8920aa497231c2588bd29127224c25884ad1691491e640843f0b9d490e0c580c30dad2c66320863f1631220e25784b31105352e2dc8d4a9e6314340e78f82979f3cc446684ad179d48f631c85a31dfd48ee14e80b7056148d62588780a467039c16f523184d6153a068c09d01a1067e0cb819f055d07960cb81f503c948ae304877b1c913c364838a7d037e267a75ccf0d1d722812913c5e3055d489639b875ea44704a4720521d8b5623b21f6c3ed2365485e206842ea42316cc908521582ee447a737c5a51cdd46ae01a91aa85cb185417247658536084c17e431b8a0a16fc2af831a8c1b0a6430681df0912) (ReplayFast.packedGroup 6 0x4c8c992855908f21a9c2dc8d9d2282464a992d32322ba30044a4855908f2035c8a083dca64745742ac8c011292149c2fb8db081af15642dc81d101ae148a6e9c6391319324600e8019228216e49914a158c0a28524a4c575129130068ae9325265a1564600847907c130062ac85090a4e185402d80071922153c1d0827b1ba63002996d15d0a1215648e8932d0ab245748a09328a65b4574995c55914c54ca6284861503de3522992d15d264a3144218532798ae1142992c559240e10aa295d2632491005600a852b22ff15648af85230bee17c42f5917e845708ac0eb53238ab210b4291532188f21a9a8c9c0f901ea0f7206bd19301ae10b24a2c18121d9250e4a184651289464e2fc91928a57156429551938bd6464a98fc55922be1704291850d24c5468e2d891a2a63b036c16d531b88ea48da98cc43d0d6537ee1388dfaa54b0a9419280771c821b646bb92a4a62320a4258815ca60718fc21e85fc8457335411552f9822a102a961c4af15054af685f90ea9803300416e432b86560b72941c0790b9d489e22491d3887e498c22851bb8c2a2e8c6a4518b84be3b94131517fa24a113a8aec56922b902a605481329af30a941928d791c81433e2da90ce86a30c941a84f758c2a09b413792bc85530aa47ba51738b5a3a3a387c5ad0e1d45762bb8982a2af11944b251538c722fda89bc5770b4625fa759c4b114a12276759889d114143965be84af16d932be03d816298832e2c57ccb8514ae16ac905894e956b2ac42578ab495eb2be42578af48dc719740c786e295db19746204aa5a1ba2a9486e8caf15d9437657e83151575430e30087c0a17712ac5b35095896249620a5c14b092d424e943831e9d6712b42598b64913b12ac44e486f90de12c455a487d90fa12c457c48a3914612cc2588b669147228c257889c970316ac2d18b8096d316b42d58b689d4738f481c8405205d36667598ea303fe3662838c4b709b9417e7248af3036602d4728505b996e12e23bec4a90ef93fde5268a509ca31b5c7288d249fcb12a45274a4b94a212bc5254fd1a5e223645474edf86223b7a7a2c5f70bf64c0a79cd15302c13cce061911c9e23181c92c4535821e14d2786c7990f213c260c0875c9e0b06046564ee98ada4b0a771c333041e09f46394d61838613fc14c8e5f1ac138ce18a8e3293b748444ed4ee1a49e4b0a76fc5bb00f609926a0c63917110216042803f089d19862c5852489870c2c33044459a82130c11084449da718ec86e4229812e08a24ecc1ed13b1131628284c49da30a64767c0b519e13b0e2d88e8e9d83168c37547b3a0e21ecc7e882bf1dc53ae6304871e99ff44442398cfe99a70c2c6694e9d8abe3a721fcc48507f13ac618a913721753a763028e9c9d3f1e1c37f92270d6d3a762d185bf0e7d3a3e31d91728327064c7694d4f85324be2692c31100f616ec1334cfd8112014a677c095012e360a62fc5a3242525360c98ed0928f10f48614851834637ec37047098c0a182448e45cb9a4a1a4a2e0c5b719f90e762c184771a9e18b21b6c6130e110d5672e87a30b990cc62e085ca864317b464042d7807601720aeceb91e1904fe08a835481a716647fb400182760002059c33f1505026e8238087810e15a44a340878166251c2b6894c801b09dc0eb4007807a001c02e400b88b24c44069400785ae00f40d2915705ae33bc006809b07aa04fc07a833101de0eb41358d2304f20adc8248ff9206a10940bc845b000e034c04380990d6246747a2874102b9001e872800b000d048e0b581771e65026e16b83d5027e03d404d82792091026e16b803d034a455c04d40d5873a033a04dc331027e03d4691800d01920b5c67781a525de0adc13b827104d60f5407783ad007a026c06a84f5099e121424e8e8f1ff2048c7888f091e0a3ba422c842306b602640034123808e01840518c5f0d521ac48ce918b0e82048c190842302ba21447a243219fca0bd482d415d808e108c22c82e310a23ce206ac4cd2089026e07a80c922ba03bc15b83ad06da008404d80a91d1e05742668321212a035485042d7827e03d400680c9034a4c6c691827705ad0cc607b813f801a03240d283311a4609dc228813f02020b5a6f9c30905fd32a63038df2993b42fc2274b47968e0a2c4b44331834a00f48ab931a86430c8422c845721290c86849845b2159064e0c9845b08ae41720c9d05f08b241ba006c1a5001a064c94181a5007a348c06b81d9085a474a0c9c00d034a064c6918277064203d416b4321801a064c69181a504ee0b5c08091d305bf17dc22642d7a2ba474a0c9c00d2635056e02584232375003698c8d2302b60b5c00683d51d8d0626931844c82b7062409f815b09a232a20adc1a5007a4c646918277001a07640e985b9193a0624268827104d604fc1ea8321065e197c19880fb03260b7c18885f502b6098a198d31d1d763d541988e9e8643348c19082e725de1122190cedf16c211945a3400d834a4c64691813f007a03740064189834a4c64691813f007a0c840c4800d81ae00340104189a632348c15b827704d60f5474e8ebb1d623b3c04c81889d630cc47674e9d87aa3b1c07d8e9c9d2f00d41bf46cf806a0d6c1bf432184f209dc138826b19de0f5407780dd01ea3b0c74b804b06423b8475d8eb11d9e108c04c806302da45fa190cec10662)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49b40df8994920700542ff89590f0221dc481921123094c6e50390ed13d522d625684ab11694a5674092c890f301dc43c8a0a939b290c72689cca4eb16fc96a524b9d021e02923c3b31bc548de0d98502a30b215c96e8a28961f27d467a8b0ea30316a491a517f8bce29028aed0bf04421c6a8abcacd242226ba52cca6d0ade296282dc1430eb922b68ae88ac8a2f382428b905aa29b0e9c8a3c365089144de96d9246a203180c92e4f7584d63dd286bc6032309431e30392749cbf175472f477d88ca1df218dc5a3063542ee32e931aa0eb0074880504f8a1648127cec6032301356e3018d5a870b18e41c245db8c02176a7a9c04522990b0625882c0840700a41014e5f8c86435a577c5a3252913060b784c083cb07d40f24ae18c06397a565c63d15dd131630584c4935317fc9088501135e26a43039180950f2af42578aca8a3716ac2d18ae08a073b7c543917486e30dc4281851a938b0c544e24f458c421ef437f86390a02416a163d12d1e010b162568a5a854717b47a242a1813232fc63d8681006e1f441b882c7058a0a841518047230d3c0e56484b310f527ce46b84ad17b1222644484ad1635261692584a9095a2342460c4a9096223024bbc4ad25912586304861b12971f0c48ec6772179240e42384b1136120ee654925889b712b42598b9689873e7446684b31739111664b84c302fa01d426d84b5088920de06192a8901718f431c8a9e8e272e9c353c4b311ad0e5e8a38906802b005472983968abf1944329825e87b3094404040d78c12245a00ac3d901ae00541cb86190ab2157c369411d88fe04721ecc6a70ab2035c1cb801507b215dc2b4855f10750f662388451225a0f841ec910901de41d2353c0d70aee0e5c6e98569002a001c2ac855f123644dc863455f88e21a94935865107c203bc27d411d8cba48da06bc0d7151e168c31c880b12963a042bb890713e6240a06bc5770abe001c2ac8713023a252c35380d7106d1c4e08e8559072e142429381b318a246947898577123a15dc003855912c22464389897692c30e5c2bb84791b3a44b405a85ff05ee0ad4232911512a245cc4b0411d800e0e5c2b4811d0aee26148c6904f2176246a4c2c5690b462fda4a5c5b7263d2476003855918a2298c4a181b31c1211848968832906f24744c287138c72252a00ac713106e1564902850d196216dc7a98014906f0e5c781918d0aee20ce8ab88371065457625488ae906f12ac41b5157896612b44a94f039ea63c4c3898397231a0d9c2ac8f03129615dc48750ef832229ea781c577000e248a4a5c5ff0c923f0414c870508c2252c15749578c1248f2389cf53072e001c79287130ad2255c21490ef023b047443384b114f9047643b847908a244b405a8cc11e06047243bcadb096221da877cae5151642ee7e084611faa3faa4abc5690aee42ec41dc83b0966255a85dc569151642ec1cb8f530ad23c94389800715ca431e7f580b524d542ee7a985690e263c940038ae51f82431c5f24f53872e457485d85591ea542ee1cb880b0b724c82405c5690aee202c85d50c788ca2f0a85dc0070ad215dc85d8ecd12e942ee0038ca90ad2409e91e8bf69ea716e43524f03896212b45e54ecd895212c4460886710ee179c05a8cc08aa315445de854e9d0f42fc6d84d7d98ba392454d4c578c7a18e44964015802a074a43cccf5163d21c643885a710f127be4f784af14152dde7048a42956b2d0418a8b089287250c25884b3158127667438955096220ca4acc959136616944db49598b5216cc57049498b522fda4a1c871095e21d2466cf9d119920f631c8ae89017455c4ba47138c7235f48a946a7907a12cc4ac461f89663b321cbc397129114ae0d988e6872f15d41cb917f0b72156486385091ea6457c6a590bf0a5606cc78190271c1215dc4a143978e2615d41cb800721de156457c920700ee4cac57a8a4b156a1a9c21e880b0c12187c70487bd0f8e1c443968b371d62278a1cbc3970e273ccc87746a793b242ec5bb43978aea156457c920718ae43bc03b8af5264e292c14c8609061e001c061818b02c2059c353810f0dc201c417e8105072e1c4a62bc57523763504993860915f23bfc2308c56a6574c9c3048575237635042bb89431dfd43be2ac857515f2481c99190eea65302d492450ef8aea4c9c99489e298af14242ac8a6308a2112462b914121dd4ca62ba8a570aea35042ff91bb0c921c147e2894ea64f15d48135325a63244824f0d32513ae169c4f053258b5216d45b65323915212cc5b75261822a1d92813c007204d46ee2d185af13c1464e4918e09121d45fe30c8086a27b084c8604c018c7a18e44e24ba984e249825b2c0410086059a4ecc4af095215d45b2494b83663282492c5590b6e170465880c122fd239e2ac85270bee142c28684f9a4c6113a16ec65d21bd035e2d185ad1751001e8ae855901ae0b744a4926b08e20e246508bbd0bf610fc1ee800701ba03d417042dda2ba035c23a85090ab2239c32885b7124a34a46ce8389018a17ec85f82dd01e2133c27c49258b7214242ac932b264e46ea473c559188e457c99446a78aea15dc473894b0426249216ec61503da276413d82dc81af1a9c600894901ae03d46ce40d78d4e4c8c600894922ba001c23c80d7177a44f48fa8d9d01ba347a650cca10a4d1a9e600894922ba) (ReplayFast.packedGroup 6 0x32e30480150c3a1ef437f8af3016a447400980cb12ae182400a861d0f7a1bfc57980b5245606cc67d8e848197182405080150c3a1ef437f8af3016a004c91581b319f6144c30c81370196255c14f81cd0c8201dc155c5b90cbe438214fc0a10c12005430e87bd0dfe2bcc05a922b036633ec28981370196255c32387c30cee1c4431c829f00ee0aac8aa8878855742f44df429f8c12005430e87bd0dfe2bcc05a922b036633ec28981370196255c30c85b9053e2c5432f8c8c853f0c442dc86190cbe48020e6caff095e2c32065d22b0c1218743de86ff15e600cc14c87bb0e0e1c4489e831505f6430467a82c9014606640e685970179004e30480150c3a1efc31c85ff01960aac73b8013053e3224536886708ce1d642568af9231a29d214fc609002a18743de86ff0c722bcc05a8c711666367457c8467117212b45da4013802a02840658e7708c2182430e87bb0c7217fc2d280130fee0a7c2248451225a10fc16382a125920c64256899d14fe241218cc6090c3a1f0c33b90bd10890b1e42c8977145d0aae2308609002a18743de86ff0f7e18e42ff8e77058e463422880b515e63224780875881970aac0658f331516182400a923d0c1218743de86ff15e602d463889f28557032c23a86090142005430e87bd0dfe18e430c85a50a0241e425c844908a244b421f80c310ba0a8496482ef052a20a47fd84ad050a2672150c0c306120aac93140cb8c12028400a861d0f8e1cb431c82a11e4a4b2418c80cb08762684974875c8877182430e87c70e5a1ef437f8af31d9a232482d8a0481970c6405082a11e4a0054304861d0f761c1c3e186770f2a1ef43888077161e394c57c833112c213143f789a113860a649158dc122f63f0c06587d086330a8400a888b002a01dc21d42a18c12028400a861d0f7e18e42ff82a10632322453e8a6d0a2e4b7443345178c72030c3be8a7522aa297c36b866302fa370451943198142005415086390a2e168c304861d0f7a1bfc57980b51c3e3b3446484ad0bce2f2a065c31901960b2228bc6090c3a1ef437f87c70e5a18e482f85a31d06387a150c6090c3a1f0c33b87bd0f321bfc31c86190b4a3b6483c86810a2e00dc0d982a105de35c47408f010b7646342f3912d197a038407b80f31e5e378c764833119de05ac8168f528543182483c81b30b4a18e430e87bd0dfe3b6428b85010f321e1c06185031ca6179c1508af9263e15bc52c8df114b5222e31c86090b4a41e498892c8887718e42d2843b2591217631c92c90c1218743dd85ff0fee3d1414f912d10b212b451744b995e62a0425c47f59d662172163c4611062004c16387f4906320c45b88bba9063119c5c247f58c721694964443b8186182430e87bd0bfe14047a28f0b0bce10d495f8a31095228ba150cf450bce29ca050c0a1054210ec30c82ef002a1fd423a86390c1217fc30e87bd0f7e1bfc445888f0b4649646a9843d087e20c423389c890630a547fd88310b6e11448a585ce9063168c4188a41050212b44e5488f8fea11d4304861d0f7a222c5218a3b08ce28fc44791011671290e79892269477182430e87bf0f7a17fc2d18a3b1aa610f4520925d095a2cea520c88d1d1e224251dc5a30c723df23facd9d231a02d431c86090c3a1ef437f85a324b22bcc3fa885a91171bfc51d888b1c9244040d99301165d22568e583da91270c2415540a1854210ec05047f78c72140478b87548143005423a8fd50c1218743de86ff0c7217fc0508af30b4a216c3c084ad225a29023fac4ad148119ee31c91808543224c21d8015054229243048b310c361ef437f86390bfe2bcc72480b5036633ec74984bd8b461e02150c43b112600545988af9112a0054304861b0f8a1dfc3dd87070f8619dc3ca87bd0f321e1c42d8a43147e1fdc3fa8a45191212c497d867b098a0cc438f84df097a02644e090930541225631c8f4516a222545a4c5a312b1224e21d801508f2224a130d16323920982449d12d1126182459ec6391667168c92c42ab855608844e6d2af2205272651f89c91f8a24d221dcf3308751cd62db8cbd1961135e26b869e887710ec7298b30887710ec00a86090c36030c39a89cd19f606cc5bb49cd8b462cf43df85ff1d1e179c5a44735802a182430d87c50efe030c39a8cfb0bce06cc7048a41147e12dc8d047358c7218242d18eff0bce3bca335c43d21f910ee00a86090c361ef43cc86ff0f0e394c21d8b3316a235642808cbf0ade06cc59e8503139910ee00a80c30876182431c85a31dfe12a42f38b4a887718e430485a51e8a3bfc254917e86bf18e441d42cb9faa35b2050caf31489004e304861d0f7a1bfc579922b00661eec383829905961e6431c85ff0b4a1404340874d0372028496487b124764404256835f0cd6004c21d873508ce0dea1f5c5a325910286019861d0f7a1e6431c85ff0a021a043a681b90f6202841af83eb0e15364e85f85fb22ba08840ee8d931be5271672480151d6233d47e289c49d6323cc758892c92ff16ac4bf532b83863922993c91b11c6484447c48778c421efc31c85ff230a1bac43b93271232256441653278a0216940e18cf69fb306cc05a8cfa99eb1824724867503e63f62499c281139120c6418925d126523ee4708cf511f54c8667d8f830183031c060842ca63f29442b78a5c92b312c437548e591ca)) (q (ReplayFast.packedGroup 6 0x35f22edc607018639446518acd036623b22cbc6210f7a1e643238aa9155612c42808cf7246e21b228bc2810fa50d7e009834306be18e400a85db156631447de8b328803145c8bb439b818645d489585e708010d7e0098639002a0e6c1af8adb0b4a121c92c435f88ca0d7c2d28acc8737004c31c80150a361baa1a1c013002a0e6c2cb89430b22394c061912b0cd6043c0948ab3150e181c30d87bd0e221bfc4a186470e0e28a454c83430eca3174107862513611c1e32384af14462a541a1876518ba083c4d68625836616e4188825f04fa34822edc0150b4f18e47604597802a004c2cb85a71582119455e45a78c72169c41d4597802a004c2cb86390dd618842d388710f8a2a9c560877f1b99165e31c8e5315663b021cdc0130736250c06185e70b2318947ef44dba3ee4c9a1cdc013073618e400a883a888b1874303915719450e6e2d285a71585004e22280130c120054547861d053233c43de80b50dfe39240d98cfb00262a3c14c80150736182467880b50c3a1efc2cb85ff1e6631c426d859087370e6c2cb84450c3211d4130439b87363c4c00a92c900262a3c14c80150c1233c405a859718e20d9a2cbc59700260e6c5478609002a18743de86ff0f8e1cb43dd87070e2227144e88fc51279165e009839b151e182400a861d0f7a1bfc72481b3053233c405a844500ee165c67d84c28b2f004c1cd8445151e182400a861d0f7e0a6467880b50f7a1bfc72481b300ee176c3e2877f0b2e1fbc2da823519f600547f38c7f11651fbe2d08a0710a6060467d82df13c211a498d45978c12004c00a861d0f7a1bfc547839b088a0a6467880b50f8a1dfc72481b300ee1efc2ed92c90b2e3f1431d896f00262a3c14c80150c12469c6784597940e214c67d89eb1b3a165a2edc5ff13a233ec59f8f5d1d1e179c5a644458c1200540098a8f053233c405a911d00260e6c2228a8f0bb60a6400a860919e202d430e87c70e5a01dc3f788d3141e3c245f147ef8c12005430e87c50efe48445038853096206046ce8b7309bd176e30480150c3a1ef437f87110f761c1c3e3872d13891116009844516ad12e630e87bd0f7e1e1c2ed444580260e6c4e8801524222a3a1cdc4b900262a3c1cd82990c120054521846119e23f64704439b8026111425c88050c120054547829919e202d46ce8807223a2a3c14c8609002a18743e2877f0f7a1c446788619106231046e2839b0fde2c72418c609002a18743e2877f151e0a64678885d10b216ac5f188311b99217605a85e7179d216600a92c91a82371400a922b03660a643048cf1016a44ac30e87bb0e0e16ec971843d2506364a403c0150c1218743de86ff11a64cac41f4805951e2d5c30480150c3a1ef437f932b127912e625c8609002a18743de86ff00262a3c57987d1816a44722c8c8b322e6230a25cc4b9002a004c547922b0366182430e87bd0dfe2bcc05a85910b720b7c3e2877f088a1f444598b9d06321fbe2588dcc8fa312e400a8013151e48ac0d986090c3a1ef437f8af3016a16442dc82df088a1f143bf88dd17d6165e0c0859685bf11e416f85288b2f2dcc8764591888a004c25c8d190c12005430e87bd0dfe2a3c57980b50f8a1dfc2c888b3173a2e440c084650d16179c5cb45918b2212cc46645918c12005430e87bf0bfe3a3c3de86ff151e2bcc05a85910bce182400a861d25921efc2ff8e8f0f8a1dfc5db8fc908ca37322c8c5e7118512e62228013151e182400a8897053233c459f85ad002a02d425992590bce2afa222c0130c12005425c861d0f7a1f1c37f872d088a417c54744459e6612e400984450b72182400a861d0f8e1cb43de87110f7e0c44547922b036638c45d885ad0c3217fc7478b19055511160098bb100262a3c0618609002a18743df85ff0b224ac4747844508c244845ef4591895e2faa222c0150c3a1f143bf8e1f22660d9c2228bea897716b496a90ed1926174c8e2816f230512e60098b4509723ccc5a944b98026201c40281370c120054232861b0f861f1433b877f09722cfc06184bb0adf33ec798851783a2327225dc01316ae16ac00a86090c361ef437f8a8f0e3e09f47108d24897343b464985ad02de174c25d9182887718743de87990f0e10e62809237197d0fae2d486ea866712cc255889085f70fa40e64257887207363408e4504ad02865e584ad1191004e30486190026028423082fb039a0ccc130c5b7260211245218f3305de450421e826108a10cce2308639002a0ccc2248ff7087a394c7808b32839b0bec0508609002a0fac2308f330c3a1ef431c85ff225a168c0e6925887d7005431c83331fee394c74083ea866711a47574319863211a42338b8e86332d8c2328b6685f7028400a82c988c2182430e87bd0dfe3f54579429f8c32162a065cddd1bca16646e140a18026005430c80cb014211d4799829f0b6e11242288a43225a0bbc21f826184c2173a14fc6090c3a0a7c3de41cd839a0b1e42f84ab10c50a7e2ff886b24ba299a0e6d25d058902860658013014200540e68a830b4618e44ac902d105507360e685b70c12005430e87c70e5a1ef438886ed018633ec89585e70366173c984806700ee23ec14585a30666090c18a8992839b18e400a85a3252a168c30480150c3a1ef43888639018644ac92c8a730cd6043c09482fb1471052670b85910291) (q (ReplayFast.packedGroup 6 0x212c322884f141e26dc42391011359213e4c888570cf62a3a425c8e3123220b433d891e831311e40c446458dfe17fc3228a0f140e213c88089e68c8b219452e85cba4ba2a3a06bc6ff0c123c4c2ff89d9143e2bcc92c80b50c7618e406b406b80d616e430c8dba80d7274c32285cb04fa00542ff806b08d23504451884b1e822ac2425c4691146350444b92c880d7274c215806b0c8a172c041827d002a212c47f89b1158221d40dd80691c4d23fe23086090c3a1ef437f8fc51fce267a425c8ff1d7228a2322c01513a63c4c4cb806b12d610ac322884a932f00544b5806b13a616bc4cb49a38c1238947e2496b93a625aa4cbc621225e283a2e5c06b13a600544d18f130b96212c4cb899f933e11a46a088a3259226aa4cfc84f1362279c259860919c24b2405a863b224227f24cbc9d308560a040dd8f5e909710ac31087bd0dfe283c4cb8d7b10961baa4cbc84f1362279c2598d7b1f81172e21580150bfe3a044b585cb0502265c234899e9347274c215806b002a118431087bd0dfe268c7898a0f0c8b282c23086210f7a1bfc50787c30cee174c51286451097250c304884a944b118437582f71a7a07fc0808c289417274c5054a0f83763f144a182f6934711844b5c0151227268c740890799321baa47fc5ad14b9035e2f3896e80d701ac4e988cb0856276400a80d711fe18ec2ea85df1a8233c405a8d7b224211a44b548ff8dd64b2448c84691225035e00a85ff120e23fc50f8d6e80d700544e98461141e035c08080150c421f0c33b87bd119610ac4ec8013065e18642ff8a250b1614b450f8c0705ee1bac91e80331852174c04b805118ca19f4684918f04e201ac6764a25802a232c21589d91afe1baa50fc9071932287a507c8cb141d287e470882b23fe2402507c42b13b234f43754a059eda37840ff8ffa93d7463426749d78502243a4e9c01313a3393c23a8ce293972014233889c9143228423388b693931efc3de85ff1d1e49745bc8467176d222e80c888b0f01187e62f861e938b17fc3c086391761225e2d685af112e275a4e1c9c308d229324e1ca6b08ce29424dfcd4111461baa3f0c5d50fc126ce32e92009353168c787488391062c0a4c9c5af0b5a26fa4abc957262525fe2d1897e836317f40d890be92af0a2c4ab423d847a423c7df48cd8b5e23324bbc56d1421258695a8fe887b301041ec48d991b241ca47dc3e911f5255e14089d292a724bc2b68b2281af181c06b493d8b5e16ac4774903816a0b1a47dcc751e1a3972474c28b25890b1e2f382c69097256477f84af1095236625484af12a52336140873e918316bc2d689ec8143230405048cb8b5e16b447448c98b4634e2461d139171522fe8368758915f0fec35948ab8bae21fa44ac8950821225e23489e69123020486d488f963e2d5418a8ade90df21bc5f3488d8cb218c2445c4ad110312c45ca487f8c02382a43cd20f209921de9178bd8869b4c741a648718b7e2fca437cbdd096e2f12436cbed17c212dc5e440cb819631b242cc16902d6303c8ad8c0c878301a481143b990de21b41e083bb1be90ed66fb83b9076a2162437c86d21060ef4709486da0fe383c1df90ae90c714248a186e881a709ac13b83528197034c0fc80ca81a73f4c069900090bb2dec9858b7e90b30ee46724853a06a32ec6ef484da09240e42cc8fda889b17ec226483b8b7e2f1241cd0471bbe0efc81748318c7e300a403c0c70bcd20165c684ad11550b1e1638cfa86330c643f7c4af095612cc45f43198c8e0c644568959095a2e52163c5b72256173c0208c9d1e6201f2162c2c709660b123b2c765096612ac4264765909612b44f247078e0e12cc25588808e0f2c04256887e8c4b181c77784ad095622aa199c333167612b4446459790d612b453d451b895a12ac457450f919612b45e644db907212b44b544d78dee143c875444583fe3d4a1afc60708ca0d22130c5ad1589004e009826115d10d0e799801304c22b3c130801315ba0d0c25480c30bce2b5a1a1c01304c22b7423280150c0e186c3df8343158a17fc1cd89b700ee16bc54f863d0eb10d0e009826115ba2ab456785ad08ca45aa130c35f00260d0c799861908ea0984781801519522cf21afc35f00262b921afc013002a0d7c22287bd0f0e136c65f435f99520054009835f068611d479985ff0c3a1eec2288449225a1fdc21f82a111120a6c516435f802600541a184750c72146c92c8607059628921a1c35f0026165c1a1443b90ea12b4569434388760d7c1a18639002a004c31087bd0dfe191c2ff84d70c4a19ac0d98707145221d479d84ad016a179c5694707896212a442b8873234e3cea335ccfb1f06198e05f80c508591896061807719f6179c0d98625095228a462e8a988c4b289c2edcc5d152d135e3de86ff0f7e3cc41cd840124c602d42858f8303660ad48c2443b86be004c2cb843b06be004c31c80150c421ef43dd87bf120601dc31281370186135c2ed46258c8e12142548ad51b56236226bc7110dfe189451589b3153638143b291c30426027c17c80bd062e135a312c9a90bce289a2edcaab1352287a21dc35f0686004c00a843b0b2f11842cb85db10ea12b48968ad28bb711a425484b10b2e21cc8c6886e8b2f394c559443b8c8e21dc2cb86210f8e1cb43de86ff0c8e030c2ed8e51087606cc5158ad50cc6) (ReplayFast.packedGroup 6 0x187e533886b096601ac54585b1121e15c464c85dd9a9a49622c8ce5f11564962292c4752259130e6fd86d888bb15a42bb88ee87870a042e943978502090a199c0f508a10c6647b89831c9a243a180c27b06a501ae114919b00d50b7e188883080d708a442380151e2601ac23083c3060244b42308f2b1396189416f861c860317fc3ac9259222a1764303896913f61224538406b84523c4c00a86210f7a1efc37f806b22661bac5318301072e11d479984510e0e11741624301887a179c8968f0b115e1acc07b8475257603e4384836310a5040e31f843d21d501ae00a806b020608a42848f130c2a190415286e9260610fc1b386eb0a521954180807706310c0623a84510186031495783330eca189418082851e6d117605a8c24845311747298228872f17fc3758b1514e60e5c7d088d888bb1864081822908ba197c26185b90622162c29244c388ba00541148ee70c3a1ef426191330bfe3c4c3c08ef9050608a2261c80700ed11767998228878718e461e42df8bfe1efc4e48e8f114108a600a85ff045211841e18ee70c3a1ef416f912d06ce49643f7859085bf168416f84c2878708a42308103002a3b9c30e87c30cee177422e8389225a17dc1b3929324b20f0c3b2445d8452177400a8ee708c2187c22e863924b244b44e5461f9dce18743e187950f7a17fc61e863924ba496499188bd098a236a2eec5a10986446c1c444c38b5a168c22ecb9108ce2db2114c0150c421ef422e82290986177474289c48bbb168416f44c388ba005431087c30cee3b9c2d684c30c72187c37544c3951e130c6038eff016a122e2f3836688bb040c00a86210f8619dc1148471071244b42fb8ee706ce4a4c789834909160f0e85e83328453005431087c30f2a08a45d88b93175a13145b7422980d6005431087bd0f8619dc15b85ff0b5a08a492e921311b508a62d68ee70c421eec3ad87c30cee1d0c3de86ff151e2f1c46e8bfb171219841c784b3247617741e1845f08ba0bdc2e981790451198667488dc8c8b498c2f34591911622b2245c765140216421ffc639178d0d1e31e863916210d0e2d185ad17210cee21b90d684c30c3c173873a8207040c729826085973ce422740c18bee030422742618206211c081806b06760c94130801505be16e477382cb1ae50b7e16f86630a510b2e89985ff1d0a0b2a19dc10304c201ac00a82e708f2463419d827d06820d0c742880a8687191494943418db23904138885086770d3c88d844885973c4c3c04261820601ac2388389225a10fc1ff8261064a1d42130c103071211c4896865d00d60984267826b22de0d1c5f8426182060e242fb85290caa0b2c035410382060a4c130865d02061184035842f09f609ac1a0834705b62fc406d844a8527122c1498b7e84c301ac081846104c209cc19d8509054e489a19dc61908c2162c650426180d61864173834f1b75040e30c834304c2213c035807706760c3c17380c3031605840b3915102050cee061912b10c90b960eb833b11e109861308509252601ac13082e51e260054899884f1095098630c834300d6098442780151e263a1433082690db1219626683fb084d21466bb82da909f10bc85d480b8bfe44cc78986928c8b09ac8b842618c8a0c3c30c82611b76194439d46458c8a1424949806b0c8a0054172913310163c4c425ce850dd5202e03586191b76195416542a7854e4b4a172c615054a0c9436c8e4104e2214417246458c3219143288dba8c8b191418782610e75191630c834313a21864789826100d600543228e850cc11d4623a8e4f264a133a292c5250be2195a384c9e1137d19868998ee70691191618383251a6a0d3c2f586608b2328541a443438b7236ea165c2e715d90a4e2338bbe84c30b9c035c06b05960984799883d031200542ff83430b221e0492c87bd1f7a469414942cb84c201ac0c4801513a601dc40583430b221bac23082cb1452394c5104343850601aa164c4af0d250a4e559862084c309844e982930c1200542ff861d0f7a23645d787810c7618e44b74293859201ac83a834305264a4a216c5a30c890b264e9826100d60b2400a86091e2601dc89888d924b10e5e38484af09522792164c06b13a6098400a8f1300ee182462b861d24b21ef437f85e7016a2bcc1cb4261802a0984164842d13a601ac13080150ea2201e94980c122ed1d46304861b0f7e268c2ff8f1300ee3004384875113ca12a43ff4751895e1ffa216c2610c12005421684611da24482216c06b100e41d421689d304c200549498f13134601dc600860913de1ffa384c9fd1d1e279a149c5b9085a01d414946458b5a2c12130c0150c12274c53392c3167a2a3a0c4c5a304c1035e2d185ad116501ae03581890c8a274c0358709108e118489687511286035c7898fbd0ffd1c2630480d70c8a118489689d3002a18743de86ff0e122194304861d0f7a1bfc7e28f130eca280492c47098c12118489680151d022a3c53b8b3281af1914230806b108e274c00a87090c3a1ef43e186771096213c37f801501ae219694985f723291916035864503134a4c2fb850b0a1a062242bc5ad0ba5169e2d38a8e909f24544169101123d212e4808a8f24ea242a322c01513a601ac32286090c361ef406b86ff1e26244c5078479225a1d9450086ea908f15fc53146459e2617fc31087bd0dfe)))) (q (q (ReplayFast.packedGroup 6 0x5491549a383863f8437791150f1212242f186b6927706ec3e98c371f41236646c893a933f18043018a52932f16ac88b493b92760a044e7499194ae317457e496f83a2073c010496b8096019420d91be92b3194420c47438e8649b452281bb139d135e32084d6928b4b94227487790ee2f0a1dac3a5076922fe2d588be926b4ca462149218af2174a0dfc1bf124124ce0d98aca923f180c67949138366242e7c1806a91ff06cc967806a8843071439b845b084236bc68041939d96064a479c4591625094e129829491d723cc4758285126923ce1458932847b09fc11e48e599160fea446c613111908a665882288ef71dec15a48798b8a13244368878888f111c1ed48db9f5610847d948b3809222ca317c57d0c5d2366145828511dd234e28688ad07110a9e11082a691871434200c0c3080122ce0ce9040915f11dc893450d8b7214340e78528915b17dc6a590be915718ec83848a188ea380a44fc6130ffd225e2568d2917ad17062e0850d2409222e28283848b83413c93185c0911319ac03548818c0e29b243ac43d0c7e39f476a47a38ac21e8a3c2c5af0f0a4072439c7190a4521962ad85871ec9214614a80870b1a3d92425c56d108120c630091a29027472444a4341864a0d02405d18d11891ffe32c90c48fdf070c70647e7951e070c54781c911e51f8608a91908faf194432a835686a30a94192923306a11e8e62f87a309891f064618bfc873b1fbc1ce47b197da12bc5d946b98c021ae23a6c139092914460e486a6873b14441ce88808d4f180435344f98c7e10f427c85e71c3a2f4493144d7854a135a3a1c51311c91cee2d585d28e2709a48e044f98c7e10f489f8bd109f11c267068a8e824b049488146cb80260b2e2b482ca8d4f1d6463e887e85970bec353924305f6062c17d8af105f60c3c16580c305f51a9e35384611e560bea353c18f0366487435346bf803e3552353c18f03661a9c310457187a2112227dc1d5031d122e23c91d31b610bee17d8012882749ec74842fb8ad20bea15cc429057211c41c4926b09f612648b1841285f7122c31c85a505f615c435f860915be21ec25887088d7f0bec24585710a02169431c861d0f7a1bfc3008709196e26143d8912d0532118456f895910f515c617d848b0b4a18e4541886b1946425217dc2fb0916169431c865d0ae216ec18692cd13661afc2d286390e12222439d86091dde12b443d46bf9946165c92c45718ae2122c65185a50c724964292859689170bec35f85bb151e23747bb8ae90d960d2c5f585ab19c212c405a848a8d973ddc59586cb17d6187425887d68d970c3464289b3026204545ef46bf8a262a3c7929211241623ca2b8c5711cc248aa2b8d211137510ee21d84b10ae1136e26d84b11dd515c6254887285f7144c2b4871305f615c417d8a230c1205240d9861d0d4f1ef4312c787197e2a3a2b8c57112010bee0a481b30b624bc436585b1029206cc17d8590829301ac1b98149174d0dce2d68149031e01ac31288b10f82001c5ad83730c0e496430e86390f8a1dfc5f188d308ca25121b9c06b029216b40c7862511621f045ad800711720dcc5dd8181195a2592312c14900d61a9c03581490f82001c26885ad1786181c92c863b1516146c05a8cb50c49198e0ef8a848c4b44845ec45dda55a1b7a25cc5c30a7d0dce2ff87250e4e1f843c04149829216ac3318a6682931f040a484b306e6001c3a64373895612cc1ba8e85264611c489688c685f712cc43541498f821894003818f02921f0400385b105e217fc90888ed0a3612e40e580b506e6179c1b392590f9a181c3c788bd10262f1c5dc80b705f505262d8886b149212e41ba8a570bba18ec2ea8a7b0c3a10f489685e70f7a1f141c48461016a1afc3bf814915051cee30e85010e8518963f387c1000e1cec25987ff0c4a1d3646e8e2d0e991ffe383852511051f9e3e080070b6228e43f38e810a4a0b12312c4b306ea3a1414d87ff113a1894767926a8fff10f489685e70712118405a8c05113d1cee2d8920b000e146c05a85e722621cea3f3c63d0bb91f060c78012897317fc25c85d70baa1f023ebd2fb0f79122e654848b24b1146e6b685d50bbe33c2288c7ef11590a9e28882a6873b12a428d432186420e720a5c4ad02951d4601f8e02846f191c11b46b38c063582198c5a30661080e1df8202823f05a408f4055812e015230fd21f02cd12ee72f8ee086bf0a04867418f802a063c03586b306be187c25d895f25ea2ec225dd2b1097644cc905897b095e1c2225dc137065e1d443f487e712f612ec2328968897712bc25d86208ea3070c3a885011a211d460e18beb0fae02d40c58bc7192e1df45ef461f974e454c5f28e830c3d0d7e359818f00d61d44742895f1ba625ec958835e8ea301ac3a8920b25624baa3a8ce85174e454c5f2861fa562187a359cf330d651d0e3de8f9d0f751ace3598713031d1cee84092588e2716ac905895f1ba6210c25987099ada30d437546b380d6260c799806b174e4ac48a987131b021ffa1afc35f12d1198e905895e8c3f0d7c5e1418f80d62a2c4878a670ae2187c0c78a83095e04dc3fc87fb065e3534538861d08ca12ee3e187c50cee1dfc25d418f8c3e01ac545890f14ce19740c78a8f1a9a15c43a687d906ea1ef452b876914e211c48b7912d096a43ba330c35f14e1) (q (ReplayFast.packedGroup 6 0x36c26784f4814f02b47d58fa900da030c66e80a7089217b42fd843f21ce008c3638db9075a00ac1cc40a7815a3eac05383a3015a3eac0369146814f19fc39980ad1f563ea403680c305f60eb41e48429078e36e49568fb5220e00ac71580a706b20d8c1d08fad080a2eac1be40a7815a3eac1e38fb500da0bec8838429079200ec75480a71f52030c66e810b0bf617bc2fc91251e9a07f429381490a322602085c0ad1f56030c17d8429255a38ac34186cd00763aa426880db1e36496c77681a30dc20eac30a832a80773ea40368fb100760eb41de8550807703240568fab00da337401d810b1b7211242f685fb21ce3eba085c06d009a042a01dc2fb00763ecc2748fae807700ec776806d1f620bec2688457250a4c3201dc06d007644b40a8403b82be3ecc0368fb108ae02b47d58fa905f6134478d84f5007636e409d86830ec211aa01dc03b07e5057e03680c302be112209dc02b251102b67d4806d1f62030c17d84d1075e1124056813b1d5211648eb875f0e6e071421091b323ce3ecc1f38fac82770bec036912d1f523ec41d780c309a2036c6bb8f1b1dda03746dc802b012a014c33f86830e661b34652925b0806154a036cfa905f603dc6dc82591c560094047805f008a3ebc27784e11e363ecc0b783b11f5a10741ae840500da3bb409d82d125c104ee7d680c307de1214957406d827601b21d8c3b10b3230fa12cc2fb018603dc6dc8cdd22964ab42dd82591e9a00a47d784ef09c210346828f1b1f663eb412a809502de107403284451f2d096617d80c3255a452c2dd8cdd04b234147d743b19f5e3ea417d84ef1e3613847d980f71b7202547d583b30056014c1d8867c8b3311c417d40a5a3aa023c05243999b72015c8ea8da503fa493471540cf8e6e07141cc800f019d154e9568e2a8aa30b5c6dc42fb9f5e0bec21843ed90da1b2c43b4381876e0de61f691d485f7100c17d80f30aa63c6a17dc0c3080633747d88ba31f52112489685ed0bee17ec2e483ad06f20f241e3903b1b721544015859901b6131c13d8f1b1f662fc426a92890cfe1a0c399876107020bec23745999b7200ac7d88ea91a3e042c87481511f663bb422b91e70d521ac439987210bd20e021bccfb117463ea489685c9075a112406184031f560d6c2cc8ea91a3e11642648fb308421cc43af83790bd30bec236459981b63c6c91285988b930e8c7d583af16ea11542ccc4c91f65154e07b8db91f520254219802b075a0f140298c9f1f55104e0758ea887cf342c776406f82de01bc7d943b18842038475443158c021ab211ec30b054a04a466991030626083c11e42fd8fa60f9c377416582ca083c6d14239a4721bf48f8829b06223b7c692820f04fa0bf411c810f02fa32ba17cc31505f10e0e315900e84eb184c851426584ea153a131c1d5052a3d920cec7a521790616308862c82d3168c1c240938be216e4291863f0736100c2dc822702d209c40ce8245049a09cc13a818508320f8c884919f18b246d460f91d918323024619842300624a74049419d8bea17c42f485f3033905a62f8914f0c9e0e6c2dc81690dce09920b4c64f0c7e17c42f4839b0b7205a41318185083209bc884919f1866308413591d9182e09b460a8557183a14ec17a91c682d318fc1cd8403044e05a41c19165233e43a40eb8c1f23b2305c6138c2f04f609dc1ae871d022630543a58599082505a61cd822702d20e0a1cbc859182105a69269165233e075c8ec8c1718323044613827b02d2026461982770b32107c4598c14870717cc89a81e6866b16b463c42f9866a02d491c86fd0dfe47c43928ee305f10cd603d83110dae05940be8334867b16bc7e281bb0e061bc41cb42bf87d23952143c6030f69085604a89fe833b14a432685fc8327442c365911682e7168c2d68b6c82b7064c4a6406d86ba101438e868900d904d6448813281ff03fc8fe40c7818e42fa069c8cf01a503fe06991fb119e2692069c98123f62842006c9491425000600c805d11e2003400c805d003a034c07f85c50aa609ec13a8543183a075c60b913b1842303c1378c1f03ce30641d79217185a302493f8001182103fe069800d0032017431f85f10bd204d466a8215221231642ab81e7183e0ec407f4135803201740698c15186601240068641183204d40eb8c27065a09cc19e841f182e304c60891ed033a16648a08859044e410209acc330c7e17c42f483e3221231642ab81e7183e172407fc3af186203fc61640d38032017431f801d04e209ac13b8c17183230740eb827922f20f8c89d83fd186631640f38c1f181e100c0258423242e05cc66f8c08801b006402e864f0c7e192c3208359003a007c4db813504e207c413c826b04ee152460b852d186630640068c1d1842018c8bc8aa52276079c0ad80d3181e43a48cc413591e2193c3258641003a305409a827b04ea307460b913b154a303c137835305ea039454982bf181904d660a88f10c7e17c42f48641003a30cc68b852d0aae0e0c1b18c5903ae33541968273026a0cf406c8c19182e479414349b78be217a461889b70aa630cc2a78d16936f09ac60c82790b9230ca4d8c0150ba526b63088f428ecf1924735925886a3184c32d82e906a2449a317c6110c5d1536284857d0c22352413c83a30a99084e2d482130ece48e249dc281127523362bb88cc9357) (ReplayFast.packedGroup 6 0x2144663908b1bd601cc3d7806f0cee28441e1898080e7394c405406f852a07544ab80ff198e422c6f587af0f1600ec33b90bd134901b63c5870880af168c2d78a06807724fc5238ee916b100e632a86510d2e1f5a019d0891cb61014855402d84de48c200ecfa9003a0eb401d8e69007236e4013803300da3c6c0168fad19ba0d747d783c71f6a080c7a6806f0cfe475402b83991c5604846d2406f807639a401c8db9005a3eb41ae8033003a009c1d68faf078e3ed41018f4d00da3c6c399916d06f6100c2028e2b1c7604dc0a9806f0e1500760368f1b1f5e01cc00e815080e73ebc7d480391b7201b478d83bd25da3ec200ecfaf00660e8c00c803b1cd200e46dc806d1e36337400e90a723aa025c7158f970132045c10c807c803b00b47d6841d00e600cc1d1801d1f520d740368f1b0cfa1cbc1f7871d090a3bb4097818d10b901ce58b8fae8073047c03680fd1e3500ce0368f1b0066038c0368f1b00663eac6dc8039076e039c7d84039807639a40138faf00e604dc01c802d1f5a3eac1b0804b00da3c6c0328cdd06f246cc95c8e2b0e8245b40a986871dda015c853809f012e199405d8f97036a045c7a68041022101ce01c806d1e3600cc0168fad1f560d8401d8e6901c636e407380271f620e041db8e2b23664ae439e87331f521d848d5840308da38ec1b9403980da3c6c7d5803b00723ec422a8fb31f5e4484874403980da3c6c07380339f5601b478d8ea900fe00cc22c80fd1f6100ce03f8ea91f5600cc7d9806d1e3600ec73480fd1f62042c7d440339f5600b47d6836108363aa401c80ad073e48a47d5802d1f5a0d8420d8ea9007202b41cf80a70d5248241f8850519721abc33491b3075a01fc01d8e69013a012c0328cd919b63edc63685370b1e19cc7a680330cca066c03984911dd901ce025802d1f5a019401d8e69013a0d84019866500da3c6c9048cb9090a09cc7d38177019e01cc2738fae80e700ec734803322da477c0368f1b026e054c05d8e2b036e01ca067c32f063e0bc491f40a7805a3eb47d58ea9007202b48d983ad06c2106c03f803b1cd202740258065242a3e9c3398f4d0066029c1f887490cce06641398f90814f09ec01680a6815b00ec734802d1f5a0d8420d87390e7a48242a383f1242a3e9c13d80a784e631b203fc03b1cd236e4754809d005a3eb47d5841b00da3c6c7d48c6f034601fc7d984590d323ec201cc03b1cd23aa404e802d1f5a3eac20d806d1e36100c7d78fa9080a38ac01c8c6f0346057c7d9407f806a0b8c39e87410a8e1a1c67e911e807300ec734809d005a3eb420d806d1e3600e40d58d0d01fa04dc7768fb102e20ebc22c870b019e1a7a036cfaf00da05bc0168fad007639a47d48035015a01fc1d683d3078a36e47d5809500a647bc4b54099881e4a6c040407f807639a47d4803500da00b47d6807f1dda027c09c848f02f202f203fc0ad1f5201b40b7802d1f5a00ec7348cdd086613440768e2b00fe025404c8db91f2e00e40888d0504aa041a03fc433015a01fc75480eb014d03b620280ec814f134401d8e691f5200d40168fad00da10740b784b500ca36e40228215237e04dc8f78d7700a612846378443074501fe056843309da134401d8e691f5200d40168fad00da10740b78065013a1c3405386f9026e38ac22d8fab0746007400c812d00fe4b3403e410782ae4722056cfb11f5200b47d6803b1cd201b40c38eed03fa019420e816f014a36e40568259020e12146bb915116ea0eec7da830b02fa344c0b341fd805a3eb40328fa900da10740b780a51b720d741d683c9244a3eaa083c02d1f5a01947d4806d083a05bc7d880a51b7213540fe875f05a20eb4083846a85a33ec401d8e69005a3eb40368fa9030e3bb420e835d015a0964260877524122c5c1f74259896a00b466e84550dc23eac1d183a906ca1bdc250914883fb00b47d680651f5201b420e816f014a36e41ae872f0ee60fbc2608403020e10ba0c3c09f0272123c38581798d4646c2083c3c907a63eac22a8fb0815b00ec0be8106814f1014625406d80da047a052c045077a02548a2813a80df027c776406d9f663ebc036843309c23eba036c02d1f5a01b47d5841b009601947d48faf07a60f446dc8fb5012a4a3c33e806f0e8901b67d784e1252d00b608f8faf250202b471580a71e3600ec73481411f5e3ea401a811f00da100c0168db918de0292056c1871f5e029c78d806d023d029e08f80ad1c563ebc20680a6815b047c07e80ad075a30fc63740ad8076047c73481791dda04f407e8db91f5200d40528403015905e602f811f007639a40738ea9013a13947d981791f5e07f47d588db08b61be404780fd1b7107f6940811e8347340422d86b10e820b8a0c3c40d1f5d057e274843082a343c47d9411f80761142085d1b721fe078a056c03b1cd23bb409e8db9011e3ea43508faf1f62029e2778430805b100c1f1840d005a3ea4715868d0d1e477c02f8091233a1b340568eed24f2029a056c03b1cd2118404f925b023e2d0c8f38412814f029c24e8538814f3eac0258fb311b605bc937406d80da36e41e9842e80db00ec734809500da1a0c36680a7026e05048d78e2a814f10c426884e1030e05bc7d9406d812a00ec734802700a60eb4217402d807639a4201840d005a38aa01dc2fb00da00ec75480a7225a))) (q (ReplayFast.packedGroup 6 0x3e2d18563001d06d62d5856b06ea36d20a9c153239906ae30190e31596192413e81b30e2e335c12f41a3a60201aa0cec6132221066e2be9110832f06cc05a8cfb00d5063648881811059022e305808a830f324435f413b877a04ea073c60501cd06162f982a28307040419941798b5e0e420bbc4af0f5505c619286d904d21b8a0b7c4b1046608d40a741658bfe1d9a0afc735036604620abc5a50871054e2be854d228216e48af4151873601aa0a3c0930575051630192cb0376358a0a0cf010b4d04b630585671aa1048609085b303920a141218603025a0ad40a0814720cd04b638286ff0c921c940a2875c824307242d986030dde1bcc37891150e520ad4157875d0bbe050c324411f88520ae48a58958823344b479e85e6822f09a47524111850206ec92a8488821b16b4490410b9cea18ac745410783662222082cdc70c56375207ec28b124103ee0e1828b041a3a7c36e40cd819a26e2076c57d030903ae2d586010eb103a6074841d084a4242074d08d083e4272073c60b179103968008f7303fe3792071c4b30b6a1d6206ad1f711f2238c0e4891a81a307044c18a1303762a2a067c0ff1ee103360df8ae281932d845f6818111bd02f6060920481770c1c10f83270605029e16385b708ea03145d18a43013b01f42e74099802a1df2048c31100f6059476f408b872a141c29e40898cde2b9a03fcde503f24002039cddb1bc901be2d583bd1b69014630190fa80230054788400f8b7e0a2c1aa400b801e004403780730016484401385ab00a2175c3d3851c80a316ac38f4027850a0a0447e401183aa01bc039800b0b56003c008921d132a0a2c4288e53231a21144ce84ad0b21004647688e0801f0704005c06f00e6075414a88d900fe01442c3858d0a5a002c00882ef056e003c78a80f101ca03ec7318ea11b5a009c30384650c3a1f1c396833924d62d42013c09d004e0eb406885470d06014c044808b0eda03541e38f5a801f01bc03980510b1a002c46c800e802323640ea82951eae003e3a183390e4a1c9c37f87bf0c3a17643038d9d016a0ac4536400b80a216341d685870a5a01fc46c807300de075414a8099014e02ec177800b1b5a0244944867d0cfe463c399800f1d420b5406f8f4b1cc607a40088e971eb1003e1d692890cfe1ccc33e81c5262e003c1bf8f58812300ac7ac400b8e86002c0de88ef038e2422005c3ad017605f429684610016041416a8091012a4a240f2867f1cce1ccc7cf83c71f321b3c7cd40919b2236dc0cb81e90daa1ccc6e783ad078e37243678dca8017002c04880950306373c6c5815d007e10a4040400b875a02ec06f852d001602f40648d971bae372c2a286d11b6e1abc0cb916103d10326296928903ca19f40e280c90a8a404c3688ebe81933a9c3688f9a817b14b42a185491bae07947d2400b875a02ec06f852d017a365c0b5800b1b960f1c6e740bd81be0eb4296928903ca19f40e280c9017a0f1c2a48f9e8193108c36881db1d6902f6944867f0e6619f40e290051d6e4c3c98b40bb8a5a07547ab8dc7012a079400e85450a9240047fa842303b63fca053c17d08c2075415b860905de18747ab810d0f861d0c05a86771a9e42f44d0409980a2163446c829507aa3fe403f84610665014603f88d900e601bc0ea82951eca3ffc696874305de0adc05380cf00a202ec75e80bd01ea026473840bd83aa326c0f68461244d02ee16a80e9193502660de817d0a5a11846f580c9013a105408286a90d5e01348b69161013202f430e80bb0f86268492981b503d2082a05ec6070d2616bc4fa4051856e34b47ff81d51eca11844778909127a071c0288dd501ea03a47388ebd013a1054354916d12ca181c92c8099828602f2028c17d056e3ffc0268095013201440828ebd0cfa02d40b581c523120334303829d19e1033e039829511b201bc0ea8f650e860ce439387bf0c3a181c3948677217a27d2053c1d51eca029c19c87270f7e18743028a0d20a62a12053c2b7014e033c4be893d01c5033e0ea8f65019e28340dd8a84819f3ffc6ea80f51ce203a475e84150d5245b404e81d51eca34b430280bb03c238dc6ce8070817716bc08c814324b1029e0be8fff03aa3d94230804d008a025404c81051d7a02d40b580a703ba09c47eb80630176033c4d08a850b5e038e302871e819f06640dd8a0d0c0a159474e8cf10f8641042f18795097102ee4be893d0f9618142e1873e814f013464d8fa312fa0bcc302867481330adc16a825d1f4501fe46c806f00e63c94690407380de37ac043800705de117414a856911b234542b480070aee246c2d780730c921c1418c407383aa3d5c7298829095a46344b6406f80de01cc4bb88f480e70a544ab81d501fe21447ab82ef00de331c845809900fe01ca04cc6d31bd619248688acb00761cb43798705041e254c3a3875d04860ad4152831302820bfc185884b11a901fe04c856d00fe394c420407f895a46344b8406f852a07544ab80ff10a221948458deb00de029c4ab829500fe286c4ab82951eae0bbc05d8a47258231da05dc98f08fe3d8426882b7075a14b405d84ad08de1d8c8b080cf231a29e2067d2c113461b7468e8206817702b47298868815b4b040ce40a792ae075407f829510a201bc8458deb00fe026644b8e5311a901fe663869280df0a540ea895701fe) (q (ReplayFast.packedGroup 6 0x44623d82b912e6029c5a7828b058a2b640f0865901da2f6453d8111038639b40da8b1b259a2e620f0ca7b05722f4c4b98579014e2d3c03783ad0866132c6bd90ad215e07842be8bd8858b01bc1d68fb905d610cc8214105820a3742161c30b1b190ae65dc8bdd0f462f7a037c06f17c2119c5dc406f88c225cc15c8bd90ae6029c5a7806f14f50ae64b98461014e2d3c15c8ad91772118c5e9865901da2f740078bde85733ee45e98463177101be14581c300de03ea088ca7b056e0ae423d8299065e144c50181c912e60a540ea856b126e04440378f6085731b2c5f041518b5e06040a8424186c60dac2ab423f8ada2e120e3d141044a0ae20dec613201505e605a809082a348d4832414d94ca21a403489a480cb005479d82c50b4d018e6b2859a80c329241a58a3880bf05343de82c31046018400a805f0f361efc0a5405f8c7201840de832f002617fc032805f00c6168c40f859f0bae178c3f481c70f7a1f1c37686ff0e5a05e43f987fb056232b43c082af028606cc0a887de83af18e425e41bd80c2075c0de80610c0e20520ebc809047e09043de8823061a018416587990e9e019402f80630c72168c2cf80150bae207c0eb865d10361234407839b212a1f7a0ebc1d71805090603082cb0f7a0c7440f879900c601942d1859f09fa018448986ff0dda090418d87ec8483017c0318240863b018416587bd0dfe1bb402f80630ffa20743f885af151e2bcc0cb8240863739243f5423f90121ef411f82c38b561e643408061151e482c3f241d783ae0e0211fc7bd103e208c3cc87110dfe018403280630b460c6c2cf88210bc61fec3f48d3b0912200c3f98641054a1b64110823b915a1ba20a6c061002a052e008862080c30df4404814b00c21fca0a5c7e9029606ec3fd414b87321fec301828500be018c0bc86f10e520ce4377911504760ad42ef8143047d01860a5881b068a1f7c1618819095a0184032805f102a10dc24b87710d8a1f440a6414b868a1f7c1be82c300c2019402f8819101206040a5843710290b0e1cc882706fa202418e865910360b0c0c086c30e5632b43f4431d86f6200c1848345063a0dcc40d431d86f6200c1848399104e0d141c08d8d259a0c74259880e87330d143ef437387024804865837306390dee1a287df104e0e6440d869d016a0dea1ccc39905861af48f88d3b0ff50e661be8808872318046a34345868a209a11fc05f00c608fa1a2c37d1e660d1211fc5af047d0d161a28077068a017c03188090fe6200c1cc87fa868b0e6c96b834486f70dec3fd43459036203c030806500be206440a848d068a12520ebc06500be18fc64381d7072231220ebc63f00f6350c13983fd03ad0e6669d87150de205e21cac473014d0e461fa913a870345f4643437d86f2209a1bdc5c71a750de623d80a686e712c425787dc86cb144c30c800a86c316cc11386cb000e48445418361095229ec896846103823f421b0c36114f618ec3304361a25a1184483435d8b5e26821aacd330591096612c8a8286870ad497b433380423b74906412f825e0082195c2af150500f601e83da864f37fc1cd8f68863f431c5e44319834a3b92183ce2f1b1e07e471a412f825e443211ac23511a10bee1d183ab0b0243da179c1c30aba1b22171ca1d1469029e17680a680a316bc02842d18b561a9a15cc3fb24a1056614083c0814f196c69540118572029c230801500220ffc0ac81a3036609541a182d084ab290c799809c82b305642d18d8482b3029c230801504a90046053846102b2181c00a80110bbe0d9c64c8e9519e1056623382b908c205645c082bb82e6290c8dd415982b234644698f1282b30564224912d0bf60aea16ac64b235a13da04ecba3058e16dc062912d01390ae60538461002a308c05a82d5151e146c17184650c0e0ae467881b30536068c58f8be3174644b415085b3140d0b8e05380b5002a146c32184610b562f041a18967148605144fb42d5984602d405380150c720b542d292590a36353216ac2d50c72308c05a80a7002a168c92c851b11010b5631c8c23016a029c2308015034606cc15c85a305a3059453842b988ca181c3bd8a828547110421f896f03450976173834084ab114405a851b14e1029e0538f3304a9029e053825d04aa118400a85ff0546181c233861d0f7a1eec3c382b911ba1fdc65f82970366052445482bb889217cc2f684510852047c62986f4857312b45ef84ad002a181c30e87bd0f0e32fc0d9814908c2114423382b9023e276c52742b988c2181c22880150c3a1ef4224843f0f7614041508a7b249e3e7449542a3814e097423080150546140415c84ad1dde2e8c30e87bd0f76114453492111f3a27c41508b0a8573029c430924f1069029e12e825505720aec45b88b90956029c40242bb896612b45c680a717690ae612e825508c2181c15c81490366114405a8833058a35743ec42b9814e27ca151c8bb095a2eda149c64711d9095612a898504bb11848964259a4722c7a12ace530525090e4c28367002a3d1c1f59166846b12dc463421998461de20c6c18d123108566668dde8417317458f42039dd2253a09cd191027248e20feca8f002a32fa0f2c2990faa2bca0f0c28b1dd216ac26987ac83bb180463141db8e9a1a2a0e3c0070c3906fe1458856837b005430e41b789fe4cac0e1855d164d) (ReplayFast.packedGroup 6 0x19aa106c3550e1d0826060890a83a70a6430489ab036601ac00a8ecf19f5068600380a482eb18ec33c41478b5e06ec5654141887e3152071c2b919cd01862d5835c804f185407184c30c3201842db814702961ef437f80270a12242c0d982b5016a0b1c030c06101c6142430a82a5121606cc981811b044e009c0a5800715e21f0c33b85af014a227441982811241046e07186410a12185415285fd0236040c456411b81c6142430a82a5121606cc9818027000e050408d8f331e261d94052411b8282185407180270a12242c0d982a52606001c08d80770739050607186410a12185415285fd121616dc9818140828f3234799865e828310fc2e7804115e201f208dcf130149040e0e782a68127024c93240e3804e142430a814b0f7a1bfc48581b30206046c15782b5052e02d498182c702961ef437f81b318ba001c4c980e28237142448581cf020606cc013814b0f7a1bfc456811b0c6e18fc049814b0f7a1bfc62e8707085a001c0b241039186040a08dc5090c2a31ac2fe410380c2009c0a587bd0dfe142448581b3020631ac3f1861510ea113c2f98c532226447421941038022009c0a587bd0dfe142448581b318ba18544c9810305ee3ccc58a410398d64c0a030c0270a1218540a587bd0dfe001c6288c470b420184729890b0366317415782972606038e38380a480c3311c32a857f054a218c3dc8e53128d009e0138c51234a3c4c0088007151e18e4030899919d2394c4224061804e052c003894b00c20b9c0e94061951e18e4628814b0f7e17fc51e80e31ca6216a013c5091216052c3e18677000e018408180270a12352c083c1cf1141009e01389a68207270c284890b000e040c21f8f0b2282089c0a08e810b4d040e4e18a8300c21424485814b0f8a1dfc3e18677000e040c73e833f01560504013c5af004e174a081c50902961f143bf806113862a0c3df85ff02060cfc05581410b5e009c64c834f1fca1d62055c37d150501861978509121606cc0a587c30cee494c3de87690f76001c2ff80ab0cba0dec2dc830d24ca051c64c8a8f25ee26cc0028a710ff2243c52b810700c2299c3038209041a0cc421b83e921920684146811b17aa1da43a78f1d081205d41b7837706810dee1bd801107010dee284890b06f602ac0d9814b0f7a1bb4547859702e20e0e48789a70a2e28e21c0c0070b4d0dee30a887481571424485861502961f143bf8a83138602ac1bd8875067e0df653984d886f72a0c05589c30a12242c0a587c50efe073c1bd84d908023a021bdc0ab08562a0c25a833f225a10f4250844f187e0b9c07b885314ad02ae4e18a830a1218540a587c50efe0dec6a58f31073615bc04988ad257a02ac26b913f067e3c0426c437b93862a0c284890b0c2a052c3de85ff10ea4a941b992fd0b5e1e04254901b12090506284890b0c2a2a0c4e1814106e7266c04c83728283001c1cd84f902810dce43a899c86d7052c3de85ff0f0218ec083414b800e052a1b0c36113c50d8e0ea8148869f001c2348d20814b05942ea85df23d5017e02f80a4868b017c887434180be461a18dc05f1a0d0b8602f866485b3017c3a241ef80be199a0e9c1ef0afe142418d81d30a461944317864d23a2211c0d980070c2a153c13d8bf11eea47d41a78da512ae262c48688f505fa24ba0e9c5090afe148c32a86151a6a074c16c827b0a9d074e284857f108e18548e882a505c207b40e9847902110c6e2bf83410a120c6a1a0c57f0682314470d903f208e152c2bf8c51075a142428983c91bc6298c8e8903123f238fc4c3826f1b490d061a0857f18a2142430a854f1706386c1a283c521ea298c8e8826b23f209c46268d1b142d0d162bf904686830d042de85090afe314400891d11e2633e21a0c57f1706411c1e2801120950c8e95989d5051623da18ec1c3129d0c6e0f79158858b40c49239036857303e442942299dd2070c7f142079a462ea2037c299050a19c4665806e83d322b422441e1a632179a0acc1bb02b106d60c58836825b0e0c80841119c92176a048c0910e463942037d2992171013e4b9806f17c2013c5bd832117b229ec0838ad90532070c2b68ca717bd041e0378be1009e2dec08388af169d041e53d810717ba04445ec84ff12e615b42d586b705161e9a088c06f17c2013c1908b7a820f013c5bd806f25b22f82037ca7b009e2dec03780b51b3901be0838015056a1c143e3806e820f041c80b8a02820f041c2bb8972820f041c5ec804f16f614344568db0820f4a9c25d897280df3bbc30e404f80de25cc0888be10af618843de8787009e2f6453d81c3197e2f7a027c97302222f842bd806f0c421ef437f804f020e06cc7248a7a820f04444448be0809f04445f083ad020e013c2c58228809f25cc0888be10af601bc31087bd0dfe29ec0d98c5d1636041c5ee8ad9025a2d3c145804e825b0b9c36c83250e260d02027c05f12e604445f0857b00de18843e19253041a013c3de86ff18ba18143dd875b0f2a205c6ba8d830cea178c2f2816d06464a1c5dc89c1025a1094894410795b21854296811117c2041c0da8888820f2d3c53d8973051604445f0857b00de18843e3872d0f86494c3de86ff195a49040b68107033f081c62e819f064613cc0f441b5836625cc0888be10af601bc31087bd0dfe0b9c53d8c5d163635e436c83250e25))))) (q (q (q (ReplayFast.packedGroup 6 0x2b9446b86090962409a0abc15705962f9215dc15724860b2c30c80c30bce132443b80870856163485841579e66197418682b70596005457282990c1248ac67881b3016a055c0a442b785962a2a146c4a109c61332086c10d00dd09fe429806e8473158403740fb8ada03ea10dc1c3043502ae05980aa82e305c403b4091812208e213ec5b30d690956259823f802a0cc211dc47504a907760e48756833b00540d18df919f5040e081823a83370c24601416983863a7a0afc66b0291041e0e8810682af4334924411f823e49aa0a9d22b151504862df8bf6815b21c45f7406f82be2e1c037815702a6055c52b819b129e05a432c806f1a822e1455d8473014e2cdc73990dd015a0e34454812113c5066e0cd8169113e055a0cdc15f170e055c174894f14ae066c5c28b37038606742ac85ab05163a7c63b419d82ae06740b4419b82ae05a4309819a82d3295c0af816902ae07741bc8b3482d305a40ab823f0c960db211fc16902ae08fc630827c847f08fc13ec1dd166d08fe5bf8157129e156411f8b8502d201bc6a0865b06a2437c77484b110fa14bc453423f82ae08fc0b441dd82be2e1c0b4815703ba08fe2be823d88f606f20eec1dd129e2e1410dc5ab05163a7c2b68c7683bb01bc0ab81b3239a08f2048c0b5012105a60ab837902d22cda0b9c1dd195905a652b8abb05322dfc0ab8d4102e622a410d81691cca12a496b804e82d32dfc52b81731152086c0b4823d863a2e120b4cabb05322dfc0b4806f02ae35048e6857d0a1206cc73284af240a2dba10dc5ad23760e6c5b7417382e6168c5c441738c06350491a87251e0a253a0b4cb8702bf295c5c485a302d22aec0af8d410d2a1e5472e894e82d32e24282817302be14b403781571a82295c301894f1a2e158c2d181d702d219243d2820f0e0a173413e828b166e0c341a8825f036626420eec1dd0e4905ce0b989e3050a0cbc0af852d1a82171468b894f0ac61e1414a8d3082e72cdc1bc815682bf057c02784ad095222a47998b7e82bf055c0af84732259057e0ab8b7f087a12c483188a8815b1904161406f94ae057c59b86550c9a02b45c286511806278c1cf81730caa19340568b850ca2300c4f182850b6e2dbc5c486031a820bf48678e4915fa22a488a806f22e6080e094804e82e7195432680ad170a194460189e3050a16dc5b78b890c0616846a08abb129e06ec0b9835f054a22a413f823d0bca013c25590d30816247c10d8746815b080c4f1815f166e08fc056427f84fe19542d086db055e0c4c381907d05fd08fe2b6894e840735042dd823f051a4394101428d929e16ec0af856d1ad21e1c3d28b37037e2dba11fc1570b7635045b78473129e3ba4255820da25a013a0afc15f1711067e2b6852e82bf055c176865102ae067c5c2862f170e057c2b1894e833f067c0ab83370ab20adc4a7419f841a253c146856315f60aec0cf85b9047d0aee2db823e833f277c0cf8ab714aa3f1438186f102ae029c5b58159114a11cc03b428d841a055c2ac82ed18d108360af820c80d301a419e415f8b6e1954328864d1806253c0ab80a70b42350452b89e316de180c14082c902bd08364a7819f170a295c8308aba833f253c0cf85b9133e2e1432a81570b7631842ac82e9014e118432885a11a820a3415d8b6d041a2df215dc15718c215641a88afd056f14bc52b428d872a055a0cfc94f02ae0d440b9cb8914ae2bf449d89e282bf11cc5bf4157971617fc6a0801502be0f040ab878125921ef40a58ae882af2e2c0ab815f02e62e1423a82ba82e735040b6c6cb029607743de415f94ae2e2c0af83b11709057e0af8b8b02ae295c3238015171205cc0098b37056e052c3de87c30f8e253c37f92530cee1cb41458cad2482173474e816d033e23fc68b4173832e2aec0a5894f0f7a1bfc0b981b3037601ac1cd89e282e705c44c8415f9716295c00a9323115212b40af804e82af05cc1b081570fea0e6c525415782ae2e141b08b8b002a0a341cd806b002206cc0e78f3b115a34da146cb8b002a055c5c2817311460b1c05a8011051a3cea1b0c157170a05cc5c5836102961ef43df86ff07860f1445183a1058e02d41cf82b4878b191c00a85ff00ee0f241e280c102ea3e0c9838b1e879301ac9838af4878b03047c181b318ba046457b43c382e62a0c3fa84a90506293a1b0c157170a2e2c00a8abb14ae065e91581971a9d05ce5c58173002a17fc6a091bb0f020d820b9c157170a2e2c2ff8d4107820f0c55c814b0f7a1bfc3c081730ade02d4146834287872a3c00a8d41259248ac6a78fd902e50f0600a85ff1a82168c0eb8361a4b21ef4304814b1575055e5c58d410d96052c3de81dd07822e2c1b086cb02961ef43cc8787002a2dfc5c484b102ae22a21e0cb8b0d96052c3de85130bfe35045b4878111463c2c21e8ef88763493c4a743a1909227721cfc1bb129d02f62c580bc85730a547ab41a18f02190c31c81a1151d04463de86ff0f7e17fc15c917302210e6697b8c5d08590e0627f8d0e86fb1acc32181b686f716b426e437790d21ea4443436f8a7640d2067c1d5019d0d7631d91bc86ab17fc92b814a869f0c3c30f91e0860309bc180433f804e162a198c5ad01490bde97b8e091351071e21e81c68573392462e8a94846b08d445e42978dfe18f462e924a8417082c541428d8366) (ReplayFast.packedGroup 6 0x48e40d98178805b02f4004c00900ae11dc64085ed24be196480383d68013015c7ee805708ee029c640843f0bda10d492f92db06420024062802d1a5e18c47e3865300aa0a8489b91db237200ea02ac06d009e18ec05a80a900aa02cc43b886f0c060c5427f88bf15c2070c491405580da1324027805f00fa01547b7820701a101f619684c900fa3864815407d865a40ac7b781c3222d01b6027863b087612a478080a109b61acc287405f83660cb431d805f2056265c48f405f9a460156196902b1dfa007444d8e19022a0b8a016c05724be031423b92db0992013c31d8c81087e17ec2fb85f30bda02d419080f500aa18b41ee8653091601b402f81eb005a09940d881b300fa36fc26d897f123e243a03ec04f0c7602cc11a8877056a12b4382839080db2734138826480bf015c23b8c810bda0154245925f01ea10fc1ee80df01e2031405392db0992013c31d85fb0bee17cc05a832100120cb40f5802d04ca06c40d987b3016608d443b84ad05a1015602b925f01ea037c0788477014e4b6c2648c810be602d4190800908060eb42ac85810c4e261403e88950cae122c1e38d9b0132089c1c6832d015201b40bd821d019601543d08d23045a093c1838e191c850156201871b04f209ac70380551f0a3e247bc8f191efe106c02f405581560152065c32d1c2a37bc6d088f31c0102ae04a91f3005219f433f82d90e6603a420d8ca520f501567948f231b523d2402a8f348133015c92f914b226d01f6264804f0c7616842dd81d500c202cc54780d11c1a4ba478c4061923e3fac06a405780ae394c055918d009e002423c8d9d089202d421a80610b4216dc2dd807d118a37ac31d87b70f9a19243ac876f23e21c1404c80d301960ad406681c90a2a41a44fc40cb8d4e144406580cd0c1e27e2069ca8310d228dc8cb8a6e81971f343538511019a285c14c87f681332fd454488d516464984508407d809e18ec06540619b3a02d402b80ab001201f403080992136121c00a8cf081330184004805700fa1b2c7298d9d018a036c8ed83e3015611e42248435016a463402784a901320fb4249876b222a381204cc07d231a013c25480611b3a036c05a863b001200540cb8099135e051448b406180fa367402b8a83231a394c78085ff018a036c8ed83e308f211242fb85ed086a013c0598ed300c216bc1b98f8280fb2a4403e918d1ca6015c4628d9d018a036c8ed83e308f2112421a80b5009e034c0718d570925038e02b918d10d901f6729807c81b7122c2868479089210d46ce80b500ae394c055918d009e18ec00480db0d9632a4008801501422b941a48cc125ed036e6f5804f0c760c7c4628bff11922fe428090d9017f2a4414d8b2c80af394c238926b00ae02fc286811e817f02ac2148009023a0cb41778193205102ae729918d015611c4935811f2546224c3a840aba31a013c31d8009015616842db80bf01971b2c008801501421baa05fd18d118a002405585b70b42013c31d8479089237ac21a875917f22a445e48bff15d6140483440aba31a013c31d80ab118a21b403e84791b3a03142458449112610d48ed83e309261dbc8458deb0f6d02ae0048ca90d9617fc8c6804f0c76004400a861b0f7e01f40508d9d0916224c792875880fb11e404e406d809e21dc059823510de1d5c0e184ad0b561ea44984067a3961334213403982320e0c547400988f211246ce80c517464634729809d001201f470385cf25220db400582e70072036c194929e80af2e8c931403b88f22e8c8c68e531026173a004c479174646342dd8be90156015c23c8ba3231a16ec2e78067244e394c6ce80bf08920a84099809d018a02d4214840d0756002401d82e710f100261b6823d0ca61564879800906322ea2004c2eb0b8a1324027863b0bf617dc8e7827504e61c6c0d9800900da136c0658bce801300742e2897f019600245fd807303f23bd42478ffc80db01b448f890901962a3a055c05708f22e8c8c685bb0b9e019c9138d9d089217ec1508e53013a17dc2f985ed016a07b462991cf082210a405592d90077013c31d8deb1192202c1bb87590f6e00ec88a86c31ad60962055c2e706520d3202bc4790b762e8c8c68d9d089217ec15085f30bda02d402785ff000e052c3de87bf0dfe314c208842904b21df40ba92f70b4648e45884001853e19cc000805702ae02ac04eca43013902ae0ab800100ae0b1c0558475086502ae0379113187e038a032c0150c421ef437f8e09056e20f44a1818924b1000602b829f0366000488e8475016a44b400880648003004c0ab8015053e06cc30c81350a1632a430e87bd0f8a1bfc3bf81a9061a47442c580010a1647442dc843f003e10ac037844f03d2195c23080f910a630fc2a08c6b051a02aa0d4c13522820a7a09ac6190856005414f81b300de32a430e87bd0f7e1bfc09a83a30992013c2ff8f3f016639248b98ac8826b01bc31f843d225a179c32290f901f206a430b88530a8220e202bc1571186004c1878057053e3ccc0c580c300ee2d944b08225050604d202bc157053e06cc0378f330736249403b8057150648ac56f405780ae44cc23486eb0952013c08c89a72036464a02bc2f708d2015a14fc15700d64b3c14f8cb0856f176430482af1459055e00982cb0c32055c15b808715ca0344915415785760b2c037815708d2)) (q (ReplayFast.packedGroup 6 0x1c0458157001a013c5098a8b03760462006c14b0f7e001c8a985ff095a00343ac408b80aa00ec0624055807601540038a8b08ea022c00a80111786181c30d87bd0dfe024c34d818305ce02c476b8ae48127005400880071786181c30d87c30f2a1ef446b8bf7002644045d3800900de48f426289f309f22fca045c00711ae2fdc00a830d0612004c59280111786188461287bd0f7602d43b491210896013c4f9836b086a045424b859301990156008800711ae00545fb8be522a62d2201dc047000e2fdc7998be5007601540ab8ae521aa1ef43b48009000e022c5d34055800e3ccc5f2804f09522fdc2d1836a8077001c5fb85a31516015426880930296488c3de8b250dfe1c4405e828700763a0a049c1570012001c02a8015031e06cc059408b814e2f0a02ac61900160154009814b0f8e1cb43de87110dfe001c0238b5b151632b401d817d164a1b5c18880b5056a06cc08b8d2480ab004c0a587c30cee001c00a8047174e06fc5ad40478116011c268805500ee00542ff8dd3131a23dc42185a90cf642543de86090296248a045c98d011600040a587c30cee015406a809900de2bbc4c4408b931a005402385ff0012004431087bd12be12bc0eb40758252024a02ac0d5121e0154000814b0f7a1bfc045893080ab01d44878055008e002400a806b0c4206cc3de87c51e76046437f87690efe013c62e882f03b624a203ac90f00aa011c268846108d2119403781a3001200540d989d9014a00242d6895080ab394c02a806b0366243c023800102961ef437f8c5d124e12bc11f40558c32002402a4047808e035403a80578012186402b407581b6011c0a587bd0bfe01d42e5890080eb01d40a481b301aa011c0a587bd0dfe1efc2ff82af056a177c05a866d12aa492423a8c710546013c465835c81b701d442140c78b16457a049c30b256a0b4a045cc5d036606740354047808e01d6799897a808f011c009890f018e01d4004808b031d01d6037829f0aea01d2023c013008e03540498107031d03560038982818f03540ab408b8366022c0e982551059022e48081d31229011e0038a83008e25d203ac1b32456248a023c1d31231001e2ff80750d96052c3df8007087a022a003c6cb008e001c785814881173b0c027400780ea16c4003814b0f7a1e1c0d9851f06ea01bc1c4851d0bc6397c37f8831065501d603a82cb02961ef43c38569008e063c0d98cbf176101d63658075008e2ec203dc0b524d101d60238a670a0201d40238b0902961ef43dd8047210e3e7203cc5e7009d01d602385690026052c3de878700f232fc0d981490506036c0238013029601e42b487bd0f0e32fc0d98c7b00ea1f0c3ca87bb009e00dc28086390ad2011c2ff8b93101a299c7628bad086e06e43aa84c50b7e0a74045834480eb052400982a50c82185403d8075168101ee4a285fc80eb0a9c0a4814b0f8e1cb418480c7217e01d40b3817d195a257a03cc0470026052c3de8a8f02d2256a023c0db008e00243658103008e036c03c821f18e501e606d804706121b2c074814b0f7a16ec03d81b30aaa02d489585e7089e173c2208079025d01ee06d85bb008e190418486cb054a002400385130c32099c60d8079044242fc64e844901ee498c03786f701f20ea403d41038b760c24320810304923a92081c4170832381c682843280f716141624047801201bc07486cb02961eec3ad87bd0f321bfc3c3800701b6089c03d81030c8e0dc447681b30396044c2808503023a179c0f08cb7002202d41f182b10bb20a740e680470096117c400411d8d96052c3de80e900f61bfc98241138d96052c3de86ff01d22cac91c80b50bce01ea081c10300220d1c6b84103a266002403784671ae101ee03d913102d901ee07486cb02961ef437f807b18ba070c38880db0076013c3dd84ad02060334365814b0f7a03a438886ff01b600ec45e4103809e12b4280883e80f703a408181c301b61b2c0a587bd00f644c408e892d0b4a044a08ec04f095a20ba089c3550d95040e365800701d2004489882931ae101ee2dd807b020644ac2e7410380f60c442dd80b50aaa06cc36f40e98d96052c3de878703fa06cc3cc8a8f0b4a036c28085030c721efc0748a8310d612c407540e98d96052c3de878703fa06cc3cc8a8f0b4a036c28085030bfe1694435835d01c7149402740db86ca0b2c0a587bd0f0e001c06d81c1197d036e1b282cb05ce1f9c1b282cb0a26186400381d51ee2163406ac00909f5034e1e6804e819b181c19d40cb86ea3a3c0378d29009d03160048362817b2a2c509893b130502ce0a98ae480bb0c3c326864b00ba02cc12f818b04e60d4a059c30f00ba1c0403d85f301662e6c038405d861e062c05e864b031618fc3208f33061e04dc197835304ee0d3c263807b07fa01746088397183230546178c2723da01243bb8c3a80bb062c31f8641061e192c1a9834f049a3ccc130835724322d94027864d00ba03d40b0810f244204c48c58301188e044c9078fef051220ea05ec251248a058a059c63f07fa0b92055c0ab1ab6053a055c647046e35ac36086c3222a1cac15a816f067102a630187cc814f013c43b8190814316e418482a5039e08845d48e9a81330a94320810280fb10dc305838080db339c1ed806e80bf11cc7988e0280af0cfc2e040558002009c05e403b98ba) (q (ReplayFast.packedGroup 6 0x1714729842b0a5a162c11c90b48027080c0cb8013009e17dc1b485b912de14a20cbc203032d0536099816f0299082e10588d303b9082e0a4858b047207742dc811f0b8a362464241dd8416161c2ad81dd0d56047c2e28d888417000408e80cd02921f44179801483bb052400087d103b9082672e80cc83bb077400a41fd814a0ac20eec1dd004d053648f814c83db00040e1801483d7003422541e9815a12dc05840d7895212ac06b41e1801a34da0edc3ad06fd014e1d6805280b30eb402c4111875a0442083c3ad020d01be1c3806e83a70e2c03741cf876601ba0e6c3b700dd07261de806e838f0efc03741bf875e01ba0d8c3bb00dd06a61c7806e8347118c03741a18af201ba0cec48507f9013e251804e832f12940274193894e013a0c7c3f7009d062e24d804e825704ac02741898c7e013a092c30b024905ee25488aa82f306041bd4169809e3cc42b7816924c503560b7817902b203520bccf3302dd05d625780d482e31d746558c6682df05bc03584ad01c505be05684b100d505b62b5806e82d316ec00484332209059e737803882cb0dd40374163877201ba052c29b05320292049c3dd012505865419277163d0496156812482bf002403340918b4a024405681b315960566254815282af00e403783751e0e054e141804e829f354c32f40ab830202aa000c00117f102fe00080be819f0004067414d800205320a5c001063d032600080c8829300045fe40ff800203fa0a2c0010f8104de00087b0826b0004467413380022302098c001211504be0008e98825300044ab412780024bca090c00125fd047e000920e823b00045d2411b80023fb208cc0011ed1045e00088c8822700044124111800211b2083c00108dd040e0008a6e81fb000456340e9800227b206dc00114c9035e0008b9e81ab00044bc40cd8002263a063c001141103160008b60817b00045d940b380022cb2058c001179102b60008bec814f000458340a580022a82045c001113101d6000892e80d7000446f406780022572032c00113f1017600089a480af000447a4055800221a2023c0011bfd00ee0008326807300045ff402d80022baa013c001143500560008a908027049c0274011824202b2006c43d009d001e1458aae8003001c00080270002052c3de879900aa001c00a8047001a08240d98013005a00e401d80110166029c7738067153a05045949033165500e60068007005a000410481b302961ef400986ed002a00e2016c04f0002001c0068209036601540098619005a052c3de86ff04161efc2ff839902e9004e0068057000100360008013000e186402e800d0db23904095815f1cfa069c93880211d0e16e4063400d80ba00040a587bd0dfe01540038015008e17fc899800d0076057c04580111dce06cc10580a7153a48d444180b0801b01740038889000e00340e3405d80ca0d9c02a89850002052c3de86ff000e00540af80110dd606cc02e406580020974009405d8116240c1a140018026015400380150c320004004806b036602f405280750022185c75587bd0dfe019402e8c6b0a1a030445685fc814b001c000800900d602f40d98055002a186405280770022185c3108875022201d2052c001231a02f47de80070002002403581b300aa0e7478980a4817b001c0008055002a46942bf8011017a463412184c908f242da05ece53000102ce83a896e80eb005475587c30cee2a3c03a8c5f14c1029600a9259014a3262058c5ff01ae1e02053c14b0f8619dc00a8a8f014e01d682c92d480af004c02a800700ee1b64192839b2382091403540138c32015400980070cbe01d405880b300ae16e403581b302961ef42ff829703420e3444140b38b72186432f801302961ef437f87bf0bfe0b7c1cd804f00d606cc6468175041502c605885a316bd02c602a85a317d6004c0a587c70e5a011c65680750162060497340b18b5a168c1cd8bb0811701ac0d9839880eb0c8c11180bd0025015602a80070166009c00380b10c7e01d493280b302961f0c33b806b0366011c05385ad11a601bc07e8b5f15de2d7203acf13016601d40458323017b052c3e18677136101d60238007016202cc05e814b0f7a1bfc03581b31432269c8808c5d10aa01d44e3408b808e001c05980bd00d6052c3de86ed036617fc0458c99151e0d7c1c1817110d5022e059814b0f7a1bfc058800700d606cc0238c5d0912176401380c500ea2cac0458b28818b02cc058800700d639f40e392710db102f603581b3004e029a059c00700d606cc00a80b3159248ac53340b38162001c31f801324ca01ac0d98015008e02cc05e80111952186c3de86ed0dfe392443d8159137502f605880070c7e004c932806b0366005403a801119522a749158aa2816702c4003863f0026499403581b3008e17fc64c89a7145a2a3c1af90d510d61ef403a86ed070502c6003806b0366011c027836701663ccc45a80bd0b5a02c44da8a2c816316b405840bd95922ec43048bda8167001c027806b0366011c0a587bd0f32009c05380b3151e400c54640b3809e16b41b384ab016300540b240a782961ef43cc86ff1762299c5d68c5d1d3a3e4c584828b041e1b645a04093876a01ba045c5bf1199015600680068077002400082271e62046c1d4864507ee0502006c00900ae0002003c0070076235c02a8015008e) (ReplayFast.packedGroup 6 0x35c0f4812f002a180c3e680bd22320fa478e80b0806700b401f80330076054c0288015014a05bc08c812f0c0619243828079016a0acc0d992cf026a0002028c15300ae00ee01d816f248604da01dc03b008e05a408b403b805a00fc00a8603001a04bc32487051a6e07f2016c02d00a2002401d84330de9019e00485bb058e03ac0a09262807700cc03b802d00a2002408d8039002a089c0b782f107c630fc01d8359087e2e8c895818f016a03dc07081e91b36019c96781b300d3168c48f40678072180c000811700ce1f3476981cb0f1e095a01dc02d00760142033c603022e1d6476d8ed28077002401c807702de4a2c266803b01a606cc095896f010e38340004051808e046c01c802d002a00fc301807702de1f3488c80b1017a086402881e90321014603b816f0c06192438281e1043d00b603b816f007e0054013802d019a046c0284057807e015a031c6030029015e05e8027002a0334016806900d500fe0198615098600fc02b85b9002a16dc01c814702fa018c2578a83163e24ec0634057807e019c00485bb03aa015a033c137019a0054000812f1dd1018e0ba806680af0b9c101403f807e0b9c0318431001a015c6d8858d0135018e173803f00ae04740f4808d01ae029c01c83e9033a40f202bc033188e36ec0198c470ce600fc0198c470a12148c173842b006609fc61f85430072213405e92731d4500fe0198009007e4b3c075867305ce10cc13f403f80121634043803f05ce033a01fc0150012490c0b78087000200e43f780cc8067018c02b8033015e082c01f8065801210c2031c0af0066082c01f85b90756457c1e58ba280af17140578033041600fc00485b9061a047c02b807900c6201c2ee4063815e00cc105803f001a01e40048047023e00e428681b303a2018c44280a080c702d40a48505015e00540a083e300c5015e0f4808d216500fe2dc81490b1608e443985c101fd00ce05780650066156401f847124d60e24352843f0caa024c07a869a807f0524019803f015e047c2e280db11cd00fe2b180568067047c2e2806500660214004926b007e0202042c0090182035400680790142055404240c18012006404040338066019407380c1079603a65d183aa81cf019400480af0366450429080270072046c06d87d1071208841a582dd0bda17ec006817d029a239415f40db829200e4282811b044a45040d98065001204cc06a8189001a01e473c9125016a49c430b86d9002a05f448f8213095e2c7a06ac03907f207a404690a907d202f2060c027029202bc01c850500ca002409980e7018216743cd87990f261e9429f80d50b9a00e40a48065001204cc119812719a23dec203888a81ab00e400481330b3a1e7c3798c4f1c5230ac71c81f301aa0e12060c513018238a47238e4b006e0d6c0ed87310e6e27ac72c81e308f2395a060c513045e3dec7c0803106b6076c398873708f23e2c0f189eb1f1900ce0328009026602bc0a4811b0b8a047c6c380330a4e03040b787ce806700e42828009228204c481283d904d20fec01980db02be03a40be860d0db203f2098c00907f6049c8fc8032824f00240af828101d1019605781490b1608e409385c5023e3e3c03287190a4d01960a482390b16033484f81a9020606ec03241278b1602bc8a083a70b82213c0a482390b1603fe2158145212d02be2c381dd0ab6052400084ff01fe005406686b703da16ac3c6870518ba02cc057812681ff000427f80ff03aa04c400a8ccf0a3a21fc3c6816f0e0a01dc05f82ae844311c400485f303120b5422583f901de08aa10fc2b3036600ea0a3c027019a051c059417f851e05fc19c420f809e002a104c00d1b61075e0f087a882af12ac18b82f502ad064e8d48c5e82af0f9424b414fa1da05ec0a740759dd201d2075cc3f08661042057c3510db20884192830905ce09c45f882db007609a473c834d225602ba050c3fb032500ee00a803b009e180c0b780390b46028436c820f02ae185426140a18c0600ec0b7802d014203ac8cd8000829f003489140eb807605bc08d8ee90199028601c81d70f2208240a4404f809e00ec04cc11b000203ac3c480390a02005435b80cc809f005401c85a3023600ec03580c50b7205bc3018695009e19243cb82a50142026445681491f26083c1608d530159013e01d80150c0605bc016829902361d6434881b3029e013c27e9292829f0c24320800d029e300a075c16f01d5086614c802c827b38f477d813d1ce9080e07f80870b1a3dc20dbc603095e310c05a821882af05240ab8038832f32cc06640a780ce036c05381ed159505f6074806701b624ec0534157823e222a0a5c4ab0179049e01681b7019900be01784f6824b3ccc03b40bb834613c203bc03b00ed013e31d814b01761e7201dcf33007602f40568013000202c4729815680774b7c921865e802700e431c8013073600ec05e84ab002a180c3db876f009e043c86480bb886e02c2027c03b00260e6c01c804f017a12ac31c80150c06192439680c5019a32b40be924106263a3c88a86bb25523b5c0164013809e0c2c32082030026300c32f84eb256e087c752812522060c0c19985fb0bde09ec13682770326090408f82ef024e4002027c04f040602ea027cf33011a3ccc01c839b009e469421581e9017a0fa40ce90a0809f3ccc1cd8149023e)))) (q (q (ReplayFast.packedGroup 6 0x22e0e4902e810f023403c408581be018e02a81d501a20c8c14a80631c463a846d6808f004a014c34187610222041c22b84d1099a3d8a03ec05506460ae203cc00d00eb1124037c47b000101ae000806b1fba210a035c055000201ac47b890f0c062504005897b08f601bc05a81eb0c760542037c0551282002c4bd890f00d623dc2588dd3015501ae02a898d0b46374c4b48941121e180c005897b00de257c0bb876f00d6210c61c815280d705dc3bf84af030205e40bd814f096a01ac069406f80aa25a44878603001625ec4a080090736068c63c884280d301540ea80d106460a54663406380aa07540688323052a3d82005c0691306018c4af85b1121e3ccc005406980020c84000865900ce03b44c4823912d2182c0d4898d22d214140c9406788e60002031c23b130600240b680550002243c7dc89230cb225044c68b2103824b34498911d05f202d44218af30002120403a80010e0a1204224800d0c760e42005c0630002118442184b30cb20db4491806713121844005406792d201a40f580b51ba63faa031c0010cb20db449188430fa2000425984730c062bcc7f591150196357a013c0011fba009a019cfdd0001009e02a800116aa2a0c5df847b0066018c394897b05164904013857d17ce45340d484330002015481a8d67201a189c17582950336223a013c05512f606845aa86030b82009c7428ba11afe019a031c05516aa2a0c4688be512f61ca43818229195a070c0a182b48067018c019897a80c725ec000867708f60a2c086809d174100ce0d0828b0cee4a842e9400f80aa2924000800f00c611ec538890f00660684541865901da2a2c30085ab00de01d6256820c80df32646a2400b801601ba031c00100aa0c8423e8a831492243c0318a8a801f01540008a4914e201d45458321001e2a0c25881810346137c3c1872d195a243a007c00100aa2a340078a4880eb000402a8a8d149201d40c08a83001f3ee4516890f001e2a3a03bc5bf151d01d602a8001149211ec224800d0c7612b40b9890e80df1ffc000400b800211ec88e844901e2002c006406b816a14d2019c28b006501a631d84ad00f9019e2d68d4480c716ac2b688e880bb09ac00e405785360a64551405586f20002028c1f100360362027c4591789012e025804f1bd2072482e404f837e073c6f6404ba0aa379c0e69050808f37647b381ff1fe100fe6e381c91fe500ee88b855d1c3100e6078844d086240ec036402d834623aa013c001064210aa00ac0f502c5004e5168a8d121e23ec533400b800219640174001807602b4000801302de002c016804f00d602cc00a8475148602f42d6802d0016013c0978603007e10d400692f90071004e01d800b0002004c1cd80bd016602b40138001001616b400a8933100d00ee0058001005a134401d8013073602f415580b1002a04bc05f85ad031212dc0db403b80160004016803b001202f4286804f018a01ac00a88ad025e180c2248461066900ee0b784d10002002c01d80bd1e6215bc45680b50892118433581b324c600e431c806707c6063c5a18069020500ee016800b009e0314058806b025e068c00a8603066900ce0d18d028017002c0234027895600ea005c033000204cc005816f002a02f4013806b0c060a1408d804b0d2500ee00683928017002c0a9403380160034785816f0016000408c80390c72003422780b5089200cc33580f901e606cc48f805d150601540c081708067038c005c11900c600cc01382850076002c31d8001017a0494035804b8a56433a01dc03302960054013863b0c0624743d74033801618ec016812502de00cc02e803b0d2a19dc09485d28067002c019891d0077002400085590472481c0a440338e5204940b780010c761ebc30180550eba060411d8a828017002c059816f095600040138015017a4c840d98c5d0e061bc414287d30071002e0a38014800300cc0008601005a02c405e85b1007605bc02580ad0192002c0bd8027009e02cc0eb8014809700ec035802d02de000401980bd0b62044c02386010016009c027812f0166005405f87cd0f02310c565803f009602e405b91190e4a06e421a800d02fe055c09f400b844e002a01dce53000205b4037801500a2015c0f4803301ae18ec01d8001022e02a4861875b016202b40d185e080df00cc00081650179015e0a9816f0066000405e816502cd0146016820f002a3ccc0978033023a011c000860102de19243db872d0e0a1d4c035923b022602f405981651596012c01f817f0372072c18b800d07ca1022019c099002a3ccc0238125025e000405980bf015a00e40488033004d00ee01d8015000200e40cf80cc807700ec09280b2807700b4005804f025e00ec0b78001023a005403a80010c0204bc3ac9115032d012e32487170eb2445409c8c0a808f00b4062403f853624d201dc00b00760024043403b807600fc016804f025e16ec0b78001002a012c023811703ad012e0b7802d011604842d581aa808f1f848f88314807f00b4027812f001205bc025801500760314058806b03a601bc18b80010b560e443c5872d0e0a06e40e5817f24760d0201dc02d009e02ca019c15904f9002e005802d93a202c401f803b006607a4016812f002a02b430181a3095202ec3bc810f022a04640da806a807f00b4059403b801200cc01680470072) (q (ReplayFast.packedGroup 6 0x1f46f983ab00a2096c056400784ee02740f881ad002e09c403580b9000e37cc05e804f002243cc009401180a2348c13b827900d6281407280471b320044056801908a60df205ec50d0b1102760588064806f28b457280fb006d01fe035801d03be01940588ad1000e06a48a68ff480e7007403f80730a76323a03ec1d501a201f2036c0590139019602a805d80ca004a02ac4330025010602781a90b7e2f1a00cccc300b9005600a8019017e073c05e402d81822b2200cc1bf0392372a00acdc9200a0734804400b812612fa001c0030026006407a80f902c6004c04880f500da079c22485fb0045001600a80128007006400980f50006006400280c31b3d001600180050032002c03b8e0f00aa369c01684cd1c2100b622b84d512c500160018019005a01040618d9f00aa00146d340c381be004a002c0771b7a030c074801300b20012061ce0f1bfa0f7c22c805902222f143af81df038a1b4202ac0f10025010600c80f5002500b6009801901ea006400180210026480c0f38db304d6373c1008e13012201640168040800f0154003405f80aa24e201dc0550075000602f80008183015455a40bf820a000205ec12d000102ee17d80008173015419140b780aa098a059c0551c3102c64468000815f015444740ad80aa2c4a055ccff000102a602a9116814f015493340a5a2220002051c0551d11028662d8000813f441c000409da1ea000204dc635000102663168000812f189c00040938cb20002048c6230001022e309800081131844000407788ee0002038c0550659017602a8a4880b31604000405380aa0a52027c583000101263158000808b18cc00040438c62000201bc055155d00d602a8b5c806318a4000400581f20f82001c003000900a61758000800b0004026848307c1000e00080310032004c01a82eb0002004c31380df01e2010c7568f1f02d636c402a8f9f052a00140018253049e195a001c0551f3e0a5404a8005008a00dc01480530cfa47bc8f4804904da000a024c24b048e195a001cfbb0bf6089c7ca8df3033249f43e48ef10006127c13790a51f99010e00085810b06004c3118005008a09ac9018279035e09dc7af8ebb1e4e4084014812300a619f416c8231084a405424c901e80830b3c22381ae806f3d441358f5e806b00c40358035000207d42c085830ab200b401b85ab0ba618943d2403d8d7e0eaa01bc663145500d603581f500623d3c2ac873b000215642e885810b060042018c03103f201aa018c00100aa025c00c801308ee0c840188211240607540ca81a719da33ac7e582271f2a00d402c82eb01e2030c33e86830d0a41ac78f91e90ec21bec4de818d042e486c08381110522183c2d18e3303ca20aa01ac0010642004c90186bf000a01341028fcf0c4616048f183ab088d00c600c806b040a07fc7c38f510002160423b84490026001402682cf088d00b600082eb00250066000925f000239ec0168e8d021607246ca81bf1cfe165400c83a2805b004c73d81c7036236540808e8a80430c840004013800200b401085830b02004c7b5806b0062412401a81c3002100d60008031209200b4010858100ee2a32018c001005a00842c085c48043411c035801300423daa009c001005a3f1c009402580a60b340884013800200b401290470b061afc69380131a7e00c437092d10c26120c01a90450756023401e818b057900d6000802d0906410c01290470b061afc01a8455075640d201acbc5006a3fe402a8b46806b00040168025208e160c35f826f04d6412400e83ab06dd00c6000802d004a411c2c180311a46007476386bf0906410c1d5903508b217145e29049251a0222018c001005a34fc309848302120af40ec81a51a3d0096000802d0ab24aac0c380130dc2348c763801d000200b424183ab208640d4299804e8027000401684831f8e004c82381bd004a348c00e80311ff207ec0354031800201540168fc70906004c0de80251a46007431985ef208e0a54137824520920c14136853124ce40a2012c013208e3dac0358021840207dc02e8ff880270004016858300423dac068802100263f6c138801d00d63dac0f982691ff1004e11380211ed600b477d819900d6004c00e804903e608547fc83cf008640bc81a826d006e0d6c81481ef0dca1f22009c00100aa0084016848320863f1c0098ba90ca60c24318861304ee07c40289029003e3b1c58983ab2629004e00080211ed600b42c184831f8e19442dd86310b8a17b4309904903e2004400f81c30142004c5474021800200b42c186bf1a4e07540208021032a069c0d28fdb00620094035403180aa000401685831a4e1afc0208021034a007402481a71fb606540ea8333044e120c8218efb079e40bc81a835b008600c40f782e10dca1ce43e481e3205241141968fb9099900c60008efb005a010c1138483208600c401a8e3d1cea094406e80ef1ff23b1c796845910220c6c814842304f64122021c0a3013e3b1c06e8e74804b089c0168efb1bbe3bdc7fc825104da38f4814808f004a1f24916805280830004016848320863bec02d80410086377c8178e3d027a39d404786a0805b000423d80010122184431886510ca6022c03886730dbe000402a8091135a022c30886731ed61ffc821829502ba00b47fc408ba086022c6ef4091875240d482181bf205d) (ReplayFast.packedGroup 5 0x3c05681a3096e385484281cf00464262007c0230095002e0058039015d002e0058071001e019c88e8011004d003e0078bbe8017003c014801500162efa00ac077002900a6002800f00862efc03b84510ae20034014802e801f01c40078039007e01dc022800108a1011603b8043078e13340ad404380ee010a01fc03f00de010e0028041977a026201fc071006a00dc22484510be617ec01180268073019c018c01d000a1124017800c804f0b5c025401180ce00145d180ba801f00740058a8300162c7c31e80712136021c0378011086e00140138adf00420284004907717ca2f9c5d0800f1889004600580d303d6043c05a8f5502c100160088005001200e4049803108620f82002c03f007200c40028450807f024c219400181be000201ec0f5000100e604b8000806f0244000403580920002018c031000100a60788000803b1f6c0004015800203c4228401380520002007c4a909562e82003c00100a601bc0078559000e004c22880f501720052009c00f000e01bc8a685430a92061422440078022000401081d5001e01640048091000e01bc029801300be05746648f611b5a041c3b0868300723d6409d8f1480270004799806f0012020c01080852239003e000806f001e00840098f330156452c06f80f500c5004e007802103aa0024003806f00a6017c0ae8f61016e041c3b0848b0d06005c0088dad0102388c7ac808f251d00460c18000801f01bc0078bbd0149003e01380078066014c0088007004207544f48013016a00dc01a800f105621144eb8867003a20a4662856d258d00de003802100d100d600084d10052018405188b10436276200ec00f10bd004e037845080230024003c06f09a2000e22880b50866000a000c06f0022001c02e8000800f00040278559000e01b403580930162010c13585ed003a004c0ef8a2d15ca070c03d875680272fcc5738bfb20c22a32000c007006a0154049809f008617ac009842f00a616248a78000806b0224021809300a9001e00380890086024c032400780d6001c01a803705163fec01e8ff5007e320c009403d837e3fca01bc011000e2a3401a806b009e086c5f94011813e0192003c0070136011432885eb0a46001c022808b0136194c328806b00fa081c00e8da503be013401b40078022013c03e806b000e00740ef803d009a00dc045804300b601042af821d1d0d0106035801d03be013401b808b0552010c32586bf1e424bbc06e8450807b00f403580070b8a01ca01ec011009e01ac00383cf007a3252008c07f000f09dc13c809d03e2007c0039001002216241d280411fe900467f88ffb03e206b400f8271009e))) (q (ReplayFast.packedGroup 2 0x2b425b80788003003403b820d0c7600340048005014200840058071000202b405480a7005a10dc30585b1003200ec05981c300ae1ae2000c07709a23d548378f35001e37bc04a845120ae000401580450049003e03b800507aa0102006c06f000a010401b800b09a201c422484510be617ec006803d011a) (q (ReplayFast.packedGroup 1 0xcc8ee820c8007000c01a8030800700d4001400180260074005800d0002134404682088003003403b800900161344038800108623d52000c0010016) (ReplayFast.packedGroup 0 0x1d400080050bda01bc04c4001806a000400180070916005c00d801f0666)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36973 : (runProg 6 (evenMask 217) (s36973,get4 s36973 0) p36973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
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
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h40 h56 h63 h64 h76 h84 h87 h90 h98 h106 h107 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s36973 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4385 u107 107),(R Z7696 u28 28),(R u1 Z5 1)⟩,⟨Z983,(R Z5288 u117 117),Z983,Z983⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5878,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6866,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4971,(R (R Z7809 u40 40) u98 98),(R (R Z296 u69 69) u72 72)⟩,⟨(R u56 Z1195 56),(R Z5401 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u76 Z2287 76),Z6232,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3353,(R Z7158 u40 40),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5077 u84 84) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1496,Z5534,Z1496,Z1496⟩,⟨(R u57 Z2512 57),Z6468,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,Z7367,Z3566,Z3566⟩⟩,⟨⟨Z774,(R Z5181 u84 84),Z774,Z774⟩,⟨(R Z1738 u42 42),(R Z5694 u117 117),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2700,(R Z6688 u40 40),Z2700,Z2700⟩,⟨Z3763,Z7551,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4707 u63 63) u127 127),(R Z7726 u40 40),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1054,(R Z5315 u90 90),Z1054,Z1054⟩,⟨(R u7 Z1995 7),Z6004,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6940,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4994,(R Z7834 u40 40),(R u1 Z396 1)⟩,⟨(R u57 Z1250 57),Z5429,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2342 u110 110),Z6288,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3413,Z7204,Z3413,Z3413⟩⟩,⟨⟨Z623,(R Z5100 u84 84),Z623,Z623⟩,⟨(R (R Z1578 u23 23) u63 63),(R Z5573 u117 117),(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨Z2599,Z6511,Z2599,Z2599⟩,⟨Z3613,Z7428,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z827 1),(R Z5202 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1794,(R (R Z5737 u63 63) u127 127),Z1794,Z1794⟩,⟨Z2772,Z6761,Z2772,Z2772⟩,⟨Z3823,Z7585,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4919 u84 84),(R Z7758 u28 28),(R u65 Z67 65)⟩,⟨(R Z1101 u30 30),(R Z5344 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6056,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7003,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u106 Z473 106),Z5030,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1359,Z5457,Z1359,Z1359⟩,⟨Z2423,Z6352,Z2423,Z2423⟩,⟨Z3454,(R Z7248 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z663,(R (R (R Z5126 u63 63) u84 84) u127 127),Z663,Z663⟩,⟨Z1640,(R (R Z5607 u63 63) u127 127),Z1640,Z1640⟩,⟨Z2642,(R Z6560 u28 28),Z2642,Z2642⟩,⟨Z3651,Z7477,Z3651,Z3651⟩⟩,⟨⟨Z878,Z5227,Z878,Z878⟩,⟨Z1838,(R (R Z5803 u107 107) u117 117),Z1838,Z1838⟩,⟨(R u56 Z2828 56),Z6816,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3861,(R Z7618 u40 40),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4943 u90 90) u107 107),(R Z7782 u40 40),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,(R Z5368 u90 90),Z1125,Z1125⟩,⟨Z2242,Z6148,Z2242,Z2242⟩,⟨Z3317,Z7076,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5057 u84 84) u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1391,(R Z5495 u117 117),Z1391,Z1391⟩,⟨Z2485,(R Z6420 u98 98),Z2485,Z2485⟩,⟨Z3517,(R Z7286 u40 40),Z3517,Z3517⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z5157 u84 84) u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u1 Z1672 1),(R (R Z5652 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2672 56),(R Z6620 u98 98),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3729,Z7518,Z3729,Z3729⟩⟩,⟨⟨(R Z938 u23 23),(R Z5254 u117 117),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1870 u98 98),(R (R Z5837 u63 63) u127 127),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u57 Z2945 57),(R Z6844 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4123 u84 84),(R Z7661 u98 98),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4467 u63 63) u127 127),(R Z7708 u98 98),(R u1 Z13 1)⟩,⟨(R Z994 u28 28),Z5296,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1945 u40 40),Z5956,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z3022 57),Z6871,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4978 u63 63) u127 127),(R Z7817 u98 98),(R u7 Z304 7)⟩,⟨Z1199,(R Z5406 u90 90),Z1199,Z1199⟩,⟨Z2299,Z6248,Z2299,Z2299⟩,⟨Z3372,Z7162,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5082 u84 84) u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 Z1535 126),(R (R Z5541 u63 63) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2535 121),(R Z6475 u40 40),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,(R Z7378 u40 40),Z3574,Z3574⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5186 u63 63) u84 84) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1768,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1768,Z1768⟩,⟨(R (R Z2715 u84 84) u120 120),Z6712,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3778,Z7561,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4904 u84 84),(R (R Z7736 u28 28) u40 40),(R u1 Z38 1)⟩,⟨Z1077,(R Z5320 u90 90),Z1077,Z1077⟩,⟨Z2067,(R Z6011 u40 40),Z2067,Z2067⟩,⟨Z3116,Z6958,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5001 u63 63) u127 127),Z7841,(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z5436,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2351 62),Z6308,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3424,(R Z7217 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z635,(R (R Z5106 u84 84) u107 107),Z635,Z635⟩,⟨(R u87 Z1584 87),(R (R Z5580 u63 63) u127 127),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R (R Z2611 u98 98) u122 122),Z6520,(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3617,Z7441,Z3617,Z3617⟩⟩,⟨⟨(R u65 Z845 65),Z5208,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R Z5743 u117 117),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u62 Z2781 62),Z6790,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3829,(R (R Z7589 u28 28) u98 98),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4925,(R (R Z7762 u28 28) u40 40),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1105,Z1105⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),Z6080,(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7016,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z493,Z5036,Z493,Z493⟩,⟨(R Z1364 u28 28),(R (R Z5463 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z6360,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3470,(R Z7255 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z675 u30 30),(R Z5133 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1650,Z5625,Z1650,Z1650⟩,⟨Z2649,Z6576,Z2649,Z2649⟩,⟨Z3665,Z7487,Z3665,Z3665⟩⟩,⟨⟨Z882,(R Z5238 u107 107),Z882,Z882⟩,⟨Z1851,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1851,Z1851⟩,⟨(R u56 Z2885 56),(R Z6831 u98 98),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3866,Z7622,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z267,(R Z4950 u90 90),Z7786,Z267⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5382 u90 90) u107 107),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2259,Z6180,Z2259,Z2259⟩,⟨Z3322,(R Z7097 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z580 76),(R Z5062 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1427,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1427,Z1427⟩,⟨Z2489,Z6428,Z2489,Z2489⟩,⟨Z3524,(R Z7302 u40 40),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),Z5657,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2677 56),Z6640,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3735,(R Z7525 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R Z943 u23 23),Z5262,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1879,(R Z5848 u117 117),Z1879,Z1879⟩,⟨(R u121 Z2954 121),Z6849,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R (R Z4187 u63 63) u84 84) u127 127),Z7674,(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4603 u107 107),Z7716,(R u1 Z17 1)⟩,⟨Z1028,Z5301,Z1028,Z1028⟩,⟨(R (R Z1971 u98 98) u110 110),Z5972,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R u121 Z3046 121),(R Z6875 u40 40),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4983,Z7822,(R u7 Z336 7)⟩,⟨(R Z1203 u23 23),(R (R (R Z5417 u63 63) u90 90) u127 127),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2313,(R Z6264 u98 98),Z2313,Z2313⟩,⟨Z3378,Z7179,Z3378,Z3378⟩⟩,⟨⟨Z602,(R Z5089 u84 84),Z602,Z602⟩,⟨(R u126 Z1546 126),(R (R Z5555 u107 107) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2548 121),Z6488,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,(R Z7388 u40 40),Z3591,Z3591⟩⟩,⟨⟨(R u76 Z803 76),(R Z5193 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1776,(R (R Z5721 u107 107) u117 117),Z1776,Z1776⟩,⟨Z2723,Z6737,Z2723,Z2723⟩,⟨Z3786,(R Z7568 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4908 u84 84),(R (R Z7746 u28 28) u98 98),(R u1 Z42 1)⟩,⟨Z1086,(R Z5333 u90 90),Z1086,Z1086⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6024,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z3120 u122 122),Z6976,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z428 65),Z5006,(R Z7846 u40 40),(R u65 Z428 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5443,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2364 62),Z6324,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3430,(R Z7233 u40 40),Z3430,Z3430⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R (R Z5114 u63 63) u84 84) u127 127),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1614,(R Z5589 u107 107),Z1614,Z1614⟩,⟨Z2620,Z6529,Z2620,Z2620⟩,⟨Z3632,Z7455,Z3632,Z3632⟩⟩,⟨⟨Z859,Z5215,Z859,Z859⟩,⟨Z1821,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1821,Z1821⟩,⟨(R u62 Z2789 62),Z6800,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3835,(R Z7593 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4931,(R Z7769 u98 98),(R Z162 u12 12)⟩,⟨Z1114,(R Z5356 u90 90),Z1114,Z1114⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),Z6100,(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122)⟩,⟨(R u126 Z3201 126),Z7024,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z5041 u63 63) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1372,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1372,Z1372⟩,⟨Z2454,Z6397,Z2454,Z2454⟩,⟨Z3493,Z7261,Z3493,Z3493⟩⟩,⟨⟨Z679,(R (R Z5139 u84 84) u107 107),Z679,Z679⟩,⟨Z1655,Z5632,Z1655,Z1655⟩,⟨Z2662,(R Z6584 u40 40),Z2662,Z2662⟩,⟨Z3675,(R Z7496 u40 40),Z3675,Z3675⟩⟩,⟨⟨Z909,(R Z5243 u117 117),Z909,Z909⟩,⟨Z1861,Z5821,Z1861,Z1861⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),Z6835,(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,⟨Z3875,Z7630,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z271,Z4955,Z7794,Z271⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u106 Z2279 106),(R Z6196 u28 28),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3327,Z7126,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z584 76),(R Z5068 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1447,(R Z5517 u117 117),Z1447,Z1447⟩,⟨Z2500,Z6436,Z2500,Z2500⟩,⟨Z3531,(R Z7327 u40 40),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z716 7),(R Z5170 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1715,(R Z5674 u107 107),Z1715,Z1715⟩,⟨Z2681,(R Z6656 u40 40),Z2681,Z2681⟩,⟨Z3741,(R Z7529 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5277 u107 107),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1894,Z5855,Z1894,Z1894⟩,⟨(R u121 Z2958 121),(R Z6856 u98 98),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4239 u117 117),(R Z7688 u28 28),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4647 u63 63) u127 127),Z7720,(R u65 Z23 65)⟩,⟨(R Z1047 u23 23),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R (R Z1976 u98 98) u110 110),Z5988,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨Z3071,Z6881,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z342 7),Z4989,Z7827,(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),Z5424,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2332,Z6272,Z2332,Z2332⟩,⟨Z3386,Z7193,Z3386,Z3386⟩⟩,⟨⟨Z615,(R Z5095 u84 84),Z615,Z615⟩,⟨Z1559,(R Z5562 u117 117),Z1559,Z1559⟩,⟨Z2576,Z6500,Z2576,Z2576⟩,⟨Z3608,Z7408,Z3608,Z3608⟩⟩,⟨⟨(R u1 Z817 1),(R Z5197 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,(R (R Z5731 u63 63) u127 127),Z1787,Z1787⟩,⟨Z2735,(R Z6754 u28 28),Z2735,Z2735⟩,⟨Z3803,(R Z7580 u98 98),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4914 u84 84),(R (R Z7754 u28 28) u40 40),(R u65 Z62 65)⟩,⟨Z1095,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1095,Z1095⟩,⟨(R u57 Z2102 57),Z6040,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6991,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z457,(R Z5023 u107 107),Z457,Z457⟩,⟨Z1352,(R Z5450 u117 117),Z1352,Z1352⟩,⟨Z2403,(R Z6332 u40 40),Z2403,Z2403⟩,⟨Z3446,Z7242,Z3446,Z3446⟩⟩,⟨⟨Z653,(R Z5120 u84 84),Z653,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5599 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2631,(R Z6547 u28 28),Z2631,Z2631⟩,⟨Z3644,(R (R Z7463 u40 40) u98 98),Z3644,Z3644⟩⟩,⟨⟨Z873,Z5220,Z873,Z873⟩,⟨Z1828,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1828,Z1828⟩,⟨(R u126 Z2816 126),(R Z6808 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3854,Z7599,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4938 u90 90),Z7776,(R Z166 u12 12)⟩,⟨Z1119,(R (R Z5364 u90 90) u107 107),Z1119,Z1119⟩,⟨Z2198,Z6120,Z2198,Z2198⟩,⟨(R u126 Z3302 126),Z7035,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R Z5047 u117 117),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨Z1384,(R (R Z5487 u63 63) u127 127),Z1384,Z1384⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6409 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3503,Z7279,Z3503,Z3503⟩⟩,⟨⟨Z689,(R Z5143 u84 84),Z689,Z689⟩,⟨Z1659,Z5641,Z1659,Z1659⟩,⟨Z2666,Z6600,Z2666,Z2666⟩,⟨Z3703,(R Z7514 u98 98),Z3703,Z3703⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5249 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1865 u98 98),(R (R Z5827 u63 63) u127 127),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u57 Z2941 57),(R Z6839 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3879,(R Z7646 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z292,(R Z4962 u117 117),(R Z7801 u98 98),Z292⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5395 u90 90),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6211,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3339,(R Z7146 u98 98),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5073 u84 84) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1469 u30 30),Z5525,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2504 u110 110),Z6452,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3547,(R Z7356 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z723 7),(R Z5176 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1733 u42 42),(R Z5683 u117 117),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u56 Z2685 56),Z6672,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3756,(R Z7543 u98 98),Z3756,Z3756⟩⟩,⟨⟨Z976,(R Z5283 u107 107),Z976,Z976⟩,⟨(R (R Z1919 u69 69) u103 103),(R (R Z5862 u63 63) u127 127),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2962 121),(R Z6861 u98 98),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R (R Z4309 u63 63) u90 90) u127 127),(R (R Z7692 u28 28) u40 40),(R (R (R Z4309 u63 63) u90 90) u127 127),(R (R (R Z4309 u63 63) u90 90) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4419 u63 63) u127 127),Z7699,(R u1 Z6 1)⟩,⟨Z986,(R (R Z5291 u63 63) u127 127),Z986,Z986⟩,⟨Z1924,Z5902,Z1924,Z1924⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6867,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4972,(R (R Z7810 u40 40) u98 98),(R (R Z297 u69 69) u72 72)⟩,⟨Z1196,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1196,Z1196⟩,⟨(R u76 Z2288 76),Z6236,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3355,Z7159,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1497,Z5535,Z1497,Z1497⟩,⟨(R u57 Z2515 57),Z6469,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3568,(R Z7371 u98 98),Z3568,Z3568⟩⟩,⟨⟨Z778,(R (R (R Z5182 u63 63) u84 84) u127 127),Z778,Z778⟩,⟨Z1765,Z5696,Z1765,Z1765⟩,⟨Z2706,Z6700,Z2706,Z2706⟩,⟨Z3764,(R Z7552 u40 40),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4719 u63 63) u117 117) u127 127),Z7730,Z35⟩,⟨(R u87 Z1060 87),(R Z5316 u90 90),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R u7 Z1996 7),Z6005,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3106,Z6948,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z398 1),Z4995,(R Z7835 u40 40),(R u1 Z398 1)⟩,⟨(R u57 Z1251 57),(R (R Z5430 u63 63) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2344 u110 110),Z6292,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3415,(R Z7205 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z625,(R (R (R Z5101 u63 63) u84 84) u127 127),Z625,Z625⟩,⟨(R (R Z1579 u23 23) u63 63),Z5575,(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨(R (R Z2607 u98 98) u122 122),Z6512,(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,⟨Z3614,Z7431,Z3614,Z3614⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5204 u90 90) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R Z5739 u117 117),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6773,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3826,Z7586,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4920 u63 63) u84 84) u127 127),(R (R Z7759 u28 28) u40 40),(R u65 Z69 65)⟩,⟨(R Z1102 u30 30),(R Z5345 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2126 121),Z6060,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3181 62),Z7006,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z5032 u117 117),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1360,Z5458,Z1360,Z1360⟩,⟨(R Z2425 u63 63),Z6356,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3456,(R Z7250 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z665,(R (R Z5129 u84 84) u107 107),Z665,Z665⟩,⟨Z1643,(R Z5618 u107 107),Z1643,Z1643⟩,⟨Z2645,(R Z6564 u28 28),Z2645,Z2645⟩,⟨Z3656,Z7478,Z3656,Z3656⟩⟩,⟨⟨Z879,Z5229,Z879,Z879⟩,⟨(R Z1843 u40 40),(R (R (R Z5806 u63 63) u107 107) u127 127),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u56 Z2831 56),(R Z6819 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3862,Z7619,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4944 u90 90),Z7783,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,(R (R Z5369 u90 90) u117 117),Z1126,Z1126⟩,⟨Z2247,Z6168,Z2247,Z2247⟩,⟨Z3318,Z7084,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z577 76),(R Z5058 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1392,Z5497,Z1392,Z1392⟩,⟨Z2486,Z6424,Z2486,Z2486⟩,⟨Z3519,Z7290,Z3519,Z3519⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z5158 u84 84) u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1698 65),(R Z5654 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2673 56),(R Z6628 u98 98),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3730,Z7519,Z3730,Z3730⟩⟩,⟨⟨(R Z940 u23 23),(R (R Z5257 u63 63) u127 127),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1871,(R Z5839 u117 117),Z1871,Z1871⟩,⟨(R u57 Z2946 57),(R Z6846 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4147 u84 84),Z7667,(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4539 u117 117),Z7712,(R u1 Z14 1)⟩,⟨(R Z995 u28 28),(R (R Z5297 u63 63) u127 127),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z1948 u40 40),Z5960,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u57 Z3032 57),Z6872,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4979,(R Z7818 u40 40),(R u7 Z306 7)⟩,⟨(R u56 Z1200 56),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2304,Z6252,Z2304,Z2304⟩,⟨Z3373,(R Z7163 u40 40),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5083 u84 84) u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u126 Z1536 126),(R Z5551 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2541 121),(R Z6476 u40 40),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R Z7383 u40 40),Z3575,Z3575⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5188 u84 84) u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1770,(R (R Z5707 u63 63) u127 127),Z1770,Z1770⟩,⟨(R (R Z2717 u84 84) u120 120),Z6720,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3780,Z7563,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4905 u84 84) u90 90),(R Z7738 u28 28),(R u1 Z39 1)⟩,⟨Z1079,(R Z5321 u90 90),Z1079,Z1079⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6012 u40 40),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3117,(R Z6961 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z421 65),(R Z5003 u107 107),Z7842,(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z5437,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2356 62),(R Z6309 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3425,Z7221,Z3425,Z3425⟩⟩,⟨⟨Z644,(R Z5107 u84 84),Z644,Z644⟩,⟨(R u87 Z1590 87),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R (R Z2612 u98 98) u122 122),Z6524,(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,⟨Z3618,(R Z7447 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z847 65),Z5210,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z5745,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6793,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3830,(R Z7590 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4926,(R Z7764 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1106,(R Z5352 u90 90),Z1106,Z1106⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6084 u40 40),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u126 Z3195 126),Z7021,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z512,Z5037,Z512,Z512⟩,⟨(R Z1365 u28 28),(R Z5474 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z6364 u28 28),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3471,Z7258,Z3471,Z3471⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5134 u84 84) u117 117),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1652,Z5626,Z1652,Z1652⟩,⟨Z2658,Z6577,Z2658,Z2658⟩,⟨Z3668,Z7490,Z3668,Z3668⟩⟩,⟨⟨Z884,Z5239,Z884,Z884⟩,⟨Z1852,Z5817,Z1852,Z1852⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z6832,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z3868,(R Z7623 u40 40),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z268,(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z7787 u40 40),Z268⟩,⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5383 u90 90) u107 107),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6184,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3323,Z7101,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5064 u84 84) u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u76 Z1430 76),(R (R Z5508 u63 63) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2490,(R Z6429 u40 40),Z2490,Z2490⟩,⟨Z3527,Z7314,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z710 7),(R Z5165 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),Z5658,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2678 56),Z6644,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3737,(R (R Z7526 u28 28) u40 40),Z3737,Z3737⟩⟩,⟨⟨(R u87 Z956 87),(R Z5264 u117 117),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1885,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1885,Z1885⟩,⟨(R u121 Z2955 121),Z6850,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4191 u90 90),Z7675,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4617 u63 63) u107 107) u127 127),Z7717,(R u1 Z18 1)⟩,⟨Z1032,(R (R Z5302 u63 63) u127 127),Z1032,Z1032⟩,⟨(R (R Z1972 u98 98) u110 110),Z5976,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u121 Z3048 121),(R Z6876 u40 40),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4984,(R Z7823 u40 40),(R u7 Z337 7)⟩,⟨(R u87 Z1210 87),Z5419,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2316,Z6268,Z2316,Z2316⟩,⟨Z3382,Z7182,Z3382,Z3382⟩⟩,⟨⟨Z605,(R Z5090 u84 84),Z605,Z605⟩,⟨Z1553,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1553,Z1553⟩,⟨Z2560,Z6492,Z2560,Z2560⟩,⟨Z3593,Z7396,Z3593,Z3593⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5194 u90 90),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1777,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1777,Z1777⟩,⟨Z2725,Z6742,Z2725,Z2725⟩,⟨Z3787,Z7572,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4910 u84 84),(R Z7748 u28 28),(R u1 Z43 1)⟩,⟨Z1088,(R Z5334 u90 90),Z1088,Z1088⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6028,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z3121 u122 122),Z6986,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5008 u117 117),(R Z7847 u40 40),(R u65 Z431 65)⟩,⟨(R Z1312 u28 28),(R Z5445 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2368 62),Z6325,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3441,(R Z7238 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z650 u69 69),(R Z5116 u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5591,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2623,Z6532,Z2623,Z2623⟩,⟨Z3633,(R Z7456 u40 40),Z3633,Z3633⟩⟩,⟨⟨Z864,Z5216,Z864,Z864⟩,⟨Z1822,(R (R Z5752 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u62 Z2790 62),(R Z6801 u40 40),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3837,(R Z7594 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4933 u117 117),(R Z7770 u98 98),(R Z163 u12 12)⟩,⟨Z1115,(R Z5357 u90 90),Z1115,Z1115⟩,⟨Z2193,Z6104,Z2193,Z2193⟩,⟨(R u126 Z3203 126),Z7025,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z5043 u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1373,Z5481,Z1373,Z1373⟩,⟨Z2458,Z6400,Z2458,Z2458⟩,⟨Z3498,Z7262,Z3498,Z3498⟩⟩,⟨⟨Z680,(R Z5140 u84 84),Z680,Z680⟩,⟨Z1656,(R Z5634 u117 117),Z1656,Z1656⟩,⟨Z2663,Z6588,Z2663,Z2663⟩,⟨Z3677,Z7499,Z3677,Z3677⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5245,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1862,(R (R Z5822 u63 63) u127 127),Z1862,Z1862⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),Z6836,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,⟨Z3876,(R Z7633 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z272,Z4958,(R Z7797 u98 98),Z272⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5390 u90 90),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u106 Z2280 106),Z6200,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3331,(R Z7131 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5069 u84 84) u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1459,(R (R Z5520 u63 63) u127 127),Z1459,Z1459⟩,⟨(R Z2501 u110 110),Z6440,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3534,Z7337,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1718,(R (R Z5676 u107 107) u117 117),Z1718,Z1718⟩,⟨Z2682,Z6660,Z2682,Z2682⟩,⟨Z3750,(R Z7530 u28 28),Z3750,Z3750⟩⟩,⟨⟨Z971,(R Z5278 u107 107),Z971,Z971⟩,⟨Z1895,(R (R Z5856 u63 63) u127 127),Z1895,Z1895⟩,⟨(R u121 Z2959 121),(R Z6857 u98 98),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4251 u63 63) u127 127),(R (R Z7689 u28 28) u98 98),(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4671 u63 63) u127 127),Z7721,(R u65 Z31 65)⟩,⟨(R Z1049 u23 23),(R (R Z5312 u63 63) u127 127),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1990 7),(R Z5992 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3092 u64 64),Z6895,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z387,(R (R Z4990 u63 63) u127 127),Z7828,Z387⟩,⟨(R u57 Z1242 57),Z5425,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2334,(R Z6276 u40 40),Z2334,Z2334⟩,⟨Z3388,Z7196,Z3388,Z3388⟩⟩,⟨⟨Z618,(R Z5096 u84 84),Z618,Z618⟩,⟨Z1565,(R (R Z5565 u63 63) u127 127),Z1565,Z1565⟩,⟨Z2581,(R Z6504 u98 98),Z2581,Z2581⟩,⟨Z3609,(R Z7413 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5199 u90 90) u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1788,Z5732,Z1788,Z1788⟩,⟨Z2740,Z6757,Z2740,Z2740⟩,⟨Z3805,Z7581,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4915 u84 84),(R Z7755 u28 28),(R u65 Z63 65)⟩,⟨(R Z1097 u30 30),(R Z5340 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2105 u42 42),Z6044,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6995 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5025 u107 107) u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1353,(R (R Z5453 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2406,Z6336,Z2406,Z2406⟩,⟨Z3447,(R Z7243 u40 40),Z3447,Z3447⟩⟩,⟨⟨Z654,(R Z5121 u84 84),Z654,Z654⟩,⟨Z1637,Z5600,Z1637,Z1637⟩,⟨Z2632,(R Z6548 u28 28),Z2632,Z2632⟩,⟨Z3645,Z7468,Z3645,Z3645⟩⟩,⟨⟨Z875,(R (R Z5221 u63 63) u127 127),Z875,Z875⟩,⟨Z1832,(R Z5796 u107 107),Z1832,Z1832⟩,⟨(R u126 Z2818 126),Z6812,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3858,(R Z7600 u40 40),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4939 u90 90),(R Z7777 u40 40),(R u76 Z182 76)⟩,⟨Z1121,(R Z5365 u90 90),Z1121,Z1121⟩,⟨Z2207,Z6124,Z2207,Z2207⟩,⟨(R u126 Z3303 126),Z7036,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5050 u63 63) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1388,Z5488,Z1388,Z1388⟩,⟨(R Z2477 u64 64),(R Z6411 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3505,Z7281,Z3505,Z3505⟩⟩,⟨⟨Z692,(R (R Z5144 u84 84) u117 117),Z692,Z692⟩,⟨(R u1 Z1663 1),(R (R Z5642 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2667 56),(R Z6604 u98 98),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3716,Z7515,Z3716,Z3716⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5250,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1866 u98 98),(R Z5828 u117 117),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u57 Z2942 57),(R Z6841 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3881,(R (R Z7647 u28 28) u40 40),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z293,(R (R Z4965 u63 63) u127 127),(R Z7805 u98 98),Z293⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6212,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3341,(R (R Z7147 u40 40) u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5074 u84 84) u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1470 u30 30),Z5527,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2506 u110 110),(R Z6456 u28 28),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3550,(R (R Z7357 u28 28) u40 40),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1734 u42 42),(R (R Z5686 u63 63) u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2686,(R Z6675 u40 40),Z2686,Z2686⟩,⟨Z3759,(R Z7545 u98 98),Z3759,Z3759⟩⟩,⟨⟨Z977,(R (R (R Z5284 u63 63) u107 107) u127 127),Z977,Z977⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2963 121),Z6863,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7693 u28 28),(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4453 u117 117),(R Z7705 u98 98),(R u1 Z7 1)⟩,⟨Z989,Z5292,Z989,Z989⟩,⟨Z1931,Z5930,Z1931,Z1931⟩,⟨(R u57 Z3020 57),(R Z6869 u40 40),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4975 u117 117),(R Z7812 u98 98),(R Z298 u69 69)⟩,⟨(R u56 Z1197 56),(R Z5403 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2295,Z6240,Z2295,Z2295⟩,⟨Z3357,Z7160,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5080 u84 84) u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1498,(R Z5538 u117 117),Z1498,Z1498⟩,⟨(R u57 Z2518 57),Z6471,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,(R (R Z7372 u40 40) u98 98),Z3570,Z3570⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5183 u84 84) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1766,(R (R Z5697 u63 63) u127 127),Z1766,Z1766⟩,⟨(R Z2713 u120 120),Z6708,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3775,Z7554,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4729 u63 63) u127 127),Z7732,(R u1 Z36 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5318 u90 90) u107 107),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1997 7),Z6007,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3114,Z6953,Z3114,Z3114⟩⟩,⟨⟨(R u1 Z405 1),Z4997,(R Z7836 u40 40),(R u1 Z405 1)⟩,⟨(R u121 Z1274 121),Z5431,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2345 u110 110),Z6300,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3417,Z7209,Z3417,Z3417⟩⟩,⟨⟨Z631,(R Z5103 u84 84),Z631,Z631⟩,⟨Z1580,(R (R Z5576 u63 63) u127 127),Z1580,Z1580⟩,⟨(R Z2608 u122 122),(R Z6515 u40 40),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3615,Z7438,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z840 65),(R Z5206 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5741,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u62 Z2777 62),Z6787,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3827,Z7587,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4921 u90 90),(R (R Z7760 u28 28) u40 40),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R Z5346 u90 90),Z1103,Z1103⟩,⟨(R u121 Z2128 121),Z6068,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3182 62),(R Z7010 u98 98),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z5034,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R Z1362 u28 28),(R Z5460 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2427 u63 63),Z6357,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3458,(R Z7251 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z667,(R Z5131 u84 84),Z667,Z667⟩,⟨Z1646,(R (R Z5621 u107 107) u117 117),Z1646,Z1646⟩,⟨Z2646,(R Z6568 u28 28),Z2646,Z2646⟩,⟨Z3661,(R Z7479 u40 40),Z3661,Z3661⟩⟩,⟨⟨Z880,(R Z5231 u117 117),Z880,Z880⟩,⟨Z1849,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1849,Z1849⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z6823,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,⟨Z3863,Z7620,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4945 u90 90),Z7784,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,(R Z5371 u90 90),Z1127,Z1127⟩,⟨Z2248,Z6172,Z2248,Z2248⟩,⟨Z3319,Z7089,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z578 76),(R Z5060 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1393,(R (R Z5498 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2487,Z6425,Z2487,Z2487⟩,⟨Z3521,Z7298,Z3521,Z3521⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5159 u84 84) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1700 65),Z5655,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2675,Z6632,Z2675,Z2675⟩,⟨Z3732,Z7520,Z3732,Z3732⟩⟩,⟨⟨Z941,Z5260,Z941,Z941⟩,⟨Z1873,(R (R Z5842 u63 63) u127 127),Z1873,Z1873⟩,⟨(R u57 Z2947 57),(R Z6847 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4175 u84 84) u117 117),(R Z7668 u40 40),(R (R Z4175 u84 84) u117 117),(R (R Z4175 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4549 u63 63) u127 127),(R Z7713 u40 40),(R u1 Z15 1)⟩,⟨(R Z996 u28 28),Z5298,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1954,Z5964,Z1954,Z1954⟩,⟨(R u57 Z3033 57),Z6873,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4980,Z7820,(R (R u7 Z317 7) u23 23)⟩,⟨(R u56 Z1201 56),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2308,(R Z6256 u28 28),Z2308,Z2308⟩,⟨Z3375,(R Z7165 u40 40),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5086 u84 84) u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u126 Z1541 126),(R Z5552 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2542 121),Z6480,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,Z7384,Z3579,Z3579⟩⟩,⟨⟨(R u76 Z797 76),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1771,(R Z5717 u107 107),Z1771,Z1771⟩,⟨(R (R Z2718 u84 84) u120 120),Z6725,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3783,Z7565,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4906 u84 84),(R (R Z7742 u28 28) u98 98),(R u1 Z40 1)⟩,⟨Z1080,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1080,Z1080⟩,⟨(R (R Z2078 u72 72) u103 103),Z6016,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z3118 u122 122),Z6965,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u65 Z422 65),Z5004,(R Z7843 u40 40),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R Z5439 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2358 62),Z6316,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3427,(R Z7222 u40 40),Z3427,Z3427⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5111 u84 84) u117 117),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z5586 u63 63) u127 127),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2613,Z6527,Z2613,Z2613⟩,⟨Z3619,(R (R Z7448 u28 28) u40 40),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z851 65),Z5211,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R (R Z5746 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6795,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3832,(R Z7591 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z141,Z4929,(R Z7767 u28 28),Z141⟩,⟨Z1108,(R (R Z5354 u90 90) u107 107),Z1108,Z1108⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u122 122),Z6092,(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R u106 (R Z2186 u98 98) 106) u122 122)⟩,⟨(R u126 Z3197 126),(R Z7022 u40 40),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z5038 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1366 u28 28),(R Z5475 u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),Z6380,(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3472,Z7259,Z3472,Z3472⟩⟩,⟨⟨(R Z677 u30 30),(R Z5136 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1653,(R Z5628 u117 117),Z1653,Z1653⟩,⟨Z2660,Z6579,Z2660,Z2660⟩,⟨Z3670,(R Z7491 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z887,Z5240,Z887,Z887⟩,⟨Z1853,Z5818,Z1853,Z1853⟩,⟨(R (R u56 Z2900 56) u64 64),Z6833,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3873,(R Z7624 u40 40),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z269,Z4953,(R Z7788 u40 40),Z269⟩,⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5384 u90 90) u107 107),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R (R Z2266 u12 12) u42 42),Z6188,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3325,Z7112,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z582 76),(R Z5066 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1439 76),Z5509,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2497,(R Z6431 u40 40),Z2497,Z2497⟩,⟨Z3528,(R Z7322 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z713 7),(R Z5166 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1706 u98 98),(R Z5659 u117 117),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u56 Z2679 56),Z6648,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3738,(R Z7527 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z958,Z5266,Z958,Z958⟩,⟨Z1888,(R (R Z5852 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u121 Z2956 121),Z6852,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4195,Z7676,Z4195,Z4195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4619 u63 63) u107 107) u127 127),(R Z7718 u40 40),(R u65 Z21 65)⟩,⟨(R Z1044 u23 23),(R (R Z5306 u63 63) u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z1974 u110 110),Z5980,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z3059 121),Z6878,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4985,(R Z7824 u40 40),(R u7 Z339 7)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5420,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2318,Z6269,Z2318,Z2318⟩,⟨Z3384,Z7185,Z3384,Z3384⟩⟩,⟨⟨Z609,(R Z5091 u84 84),Z609,Z609⟩,⟨Z1554,Z5559,Z1554,Z1554⟩,⟨Z2564,(R Z6495 u28 28),Z2564,Z2564⟩,⟨Z3594,Z7400,Z3594,Z3594⟩⟩,⟨⟨Z811,(R Z5195 u90 90),Z811,Z811⟩,⟨Z1779,Z5725,Z1779,Z1779⟩,⟨Z2731,(R Z6743 u40 40),Z2731,Z2731⟩,⟨Z3789,(R Z7573 u40 40),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4912 u84 84) u107 107),(R (R Z7749 u28 28) u40 40),(R u1 Z44 1)⟩,⟨Z1089,(R Z5335 u90 90),Z1089,Z1089⟩,⟨Z2083,Z6032,Z2083,Z2083⟩,⟨(R Z3123 u122 122),Z6989,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z440,(R (R Z5011 u63 63) u127 127),(R Z7848 u40 40),Z440⟩,⟨(R (R Z1314 u28 28) u30 30),Z5447,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2401,Z6327,Z2401,Z2401⟩,⟨Z3443,(R Z7240 u98 98),Z3443,Z3443⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5118 u84 84) u107 107),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5593,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2626,(R Z6536 u28 28),Z2626,Z2626⟩,⟨Z3641,Z7458,Z3641,Z3641⟩⟩,⟨⟨Z866,Z5217,Z866,Z866⟩,⟨Z1826,(R Z5790 u107 107),Z1826,Z1826⟩,⟨(R u62 Z2792 62),Z6804,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3840,(R Z7595 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4936 u63 63) u127 127),(R Z7772 u98 98),Z164⟩,⟨Z1116,(R Z5358 u90 90),Z1116,Z1116⟩,⟨Z2194,Z6108,Z2194,Z2194⟩,⟨(R u126 Z3208 126),Z7026,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z519,Z5045,Z519,Z519⟩,⟨Z1375,Z5482,Z1375,Z1375⟩,⟨Z2461,Z6404,Z2461,Z2461⟩,⟨Z3500,(R Z7266 u98 98),Z3500,Z3500⟩⟩,⟨⟨Z683,(R Z5141 u84 84),Z683,Z683⟩,⟨Z1657,(R (R Z5637 u63 63) u127 127),Z1657,Z1657⟩,⟨Z2664,Z6592,Z2664,Z2664⟩,⟨Z3682,Z7506,Z3682,Z3682⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5246 u63 63) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1863,(R Z5824 u117 117),Z1863,Z1863⟩,⟨(R u57 Z2938 57),Z6837,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3877,Z7637,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z290,Z4959,(R (R Z7798 u40 40) u98 98),Z290⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5391 u90 90),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6208,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3333,(R (R Z7132 u28 28) u40 40),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z586 76),(R Z5071 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1461,Z5521,Z1461,Z1461⟩,⟨(R Z2502 u110 110),Z6444,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3545,(R Z7343 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z720 7),(R Z5172 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1724,Z1724⟩,⟨(R u56 Z2683 56),Z6664,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3752,Z7533,Z3752,Z3752⟩⟩,⟨⟨Z973,(R Z5279 u107 107),Z973,Z973⟩,⟨Z1897,(R Z5858 u117 117),Z1897,Z1897⟩,⟨(R u121 Z2960 121),(R (R Z6858 u40 40) u98 98),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4261 u90 90),(R Z7690 u28 28),(R Z4261 u90 90),(R Z4261 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4679 u117 117),Z7722,(R u65 Z32 65)⟩,⟨(R u87 Z1050 87),(R Z5313 u90 90),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨(R u7 Z1992 7),Z5996,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6911,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4991,Z7831,(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),Z5426,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2336,Z6280,Z2336,Z2336⟩,⟨Z3390,(R Z7197 u40 40),Z3390,Z3390⟩⟩,⟨⟨Z620,(R Z5097 u84 84),Z620,Z620⟩,⟨(R Z1574 u23 23),(R Z5568 u117 117),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2582,Z6508,Z2582,Z2582⟩,⟨Z3610,Z7417,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z823 1),(R Z5200 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,(R Z5734 u117 117),Z1790,Z1790⟩,⟨Z2741,Z6758,Z2741,Z2741⟩,⟨Z3806,Z7582,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4916 u84 84),(R Z7756 u28 28),(R u65 Z64 65)⟩,⟨(R Z1098 u30 30),(R Z5341 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6048,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6996 u28 28) u40 40),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R (R Z5028 u63 63) u107 107) u127 127),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1355,(R Z5455 u107 107),Z1355,Z1355⟩,⟨Z2408,Z6340,Z2408,Z2408⟩,⟨Z3451,Z7246,Z3451,Z3451⟩⟩,⟨⟨Z657,(R (R Z5123 u84 84) u117 117),Z657,Z657⟩,⟨Z1638,Z5601,Z1638,Z1638⟩,⟨Z2634,(R (R Z6551 u28 28) u40 40),Z2634,Z2634⟩,⟨Z3647,(R Z7474 u40 40),Z3647,Z3647⟩⟩,⟨⟨Z876,Z5222,Z876,Z876⟩,⟨Z1833,(R (R Z5798 u107 107) u117 117),Z1833,Z1833⟩,⟨Z2825,(R Z6813 u40 40),Z2825,Z2825⟩,⟨Z3859,(R Z7606 u98 98),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z4940 u90 90),Z7778,(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1123,(R Z5366 u90 90),Z1123,Z1123⟩,⟨Z2210,Z6128,Z2210,Z2210⟩,⟨(R u126 Z3306 126),Z7047,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1389,(R Z5490 u117 117),Z1389,Z1389⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z6412 u28 28),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3509,Z7282,Z3509,Z3509⟩⟩,⟨⟨Z695,(R Z5146 u84 84),Z695,Z695⟩,⟨(R u1 Z1666 1),(R (R Z5646 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2670,(R (R Z6612 u40 40) u98 98),Z2670,Z2670⟩,⟨Z3722,Z7516,Z3722,Z3722⟩⟩,⟨⟨Z917,Z5251,Z917,Z917⟩,⟨(R Z1868 u98 98),(R (R Z5831 u63 63) u127 127),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u57 Z2943 57),(R Z6842 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z4079,(R Z7650 u28 28),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4967,(R Z7806 u98 98),(R (R Z294 u69 69) u72 72)⟩,⟨Z1182,(R Z5397 u90 90),Z1182,Z1182⟩,⟨Z2285,Z6224,Z2285,Z2285⟩,⟨Z3351,Z7152,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5075 u84 84) u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1472 u30 30),(R (R Z5531 u63 63) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2507,Z6460,Z2507,Z2507⟩,⟨Z3563,(R Z7359 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z758,(R Z5178 u84 84),Z758,Z758⟩,⟨Z1735,(R Z5689 u117 117),Z1735,Z1735⟩,⟨Z2694,(R Z6680 u40 40),Z2694,Z2694⟩,⟨Z3760,Z7546,Z3760,Z3760⟩⟩,⟨⟨Z980,Z5285,Z980,Z980⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R Z5868 u63 63) u127 127),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6864 u40 40),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨(R Z4355 u117 117),(R Z7694 u28 28),(R Z4355 u117 117),(R Z4355 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4455 u117 117),(R Z7706 u98 98),(R u1 Z12 1)⟩,⟨(R Z992 u28 28),(R Z5294 u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1942,Z5942,Z1942,Z1942⟩,⟨(R u57 Z3021 57),Z6870,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4977,(R Z7813 u98 98),(R u7 Z302 7)⟩,⟨(R u56 Z1198 56),(R (R Z5404 u90 90) u117 117),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2297,Z6244,Z2297,Z2297⟩,⟨Z3359,Z7161,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5081 u84 84) u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 Z1530 126),Z5540,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2521 57),Z6472,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3572,Z7377,Z3572,Z3572⟩⟩,⟨⟨(R Z780 u12 12),(R Z5185 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1767,(R (R Z5701 u63 63) u127 127),Z1767,Z1767⟩,⟨(R (R Z2714 u84 84) u120 120),Z6709,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3776,(R Z7559 u40 40),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4731 u63 63) u127 127),(R Z7735 u28 28),(R u1 Z37 1)⟩,⟨Z1076,(R Z5319 u90 90),Z1076,Z1076⟩,⟨(R Z1998 u40 40),Z6008,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3115,(R Z6954 u40 40),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z415 65),(R Z4998 u117 117),Z7837,(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z5432,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2346 u110 110),Z6304,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3422,Z7216,Z3422,Z3422⟩⟩,⟨⟨Z632,(R Z5104 u84 84),Z632,Z632⟩,⟨(R u87 Z1581 87),(R Z5577 u117 117),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z6516 u40 40),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3616,(R Z7439 u40 40),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5742 u63 63) u127 127),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u62 Z2780 62),(R Z6788 u40 40),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3828,(R Z7588 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4922,(R (R Z7761 u28 28) u40 40),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1104,(R Z5350 u90 90),Z1104,Z1104⟩,⟨(R u106 Z2166 106),Z6076,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u62 Z3191 62),(R Z7015 u98 98),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z5035 u63 63) u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1363 u28 28),Z5462,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),Z6359,(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,⟨Z3469,(R (R Z7252 u28 28) u40 40),Z3469,Z3469⟩⟩,⟨⟨Z670,(R Z5132 u84 84),Z670,Z670⟩,⟨Z1649,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1649,Z1649⟩,⟨Z2647,(R Z6572 u98 98),Z2647,Z2647⟩,⟨Z3663,Z7486,Z3663,Z3663⟩⟩,⟨⟨Z881,(R (R Z5234 u63 63) u127 127),Z881,Z881⟩,⟨Z1850,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1850,Z1850⟩,⟨(R u56 Z2882 56),(R Z6829 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3864,Z7621,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z247,(R Z4946 u90 90),Z7785,Z247⟩,⟨Z1128,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1128,Z1128⟩,⟨Z2250,Z6176,Z2250,Z2250⟩,⟨Z3321,Z7096,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z579 76),(R Z5061 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u76 Z1426 76),(R (R Z5502 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2488,Z6427,Z2488,Z2488⟩,⟨Z3522,Z7301,Z3522,Z3522⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z5161 u84 84) u107 107) u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1701 65),Z5656,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2676,(R Z6636 u40 40),Z2676,Z2676⟩,⟨Z3733,(R Z7522 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R Z942 u23 23),Z5261,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1876,(R (R Z5846 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u57 Z2948 57),(R Z6848 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R (R (R Z4185 u63 63) u84 84) u127 127),(R Z7673 u40 40),(R (R (R Z4185 u63 63) u84 84) u127 127),(R (R (R Z4185 u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4551 u63 63) u127 127),Z7714,(R u1 Z16 1)⟩,⟨Z1023,(R Z5299 u117 117),Z1023,Z1023⟩,⟨Z1966,Z5968,Z1966,Z1966⟩,⟨(R u57 Z3034 57),(R Z6874 u40 40),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4982 u107 107),Z7821,(R u7 Z335 7)⟩,⟨(R u56 Z1202 56),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2310,Z6260,Z2310,Z2310⟩,⟨Z3376,Z7173,Z3376,Z3376⟩⟩,⟨⟨Z599,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z599,Z599⟩,⟨(R u126 Z1542 126),(R Z5553 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2547 121),Z6484,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,Z7387,Z3589,Z3589⟩⟩,⟨⟨Z800,(R (R (R Z5192 u63 63) u84 84) u127 127),Z800,Z800⟩,⟨Z1773,(R Z5718 u107 107),Z1773,Z1773⟩,⟨Z2722,Z6728,Z2722,Z2722⟩,⟨Z3784,Z7566,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4907 u84 84),(R (R (R Z7743 u28 28) u40 40) u98 98),(R u1 Z41 1)⟩,⟨Z1082,(R Z5332 u90 90),Z1082,Z1082⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6020,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R Z3119 u122 122),Z6968,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z5005,(R Z7844 u40 40),(R u65 Z424 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5442 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2362 62),(R Z6320 u98 98),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3428,Z7232,Z3428,Z3428⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5113 u84 84),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1606,Z5587,Z1606,Z1606⟩,⟨Z2619,Z6528,Z2619,Z2619⟩,⟨Z3620,(R Z7451 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z853 65),(R Z5213 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1820,(R Z5748 u117 117),Z1820,Z1820⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6796 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3833,(R (R Z7592 u28 28) u40 40),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z160,Z4930,(R Z7768 u28 28),Z160⟩,⟨Z1113,(R Z5355 u90 90),Z1113,Z1113⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),Z6097,(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,⟨(R u126 Z3199 126),Z7023,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z515 u12 12),Z5040,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1369,(R (R Z5477 u107 107) u117 117),Z1369,Z1369⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),Z6395,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3473,(R Z7260 u40 40),Z3473,Z3473⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1654,(R (R Z5631 u63 63) u127 127),Z1654,Z1654⟩,⟨Z2661,Z6580,Z2661,Z2661⟩,⟨Z3672,Z7495,Z3672,Z3672⟩⟩,⟨⟨Z897,Z5241,Z897,Z897⟩,⟨Z1854,(R Z5819 u117 117),Z1854,Z1854⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R Z6834 u40 40),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,⟨Z3874,(R Z7625 u40 40),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z270,Z4954,Z7791,Z270⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5388 u90 90) u107 107),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R (R Z2268 u12 12) u42 42),Z6192,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3326,Z7122,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z583 76),(R Z5067 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5513,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2498,(R Z6432 u40 40),Z2498,Z2498⟩,⟨Z3530,Z7326,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5168 u84 84) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1713,(R (R Z5662 u63 63) u127 127),Z1713,Z1713⟩,⟨Z2680,Z6652,Z2680,Z2680⟩,⟨Z3739,(R Z7528 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u87 Z961 87),(R (R Z5267 u63 63) u127 127),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1893,(R Z5853 u117 117),Z1893,Z1893⟩,⟨(R u121 Z2957 121),Z6853,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4231,Z7677,Z4231,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4645 u63 63) u127 127),Z7719,(R u65 Z22 65)⟩,⟨(R Z1046 u23 23),(R Z5308 u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R Z1975 u98 98) u110 110),Z5984,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6879,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4987 u117 117),(R Z7825 u40 40),(R u7 Z340 7)⟩,⟨Z1235,Z5423,Z1235,Z1235⟩,⟨Z2320,Z6271,Z2320,Z2320⟩,⟨Z3385,(R Z7192 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z611,(R (R Z5093 u84 84) u107 107),Z611,Z611⟩,⟨Z1556,Z5561,Z1556,Z1556⟩,⟨Z2570,(R Z6496 u28 28),Z2570,Z2570⟩,⟨Z3596,Z7405,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z814 1),(R Z5196 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,(R Z5728 u117 117),Z1782,Z1782⟩,⟨Z2732,Z6753,Z2732,Z2732⟩,⟨Z3801,(R Z7578 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4913 u84 84),(R Z7752 u28 28),(R u1 Z45 1)⟩,⟨Z1092,(R Z5338 u90 90),Z1092,Z1092⟩,⟨(R u57 Z2095 57),Z6036,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3124,Z6990,Z3124,Z3124⟩⟩,⟨⟨Z446,(R Z5021 u107 107),Z7849,Z446⟩,⟨Z1341,Z5449,Z1341,Z1341⟩,⟨Z2402,Z6328,Z2402,Z2402⟩,⟨Z3445,Z7241,Z3445,Z3445⟩⟩,⟨⟨Z652,(R Z5119 u84 84),Z652,Z652⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5597 u63 63) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2630,(R Z6545 u28 28),Z2630,Z2630⟩,⟨Z3642,(R Z7462 u98 98),Z3642,Z3642⟩⟩,⟨⟨Z869,(R Z5218 u117 117),Z869,Z869⟩,⟨Z1827,(R (R Z5792 u107 107) u117 117),Z1827,Z1827⟩,⟨(R u126 Z2815 126),Z6807,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3841,(R Z7596 u28 28),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4937 u90 90),(R Z7773 u98 98),(R Z165 u12 12)⟩,⟨Z1118,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1118,Z1118⟩,⟨Z2196,Z6112,Z2196,Z2196⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z7033,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5046 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1376,(R Z5484 u117 117),Z1376,Z1376⟩,⟨Z2467,Z6408,Z2467,Z2467⟩,⟨Z3501,(R Z7278 u40 40),Z3501,Z3501⟩⟩,⟨⟨Z686,(R Z5142 u84 84),Z686,Z686⟩,⟨Z1658,(R Z5639 u117 117),Z1658,Z1658⟩,⟨Z2665,Z6596,Z2665,Z2665⟩,⟨Z3684,(R Z7512 u28 28),Z3684,Z3684⟩⟩,⟨⟨(R Z913 u84 84),Z5247,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1864,Z5826,Z1864,Z1864⟩,⟨(R u57 Z2939 57),Z6838,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3878,Z7641,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z291,Z4960,(R Z7799 u98 98),Z291⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5393 u90 90) u117 117),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u106 Z2282 106),Z6209,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3335,Z7139,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1464,Z5524,Z1464,Z1464⟩,⟨(R Z2503 u110 110),Z6448,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3546,Z7347,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5174 u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1725,Z5680,Z1725,Z1725⟩,⟨(R u56 Z2684 56),Z6668,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3754,(R Z7540 u98 98),Z3754,Z3754⟩⟩,⟨⟨Z974,(R (R Z5281 u107 107) u117 117),Z974,Z974⟩,⟨Z1902,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1902,Z1902⟩,⟨(R u121 Z2961 121),(R Z6859 u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4263 u90 90),(R Z7691 u28 28),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4691 u63 63) u127 127),(R Z7724 u40 40),(R u65 Z33 65)⟩,⟨(R u87 Z1051 87),(R Z5314 u90 90),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u7 Z1993 7),(R Z6000 u98 98),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6926,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4993 u107 107),Z7832,(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z5427 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2339,Z6284,Z2339,Z2339⟩,⟨Z3412,Z7199,Z3412,Z3412⟩⟩,⟨⟨Z621,(R (R Z5098 u84 84) u117 117),Z621,Z621⟩,⟨(R (R Z1577 u23 23) u63 63),(R (R Z5571 u63 63) u127 127),(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨Z2586,Z6509,Z2586,Z2586⟩,⟨Z3611,(R Z7418 u40 40),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z825 1),(R Z5201 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1791,Z5736,Z1791,Z1791⟩,⟨Z2744,(R Z6759 u40 40),Z2744,Z2744⟩,⟨Z3809,(R Z7583 u40 40),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4917 u84 84) u117 117),(R Z7757 u28 28),(R u65 Z66 65)⟩,⟨(R Z1100 u30 30),(R (R Z5343 u90 90) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6052,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6999 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z5029,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1358,Z5456,Z1358,Z1358⟩,⟨Z2412,Z6348,Z2412,Z2412⟩,⟨Z3452,Z7247,Z3452,Z3452⟩⟩,⟨⟨Z659,(R Z5125 u84 84),Z659,Z659⟩,⟨Z1639,(R Z5604 u117 117),Z1639,Z1639⟩,⟨Z2635,(R (R Z6552 u28 28) u40 40),Z2635,Z2635⟩,⟨Z3649,Z7475,Z3649,Z3649⟩⟩,⟨⟨Z877,Z5224,Z877,Z877⟩,⟨Z1834,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1834,Z1834⟩,⟨(R u56 Z2826 56),Z6815,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3860,Z7612,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4941 u90 90),Z7779,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,(R Z5367 u90 90),Z1124,Z1124⟩,⟨Z2213,Z6136,Z2213,Z2213⟩,⟨(R (R Z3315 u120 120) u127 127),Z7062,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5056 u63 63) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1390,(R (R Z5493 u63 63) u127 127),Z1390,Z1390⟩,⟨(R (R Z2480 u40 40) u64 64),Z6416,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3512,(R Z7283 u40 40),Z3512,Z3512⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1668 1),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u56 Z2671 56),(R Z6615 u98 98),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3725,(R Z7517 u40 40),Z3725,Z3725⟩⟩,⟨⟨Z926,Z5253,Z926,Z926⟩,⟨Z1869,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1869,Z1869⟩,⟨(R u57 Z2944 57),(R (R Z6843 u28 28) u40 40),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R (R Z4119 u63 63) u127 127),Z7654,(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4968,(R (R Z7808 u40 40) u98 98),(R (R Z295 u69 69) u72 72)⟩,⟨Z1193,(R (R Z5399 u90 90) u117 117),Z1193,Z1193⟩,⟨(R u76 Z2286 76),Z6228,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3352,(R Z7153 u40 40),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5076 u84 84) u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1495,(R Z5533 u107 107),Z1495,Z1495⟩,⟨(R u57 Z2509 57),(R Z6464 u98 98),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,Z7364,Z3564,Z3564⟩⟩,⟨⟨Z772,(R (R Z5179 u84 84) u117 117),Z772,Z772⟩,⟨(R Z1736 u42 42),(R (R Z5692 u63 63) u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2695,(R Z6683 u40 40),Z2695,Z2695⟩,⟨Z3762,Z7549,Z3762,Z3762⟩⟩,⟨⟨Z982,Z5287,Z982,Z982⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6865,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4369,(R Z7695 u28 28),Z4369,Z4369⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36973 ok36973)
