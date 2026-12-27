import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s30459 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126456722931776) (lf 57349) (lf 57349)) (node (lf 103915728511141) (lf 1103473179177041956) (lf 103915728511141) (lf 103915728511141)) (node (lf 66526963769417) (lf 855765298430066708) (lf 66526963769417) (lf 66526963769417)) (lf 3260687)) (node (node (lf 1302673) (lf 125359358771296) (lf 1302673) (lf 1302673)) (node (lf 100617327796375) (lf 138001998348358) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690018385) (lf 104460584468512) (lf 53332690018385) (lf 53332690018385)) (lf 3244363)) (node (node (lf 14563844233) (lf 1103475376321282056) (lf 14563844233) (lf 14563844233)) (node (lf 14161584323) (lf 792708304429383688) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545496207402) (lf 882809992917844030) (lf 1630363545496207402) (lf 1630363545496207402)) (lf 8486322014807327686684)) (node (node (lf 11208532131) (lf 134700107366420) (lf 11208532131) (lf 11208532131)) (node (lf 118760746303624) (lf 675616915288408076) (lf 118760746303624) (lf 118760746303624)) (lf 1693419988264484952) (lf 126455380754476))) (node (node (node (lf 1089541) (lf 9371954901322555981888) (lf 1089541) (lf 1089541)) (node (lf 7449485359) (lf 137999715794980) (lf 7449485359) (lf 7449485359)) (node (lf 51133398278219) (lf 828753600967917590) (lf 51133398278219) (lf 51133398278219)) (lf 3277083)) (node (node (lf 5436088337) (lf 9371927890719907987540) (lf 5436088337) (lf 5436088337)) (node (lf 21072691226) (lf 134702925938750) (lf 21072691226) (lf 21072691226)) (node (lf 15369789635) (lf 828759099465662500) (lf 15369789635) (lf 15369789635)) (lf 3318163)) (node (node (lf 120407194820755) (lf 1103503963624030216) (lf 120407194820755) (lf 120407194820755)) (node (lf 125907571875973) (lf 8191102041038283653128) (lf 125907571875973) (lf 125907571875973)) (node (lf 17114718415) (lf 12348883024) (lf 17114718415) (lf 17114718415)) (lf 126454307012636)) (node (node (lf 125905692565637) (lf 134700241387542) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989323) (lf 972854491231813644) (lf 6375989323) (lf 6375989323)) (lf 2007277) (lf 7822284278442500816950))) (node (node (node (lf 11074117765) (lf 119860189937736) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 137999850012710) (lf 16040583343) (lf 16040583343)) (node (lf 6241869853) (lf 972859989864153110) (lf 6241869853) (lf 6241869853)) (lf 3375413)) (node (node (lf 14161207443) (lf 136354475212896) (lf 14161207443) (lf 14161207443)) (node (lf 106115691372703) (lf 1130522267282505802) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892455) (lf 909828290939273254) (lf 1892455) (lf 1892455)) (lf 3391859)) (node (node (lf 990878240020267148) (lf 1130496974353940492) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1035941177416278210) (lf 7305793433487435923464) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 2007267) (lf 7969885260326791331908) (lf 2007267) (lf 2007267)) (lf 7084369473998944649260)) (node (node (lf 3288653861) (lf 134702523695130) (lf 3288653861) (lf 3288653861)) (node (lf 12396644407632502259728) (lf 909804097522712588) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 140203773386943) (lf 136351656640566))) (node (node (node (lf 13490069641) (lf 119860995244116) (lf 13490069641) (lf 13490069641)) (node (lf 2523156) (lf 1130525563669954602) (lf 2523156) (lf 2523156)) (node (lf 123710025195727) (lf 891797395594592282) (lf 123710025195727) (lf 123710025195727)) (lf 3408193)) (node (node (lf 10256632915856606773254) (lf 9150621013826612281444) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 175926222913568) (lf 1130534363252768862) (lf 175926222913568) (lf 175926222913568)) (node (lf 1071983720075411622) (lf 101166479114282) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539325)) (node (node (lf 12819095707) (lf 1130488178797658132) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874309) (lf 666609712812425228) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007253) (lf 999910174259544138) (lf 2007253) (lf 2007253)) (lf 8486403088396713525292)) (node (node (lf 11678351531) (lf 138000520839200) (lf 11678351531) (lf 11678351531)) (node (lf 12544200349672429617172) (lf 747678904554356756) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3547567) (lf 9371972910223507357750)))) (node (node (node (node (lf 548871) (lf 8265096213702441074752) (lf 548871) (lf 548871)) (node (lf 130304007577741) (lf 1130500274499485732) (lf 130304007577741) (lf 130304007577741)) (node (lf 136904298930389) (lf 909808493958610964) (lf 136904298930389) (lf 136904298930389)) (lf 3195157)) (node (node (lf 1695903) (lf 126459138850916) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925158) (lf 16845832272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287299617) (lf 111057654333472) (lf 53332287299617) (lf 53332287299617)) (lf 3244369)) (node (node (lf 118757323341960) (lf 138001058430984) (lf 118757323341960) (lf 118757323341960)) (node (lf 15235342531) (lf 74773770272776) (lf 15235342531) (lf 15235342531)) (node (lf 892973) (lf 972881985465417790) (lf 892973) (lf 892973)) (lf 7822284264148849655836)) (node (node (lf 11476983971) (lf 137998775877654) (lf 11476983971) (lf 11476983971)) (node (lf 6107521091) (lf 7010456379322219577356) (lf 6107521091) (lf 6107521091)) (lf 136905775325369) (lf 9150566939844758159404))) (node (node (node (lf 4630585349) (lf 9372062987713613070400) (lf 4630585349) (lf 4630585349)) (node (lf 4228243495) (lf 134701181108260) (lf 4228243495) (lf 4228243495)) (node (lf 122610379350227) (lf 792716003158392854) (lf 122610379350227) (lf 122610379350227)) (lf 3244321)) (node (node (lf 11879456905) (lf 8486529211176512684116) (lf 11879456905) (lf 11879456905)) (node (lf 12684992669) (lf 134703328395332) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 101166076461092) (lf 1876069) (lf 1876069)) (lf 3424613)) (node (node (lf 119857237680274) (lf 1103512759717183496) (lf 119857237680274) (lf 119857237680274)) (node (lf 1026930679425286276) (lf 792708308187611144) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040960177) (lf 891817185193279550) (lf 16040960177) (lf 16040960177)) (lf 8412670146501176623132)) (node (node (lf 125355869642884) (lf 1130525562327777302) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449862223) (lf 828753600296828940) (lf 7449862223) (lf 7449862223)) (lf 1941693) (lf 8412580088802280210486))) (node (node (node (lf 13221798021) (lf 139651399532616) (lf 13221798021) (lf 13221798021)) (node (lf 4362477585) (lf 1103512761730449446) (lf 4362477585) (lf 4362477585)) (node (lf 15101305051) (lf 101165404782618) (lf 15101305051) (lf 15101305051)) (lf 3506485)) (node (node (lf 1220629) (lf 139653278580836) (lf 1220629) (lf 1220629)) (node (lf 140200551833775) (lf 1130534361910591562) (lf 140200551833775) (lf 140200551833775)) (node (lf 57731273252903) (lf 101166210678822) (lf 57731273252903) (lf 57731273252903)) (lf 3424633)) (node (node (lf 1302559) (lf 1130512367516958732) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 882780300735184904) (lf 1646665) (lf 1646665)) (node (lf 2023651) (lf 107759119499332) (lf 2023651) (lf 2023651)) (lf 8043600165833586163756)) (node (node (lf 7046832167) (lf 1130514567479771162) (lf 7046832167) (lf 7046832167)) (node (lf 14698586323) (lf 675621310113693716) (lf 14698586323) (lf 14698586323)) (lf 1148555359906676926) (lf 119858981978166))) (node (node (node (lf 1206980094371930116) (lf 136353669906516) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1396180759832092710) (lf 1130507971886301232) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 140202833862815) (lf 101166210138144) (lf 140202833862815) (lf 140202833862815)) (lf 3178821)) (node (node (lf 10671546515) (lf 1103463281693196296) (lf 10671546515) (lf 10671546515)) (node (lf 106115557171377) (lf 630578716770140168) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500755017) (lf 855785096081817648) (lf 66527500755017) (lf 66527500755017)) (lf 3441023)) (node (node (lf 14966841503) (lf 1130494775867523092) (lf 14966841503) (lf 14966841503)) (node (lf 57729259970569) (lf 6493920523659648335884) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121147447) (lf 118754235842640) (lf 8121147447) (lf 8121147447)) (lf 1409068)) (node (node (lf 26941055131685) (lf 138001460477984) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510599237829) (lf 891794094777696276) (lf 121510599237829) (lf 121510599237829)) (lf 3227913) (lf 7822320312737077985344)))) (node (node (node (node (lf 9518817198302440767492) (lf 123158187999296) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8707655931444491223180) (lf 1130507971080994852) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16711885013) (lf 972858890352525332) (lf 16711885013) (lf 16711885013)) (lf 3211543)) (node (node (lf 1140957193) (lf 139653412798566) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 16443179112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101313244) (lf 6272640672762163413028) (lf 15101313244) (lf 15101313244)) (lf 3391829)) (node (node (lf 118759605043336) (lf 1130511267736879112) (lf 118759605043336) (lf 118759605043336)) (node (lf 55531042054213) (lf 738665111048454152) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676909) (lf 891820490707484740) (lf 15906676909) (lf 15906676909)) (lf 109961632350236)) (node (node (lf 15235113123) (lf 1130494776001740822) (lf 15235113123) (lf 15235113123)) (node (lf 14631395522) (lf 7969687071156861091852) (lf 14631395522) (lf 14631395522)) (lf 136905573990584) (lf 9371954890327439704108))) (node (node (node (lf 2483200005) (lf 125357748158536) (lf 2483200005) (lf 2483200005)) (node (lf 11879702695) (lf 1130496976098770982) (lf 11879702695) (lf 11879702695)) (node (lf 9224371956933029675210) (lf 101165136936982) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260711)) (node (node (lf 1812111379) (lf 9372062998708729348180) (lf 1812111379) (lf 1812111379)) (node (lf 4362592303) (lf 1130514570432561222) (lf 4362592303) (lf 4362592303)) (node (lf 13134568224772871192612) (lf 999889284209819684) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3359083)) (node (node (lf 18143888236557) (lf 1103464381473275916) (lf 18143888236557) (lf 18143888236557)) (node (lf 1630279) (lf 101164197216264) (lf 1630279) (lf 1630279)) (node (lf 1949872) (lf 972881979022901310) (lf 1949872) (lf 1949872)) (lf 136349911810076)) (node (node (lf 88859811120685952352403462) (lf 134700509429786) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972615) (lf 101164465651724) (lf 14966972615) (lf 14966972615)) (lf 69826975096895) (lf 8486403093894271664182))) (node (node (node (lf 319495) (lf 9371954905720602493000) (lf 319495) (lf 319495)) (node (lf 12953460909) (lf 138001058709546) (lf 12953460909) (lf 12953460909)) (node (lf 15101304989) (lf 84667764310042) (lf 15101304989) (lf 15101304989)) (lf 3424567)) (node (node (lf 14295408787) (lf 9150621008329054142554) (lf 14295408787) (lf 14295408787)) (node (lf 1144019871287656606) (lf 138003608223824) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 131407143526567) (lf 855775195645329446) (lf 131407143526567) (lf 131407143526567)) (lf 3539321)) (node (node (lf 6375612447) (lf 137998105182220) (lf 6375612447) (lf 6375612447)) (node (lf 40136939708425) (lf 891787499989942280) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056403) (lf 8191264204709729747014) (lf 2056403) (lf 2056403)) (lf 105564659515436)) (node (node (lf 7046733833) (lf 134700510019610) (lf 7046733833) (lf 7046733833)) (node (lf 14698569875) (lf 828747003763834900) (lf 14698569875) (lf 14698569875)) (lf 3219847) (lf 136351656640566))) (node (node (node (lf 95118293049477) (lf 1867876) (lf 95118293049477) (lf 95118293049477)) (node (lf 101717107957927) (lf 1130522265537675312) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008928926708908190) (lf 96762392346656) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342661)) (node (node (lf 100066162565266) (lf 1103466580228128776) (lf 100066162565266) (lf 100066162565266)) (node (lf 106115624272048) (lf 630578721601978376) (lf 106115624272048) (lf 106115624272048)) (node (lf 8121032805) (lf 891809488611885104) (lf 8121032805) (lf 8121032805)) (lf 8412490002516081475612)) (node (node (lf 10625756950164884652048) (lf 1130507970007253012) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57730333745161) (lf 7305577262904345001996) (lf 57730333745161) (lf 57730333745161)) (lf 17114800375) (lf 126455380754476)) (node (node (lf 59926403915789) (lf 16442327072) (lf 59926403915789) (lf 59926403915789)) (node (lf 9003002018649834406036) (lf 828753600833699860) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195149) (lf 8486403099391829803072)))) (node (node (node (node (lf 1335443) (lf 139650862661696) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 1130512369127571492) (lf 1433647) (lf 1433647)) (node (lf 16711885001) (lf 693636812966674454) (lf 16711885001) (lf 16711885001)) (lf 3326231)) (node (node (lf 2214731785) (lf 125358553464916) (lf 2214731785) (lf 2214731785)) (node (lf 16711688377) (lf 138001460625470) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 8191102056431446442020) (lf 6913040483) (lf 6913040483)) (lf 3277145)) (node (node (lf 10404368998033204142098) (lf 134699301863432) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 125907571876035) (lf 6494001586253917896712) (lf 125907571876035) (lf 125907571876035)) (node (lf 13503584176538181550126) (lf 1071965575314260038) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1277980)) (node (node (lf 303109) (lf 138001058545686) (lf 303109) (lf 303109)) (node (lf 5436465223) (lf 855760899175350284) (lf 5436465223) (lf 5436465223)) (lf 25502253148) (lf 9371981911925203976236))) (node (node (node (lf 10000343173) (lf 116561655005256) (lf 10000343173) (lf 10000343173)) (node (lf 12819226795) (lf 1130507971215212582) (lf 12819226795) (lf 12819226795)) (node (lf 9224371956382669815962) (lf 891795196571336726) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3457321)) (node (node (lf 12013707411) (lf 136354072559706) (lf 12013707411) (lf 12013707411)) (node (lf 8523341879) (lf 138001997692998) (lf 8523341879) (lf 8523341879)) (node (lf 1099008066820260004) (lf 792724800862027814) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3309935)) (node (node (lf 103914386186381) (lf 134699569905676) (lf 103914386186381) (lf 103914386186381)) (node (lf 12027736546106338197510) (lf 7305766411889671651336) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 811091) (lf 8191327250706466537534) (lf 811091) (lf 811091)) (lf 8486529180390187106332)) (node (node (lf 126455515504802) (lf 1103473178505953306) (lf 126455515504802) (lf 126455515504802)) (node (lf 1513262256791076936) (lf 855760901994168332) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 1720444884563509310) (lf 119858981978166))) (node (node (node (lf 4899086345) (lf 9150620998433449492552) (lf 4899086345) (lf 4899086345)) (node (lf 12282388643) (lf 1130514568553513002) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701915) (lf 828753601236353050) (lf 69825498701915) (lf 69825498701915)) (lf 3473723)) (node (node (lf 14295408773) (lf 9371972933313251541088) (lf 14295408773) (lf 14295408773)) (node (lf 1581121) (lf 1103503968992739416) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 972868785957175334) (lf 131407143297191) (lf 131407143297191)) (lf 3391869)) (node (node (lf 4228112407) (lf 134699570495500) (lf 4228112407) (lf 4228112407)) (node (lf 57730333745223) (lf 972852293282758664) (lf 57730333745223) (lf 57730333745223)) (node (lf 1728691) (lf 108858631127110) (lf 1728691) (lf 1728691)) (lf 9150449846254446313516)) (node (node (lf 1400875) (lf 137999715434528) (lf 1400875) (lf 1400875)) (node (lf 48933972254741) (lf 693635711844433940) (lf 48933972254741) (lf 48933972254741)) (lf 3285391) (lf 8486511180285328752694))) (node (node (node (lf 94568470151309) (lf 123159932829786) (lf 94568470151309) (lf 94568470151309)) (node (lf 101717107859607) (lf 134702926594110) (lf 101717107859607) (lf 101717107859607)) (node (lf 1144036915530023070) (lf 12348882976) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3260743)) (node (node (lf 12416376969) (lf 1103472077786349576) (lf 12416376969) (lf 12416376969)) (node (lf 5033730115) (lf 7305586267904576503816) (lf 5033730115) (lf 5033730115)) (node (lf 7315480619) (lf 999895880608383024) (lf 7315480619) (lf 7315480619)) (lf 7379517370382741323804)) (node (node (lf 1335331) (lf 134700107169812) (lf 1335331) (lf 1335331)) (node (lf 119310502109321) (lf 8191020978444014092300) (lf 119310502109321) (lf 119310502109321)) (lf 17114783927) (lf 9150539918246993887276)) (node (node (lf 97318390292645) (lf 134705073340448) (lf 97318390292645) (lf 97318390292645)) (node (lf 1777753) (lf 792714905257377812) (lf 1777753) (lf 1777753)) (lf 3326221) (lf 1572928))))) (node (node (node (node (node (lf 155653) (lf 136352327729216) (lf 155653) (lf 155653)) (node (lf 97318390243469) (lf 1130494776941264932) (lf 97318390243469) (lf 97318390243469)) (node (lf 1549291054346960968) (lf 855765300040679444) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3293455)) (node (node (lf 1433745) (lf 126458870415456) (lf 1433745) (lf 1433745)) (node (lf 105015642742935) (lf 134703731900490) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690018337) (lf 108857020432416) (lf 53332690018337) (lf 53332690018337)) (lf 3260747)) (node (node (lf 14564139157) (lf 1130496974085505032) (lf 14564139157) (lf 14564139157)) (node (lf 15235326147) (lf 101164196823048) (lf 15235326147) (lf 15235326147)) (node (lf 1630362445313294378) (lf 891817192172601406) (lf 1630362445313294378) (lf 1630362445313294378)) (lf 9371765730346996776988)) (node (node (lf 11476967587) (lf 137998642249748) (lf 11476967587) (lf 11476967587)) (node (lf 118760746287240) (lf 6051225687487578062860) (lf 118760746287240) (lf 118760746287240)) (lf 206716307161192) (lf 136350985551916))) (node (node (node (lf 872488965) (lf 8486529200181396406336) (lf 872488965) (lf 872488965)) (node (lf 3154468903) (lf 1103500666968145956) (lf 3154468903) (lf 3154468903)) (node (lf 52232909905995) (lf 747680008495218710) (lf 52232909905995) (lf 52232909905995)) (lf 3326235)) (node (node (lf 5436219409) (lf 8412724220483030745172) (lf 5436219409) (lf 5436219409)) (node (lf 21072527386) (lf 138001460822078) (lf 21072527386) (lf 21072527386)) (node (lf 15369789603) (lf 792723701350400036) (lf 15369789603) (lf 15369789603)) (lf 3342687)) (node (node (lf 86871888846994) (lf 1130525561388253192) (lf 86871888846994) (lf 86871888846994)) (node (lf 125908377182341) (lf 747672311913824264) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114718383) (lf 130854232637520) (lf 17114718383) (lf 17114718383)) (lf 136349911810076)) (node (node (lf 94569074278532) (lf 137998776270870) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731147) (lf 76972793528332) (lf 7449731147) (lf 7449731147)) (lf 2007261) (lf 105565330604086))) (node (node (node (lf 13221601413) (lf 123158724870216) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 1103500667102363686) (lf 1450033) (lf 1450033)) (node (lf 6510321749) (lf 999881587628425238) (lf 6510321749) (lf 6510321749)) (lf 3391797)) (node (node (lf 12013756563) (lf 139653010145376) (lf 12013756563) (lf 12013756563)) (node (lf 140200686117047) (lf 1130525565817438282) (lf 140200686117047) (lf 140200686117047)) (node (lf 57731273482279) (lf 101166210482214) (lf 57731273482279) (lf 57731273482279)) (lf 3252619)) (node (node (lf 990895282651873428) (lf 134702523580428) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 126457260597442) (lf 882780299124572168) (lf 126457260597442) (lf 126457260597442)) (node (lf 2007251) (lf 891820485338775620) (lf 2007251) (lf 2007251)) (lf 7379517379178834346028)) (node (node (lf 2617548809) (lf 138001058578458) (lf 2617548809) (lf 2617548809)) (node (lf 1513262256791027728) (lf 76972793921548) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 1148555360443678942) (lf 139650191573046))) (node (node (node (lf 109960827576452) (lf 123159530176596) (lf 109960827576452) (lf 109960827576452)) (node (lf 20669825044) (lf 134701583761450) (lf 20669825044) (lf 20669825044)) (node (lf 140202833862875) (lf 747687700647411744) (lf 140202833862875) (lf 140202833862875)) (lf 3440961)) (node (node (lf 1252017190627065862) (lf 9372063008604333998182) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 106115691421881) (lf 138004682096744) (lf 106115691421881) (lf 106115691421881)) (node (lf 1108012517094375590) (lf 891806191687614506) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359103)) (node (node (lf 14966579355) (lf 137998641659924) (lf 14966579355) (lf 14966579355)) (node (lf 44535120437257) (lf 6051198665889813790732) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023543) (lf 111057654382666) (lf 2023543) (lf 2023543)) (lf 9150485875051465343020)) (node (node (lf 11544125602) (lf 16443179040) (lf 11544125602) (lf 11544125602)) (node (lf 119311307530437) (lf 101165002129428) (lf 119311307530437) (lf 119311307530437)) (lf 3383707) (lf 9371981917422762115126)))) (node (node (node (node (lf 286739) (lf 8412670166292385923136) (lf 286739) (lf 286739)) (node (lf 130303739076749) (lf 134702523777060) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101272277) (lf 909808495569223700) (lf 15101272277) (lf 15101272277)) (lf 3227925)) (node (node (lf 1695919) (lf 136354743648356) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925142) (lf 134704671424600) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12986944728738600517664) (lf 6979977248) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3260753)) (node (node (lf 118759605059732) (lf 1103486371437723656) (lf 118759605059732) (lf 118759605059732)) (node (lf 14161633475) (lf 6125057697579801018376) (lf 14161633475) (lf 14161633475)) (node (lf 7315693613) (lf 999903583229689918) (lf 7315693613) (lf 7315693613)) (lf 8265006121918684200988)) (node (node (lf 12013854883) (lf 1103472078725873686) (lf 12013854883) (lf 12013854883)) (node (lf 1486237360290619458) (lf 7231817308207136849932) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 136905708437720) (lf 9371927868729675431980))) (node (node (node (lf 1409392645) (lf 1638472) (lf 1409392645) (lf 1409392645)) (node (lf 7449468967) (lf 137999715991588) (lf 7449468967) (lf 7449468967)) (node (lf 122610245066955) (lf 792716004769005590) (lf 122610245066955) (lf 122610245066955)) (lf 3277089)) (node (node (lf 96766755176584) (lf 9150611997831264501844) (lf 96766755176584) (lf 96766755176584)) (node (lf 105565801250972) (lf 1103500669115629636) (lf 105565801250972) (lf 105565801250972)) (node (lf 57731139018789) (lf 7969849213937586257956) (lf 57731139018789) (lf 57731139018789)) (lf 3457381)) (node (node (lf 119857371898002) (lf 1130534357481406472) (lf 119857371898002) (lf 119857371898002)) (node (lf 8412670170696942895236) (lf 855785093397463048) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1949932) (lf 891817186803892286) (lf 1949932) (lf 1949932)) (lf 119857237147676)) (node (node (lf 1368103) (lf 134700241584150) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 7010510422517748121612) (lf 13893198023) (lf 13893198023)) (lf 1810621) (lf 8486367065097252634678))) (node (node (node (lf 7231862348606289805445) (lf 8265123239698251857992) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11215908654132681342992) (lf 1130534359494672422) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832853205) (lf 855768595756744730) (lf 14832853205) (lf 14832853205)) (lf 3522869)) (node (node (lf 5704491029) (lf 136354877866086) (lf 5704491029) (lf 5704491029)) (node (lf 140200551833759) (lf 134704670638160) (lf 140200551833759) (lf 140200551833759)) (node (lf 61029808136231) (lf 1071957877524906022) (lf 61029808136231) (lf 61029808136231)) (lf 3449251)) (node (node (lf 2214846491) (lf 1103492968776024076) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453701) (lf 891787498379329544) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023635) (lf 972885278631592004) (lf 2023635) (lf 2023635)) (lf 8412535047308448284716)) (node (node (lf 7046750217) (lf 137999044706330) (lf 7046750217) (lf 7046750217)) (node (lf 14295916739) (lf 675621313334919188) (lf 14295916739) (lf 14295916739)) (lf 3162371) (lf 123157516910646))) (node (node (node (lf 1206988890464952324) (lf 139652204838996) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 1396180759832092694) (lf 1130512369932877872) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 140202699612367) (lf 91264834125856) (lf 140202699612367) (lf 140202699612367)) (lf 3195205)) (node (node (lf 12282159251) (lf 1130484879457419272) (lf 12282159251) (lf 12282159251)) (node (lf 869299194305118384) (lf 6051162634893771505672) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8121032807) (lf 101166881570864) (lf 8121032807) (lf 8121032807)) (lf 3539327)) (node (node (lf 999903581552459926) (lf 1130496974890811412) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57730333810761) (lf 828743704692031500) (lf 57730333810761) (lf 57730333810761)) (node (lf 8523800679) (lf 122052770775120) (lf 8523800679) (lf 8523800679)) (lf 119858310889516)) (node (node (lf 26941055131661) (lf 134703328296992) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307415701) (lf 81369229426708) (lf 119311307415701) (lf 119311307415701)) (lf 3260681) (lf 109964048269376)))) (node (node (node (node (lf 1204357) (lf 125357211287616) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486540) (lf 1103489671851704356) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 136904298930377) (lf 693636808134836246) (lf 136904298930377) (lf 136904298930377)) (lf 3227927)) (node (node (lf 2214731789) (lf 139654620758136) (lf 2214731789) (lf 2214731789)) (node (lf 12953526455) (lf 1130511271360757822) (lf 12953526455) (lf 12953526455)) (node (lf 15101313240) (lf 6494001601647080685604) (lf 15101313240) (lf 15101313240)) (lf 3490133)) (node (node (lf 1269787) (lf 1103490769484300296) (lf 1269787) (lf 1269787)) (node (lf 11953868501719538221060) (lf 8191093033839028895752) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1957999) (lf 107764488208452) (lf 1957999) (lf 1957999)) (lf 8486403079600620503068)) (node (node (lf 8338730055520019054755) (lf 1130496975025029142) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119860593516738) (lf 738667307118886924) (lf 119860593516738) (lf 119860593516738)) (lf 2089211) (lf 9150611975841031946284))) (node (node (node (lf 4630683653) (lf 126457259802696) (lf 4630683653) (lf 4630683653)) (node (lf 12819243183) (lf 1130500274633703462) (lf 12819243183) (lf 12819243183)) (node (lf 9224371956933029675162) (lf 855766397941694486) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309863)) (node (node (lf 1812127763) (lf 123159932829786) (lf 1812127763) (lf 1812127763)) (node (lf 8523358271) (lf 138001997496390) (lf 8523358271) (lf 8523358271)) (node (lf 125909316706469) (lf 828755801064947750) (lf 125909316706469) (lf 125909316706469)) (lf 3391851)) (node (node (lf 15944730714125) (lf 1130485979237498892) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027628456416746422278) (lf 972878683709308936) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1933488) (lf 999903577189777470) (lf 1933488) (lf 1933488)) (lf 8265123215508996046876)) (node (node (lf 127005875298467) (lf 137999044313114) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714439) (lf 972878683977744396) (lf 16040714439) (lf 16040714439)) (lf 69826438225983) (lf 9371846809433940754486))) (node (node (node (lf 581639) (lf 8486529204579442917448) (lf 581639) (lf 581639)) (node (lf 11879686289) (lf 1130507971483648042) (lf 11879686289) (lf 11879686289)) (node (lf 14832803997) (lf 972862187813208090) (lf 14832803997) (lf 14832803997)) (lf 3522871)) (node (node (lf 117108525670547) (lf 9371981937213971415130) (lf 117108525670547) (lf 117108525670547)) (node (lf 1144019871287591070) (lf 16442523728) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 127008828350631) (lf 891803992664358950) (lf 127008828350631) (lf 127008828350631)) (lf 3187075)) (node (node (lf 2080595991) (lf 1103500665357533196) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852103) (lf 972852292208951304) (lf 48933703852103) (lf 48933703852103)) (node (lf 2056371) (lf 909835983359918150) (lf 2056371) (lf 2056371)) (lf 8043645201829859950636)) (node (node (lf 7046832137) (lf 137999044902938) (lf 7046832137) (lf 7046832137)) (node (lf 981901281160872082) (lf 7010456383720266088468) (lf 981901281160872082) (lf 981901281160872082)) (lf 3227907) (lf 139650191573046))) (node (node (node (lf 774704907479523460) (lf 1884262) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101717107957911) (lf 1130525564072607792) (lf 101717107957911) (lf 101717107957911)) (node (lf 1144037465621479582) (lf 96764002959392) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3162439)) (node (node (lf 10134659209) (lf 1130488177992351752) (lf 10134659209) (lf 10134659209)) (node (lf 106115490054320) (lf 5682263782215928414216) (lf 106115490054320) (lf 106115490054320)) (node (lf 7047258185) (lf 891809490222497840) (lf 7047258185) (lf 7047258185)) (lf 9150359765465805717532)) (node (node (lf 87046201075363972919820304) (lf 1103489670777962516) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 119310502125765) (lf 7453151215494289850380) (lf 119310502125765) (lf 119310502125765)) (lf 16712130791) (lf 136350985551916)) (node (node (lf 11068532859376786292772) (lf 16844980256) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9002984002601856041108) (lf 747678908983590932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244301) (lf 9150485886046581620800)))) (node (node (node (node (lf 1597587) (lf 9371927879724791709760) (lf 1597587) (lf 1597587)) (node (lf 3288719403) (lf 1103492970386636836) (lf 3288719403) (lf 3288719403)) (node (lf 1117015867454554312) (lf 855766396733489174) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3162395)) (node (node (lf 3288473609) (lf 126458065109076) (lf 3288473609) (lf 3288473609)) (node (lf 136352328261814) (lf 1103500668712976446) (lf 136352328261814) (lf 136352328261814)) (node (lf 827491) (lf 747687705076613156) (lf 827491) (lf 827491)) (lf 3359067)) (node (node (lf 87421711769747) (lf 137997836746760) (lf 87421711769747) (lf 87421711769747)) (node (lf 125908377182403) (lf 828753600028393480) (lf 125908377182403) (lf 125908377182403)) (node (lf 17114718439) (lf 111063023091786) (lf 17114718439) (lf 17114718439)) (lf 119857237147676)) (node (node (lf 827429) (lf 1130507970141470742) (lf 827429) (lf 827429)) (node (lf 6376005711) (lf 882782497342226444) (lf 6376005711) (lf 6376005711)) (lf 2056429) (lf 9372062976718496792620))) (node (node (node (lf 11074084997) (lf 8486457146985404858440) (lf 11074084997) (lf 11074084997)) (node (lf 16040452267) (lf 1103490771497566246) (lf 16040452267) (lf 16040452267)) (node (lf 1810525) (lf 909809593470238742) (lf 1810525) (lf 1810525)) (lf 3457325)) (node (node (lf 14161191059) (lf 139652607492186) (lf 14161191059) (lf 14161191059)) (node (lf 8523341871) (lf 1103512763877933126) (lf 8523341871) (lf 8523341871)) (node (lf 1099004218327990436) (lf 855785095410728998) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342703)) (node (node (lf 121506572230797) (lf 137998104789004) (lf 121506572230797) (lf 121506572230797)) (node (lf 127007083520195) (lf 855758701360300040) (lf 127007083520195) (lf 127007083520195)) (node (lf 203417570787410) (lf 972881980096708670) (lf 203417570787410) (lf 203417570787410)) (lf 9371972895929856196636)) (node (node (lf 126456052375714) (lf 1130494776270176282) (lf 126456052375714) (lf 126456052375714)) (node (lf 12396644407632502259728) (lf 891789697402585100) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1720444884026638398) (lf 123157516910646))) (node (node (node (lf 9740205138888510980100) (lf 9371981927318366765128) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282388627) (lf 138000118448170) (lf 12282388627) (lf 12282388627)) (node (lf 12913153249393756454942) (lf 855785094605422618) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522875)) (node (node (lf 117108525670533) (lf 9150621011627589025888) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356162593) (lf 134704670769240) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805189808295) (lf 999890383721447462) (lf 135805189808295) (lf 135805189808295)) (lf 3416479)) (node (node (lf 6375596055) (lf 137998105378828) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964745) (lf 999873891047030792) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224480056518695862450) (lf 972886378143219782) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 9371810775139363586092)) (node (node (lf 368683) (lf 134701314785312) (lf 368683) (lf 368683)) (node (lf 12544200349672429731908) (lf 7969687075554907602964) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3318163) (lf 9150593966940080570422))) (node (node (node (lf 94568470126724) (lf 126458467762266) (lf 94568470126724) (lf 94568470126724)) (node (lf 135802102669479) (lf 138001461477438) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 104458973855776) (lf 1843297) (lf 1843297)) (lf 3342663)) (node (node (lf 14563860617) (lf 1130493675550572552) (lf 14563860617) (lf 14563860617)) (node (lf 5033746499) (lf 693629111553441800) (lf 5033746499) (lf 5033746499)) (node (lf 7449698347) (lf 96764003221552) (lf 7449698347) (lf 7449698347)) (lf 100066027552796)) (node (node (lf 2617548835) (lf 137998642053140) (lf 2617548835) (lf 2617548835)) (node (lf 118760746303684) (lf 666609717644263436) (lf 118760746303684) (lf 118760746303684)) (lf 16577781943) (lf 119858310889516)) (node (node (lf 97318390292621) (lf 138003608223776) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287332425) (lf 101165002522644) (lf 53332287332425) (lf 53332287332425)) (lf 3162383) (lf 119859653066816))))) (node (node (node (node (node (lf 548869) (lf 139650862661696) (lf 548869) (lf 548869)) (node (lf 130304007577765) (lf 1103475378200330276) (lf 130304007577765) (lf 130304007577765)) (node (lf 1549304248956297288) (lf 891794095449096212) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3326223)) (node (node (lf 1695889) (lf 136354475212896) (lf 1695889) (lf 1695889)) (node (lf 135801968320663) (lf 138002266783818) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332689952801) (lf 108858631045152) (lf 53332689952801) (lf 53332689952801)) (lf 3178833)) (node (node (lf 14564139145) (lf 1130500272620437512) (lf 14564139145) (lf 14564139145)) (node (lf 13624729795) (lf 891787497707929608) (lf 13624729795) (lf 13624729795)) (node (lf 1941613) (lf 909831590682116158) (lf 1941613) (lf 1941613)) (lf 7379562406379015110684)) (node (node (lf 12013838499) (lf 1103466581167652886) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 6125012663782550487052) (lf 1663051) (lf 1663051)) (lf 206716307161176) (lf 139649520484396))) (node (node (node (lf 1409359877) (lf 9371972915721065496640) (lf 1409359877) (lf 1409359877)) (node (lf 4228243499) (lf 1103503965503078436) (lf 4228243499) (lf 4228243499)) (node (lf 52232909840411) (lf 765694405394120726) (lf 52232909840411) (lf 52232909840411)) (lf 3178785)) (node (node (lf 9731940489) (lf 8486511196778003169364) (lf 9731940489) (lf 9731940489)) (node (lf 12953559213) (lf 1130534361105285182) (lf 12953559213) (lf 12953559213)) (node (lf 15504007363) (lf 855785095276511268) (lf 15504007363) (lf 15504007363)) (lf 3490145)) (node (node (lf 981871590655615122) (lf 134699302060040) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1026937276696404162) (lf 6494019600652427411464) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 140203773452495) (lf 118759604682840) (lf 140203773452495) (lf 140203773452495)) (lf 139648446742556)) (node (node (lf 125355869642914) (lf 1103500666028621846) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989319) (lf 6125057699778824273932) (lf 6375989319) (lf 6375989319)) (lf 2007229) (lf 8043645207327418089526))) (node (node (node (lf 11074183301) (lf 126457259802696) (lf 11074183301) (lf 11074183301)) (node (lf 4362477615) (lf 1130525563401519142) (lf 4362477615) (lf 4362477615)) (node (lf 6510321693) (lf 738675003700281370) (lf 6510321693) (lf 6510321693)) (lf 3424565)) (node (node (lf 14161240211) (lf 126459138850916) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117039) (lf 134703731245130) (lf 140200686117039) (lf 140200686117039)) (node (lf 61029942616135) (lf 972878685722574886) (lf 61029942616135) (lf 61029942616135)) (lf 3375481)) (node (node (lf 990895282651873420) (lf 1130507969470382092) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 126457663258823) (lf 7969876220142187741192) (lf 126457663258823) (lf 126457663258823)) (node (lf 2007219) (lf 972885277557784644) (lf 2007219) (lf 2007219)) (lf 100067101294636)) (node (node (lf 7046750245) (lf 1130507970409906202) (lf 7046750245) (lf 7046750245)) (node (lf 1728595) (lf 972854492306014220) (lf 1728595) (lf 1728595)) (lf 1148555360443678910) (lf 116560447045686))) (node (node (node (lf 1155085) (lf 125358553464916) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 138000118644778) (lf 1499191) (lf 1499191)) (node (lf 123710025195679) (lf 90166933094432) (lf 123710025195679) (lf 123710025195679)) (lf 3522881)) (node (node (lf 1252030384766599174) (lf 1103458883646619656) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 106115691421873) (lf 5460866824533992112136) (lf 106115691421873) (lf 106115691421873)) (node (lf 1108016365720617126) (lf 909820590197129258) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3383707)) (node (node (lf 12819095703) (lf 1103472078591655956) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745221) (lf 6124985642184786214924) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523817079) (lf 8191327257303536304202) (lf 8523817079) (lf 8523817079)) (lf 9371846803936382615596)) (node (node (lf 11678343330) (lf 16845832224) (lf 11678343330) (lf 11678343330)) (node (lf 121510330785989) (lf 855765297221861396) (lf 121510330785989) (lf 121510330785989)) (lf 3178761) (lf 9372062982216054931510)))) (node (node (node (node (lf 548883) (lf 9150539929242110165056) (lf 548883) (lf 548883)) (node (lf 6936768500368374268044) (lf 138001058660388) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 136903762026697) (lf 81370840432660) (lf 136903762026697) (lf 136903762026697)) (lf 3277077)) (node (node (lf 113261375897744) (lf 139653278580836) (lf 113261375897744) (lf 113261375897744)) (node (lf 9076626847213796245654) (lf 134705074077790) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025212121) (lf 118754235842592) (lf 123710025212121) (lf 123710025212121)) (lf 3342673)) (node (node (lf 972878684649324680) (lf 1130507969201946632) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 15235375299) (lf 6493992579054663139336) (lf 15235375299) (lf 15235375299)) (node (lf 1941733) (lf 104465953521726) (lf 1941733) (lf 1941733)) (lf 8412580074508629049372)) (node (node (lf 15235080355) (lf 1130493676490096662) (lf 15235080355) (lf 15235080355)) (node (lf 13826089154) (lf 7305604284502109274124) (lf 13826089154) (lf 13826089154)) (lf 136905708437688) (lf 8412724198492798189612))) (node (node (node (lf 2483134469) (lf 119860189937736) (lf 2483134469) (lf 2483134469)) (node (lf 7449600047) (lf 1103512761596231716) (lf 7449600047) (lf 7449600047)) (node (lf 122610245066907) (lf 855785094336987158) (lf 122610245066907) (lf 122610245066907)) (lf 3326241)) (node (node (lf 1204243) (lf 9371972926716181774420) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 1130525565414785092) (lf 1564735) (lf 1564735)) (node (lf 13134568226422340206628) (lf 90166933454884) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3424615)) (node (node (lf 1286173) (lf 1103463281961631756) (lf 1286173) (lf 1286173)) (node (lf 1026937276495052932) (lf 882806691161735176) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15973843120) (lf 909831583702794302) (lf 15973843120) (lf 15973843120)) (lf 123155772080156)) (node (node (lf 3691372583) (lf 137998776467478) (lf 3691372583) (lf 3691372583)) (node (lf 14966972619) (lf 747674510937079820) (lf 14966972619) (lf 14966972619)) (lf 1126034063100707004) (lf 9150449851752004452406))) (node (node (node (lf 73735) (lf 9150566955237920948296) (lf 73735) (lf 73735)) (node (lf 11879702701) (lf 1130500274902138922) (lf 11879702701) (lf 11879702701)) (node (lf 14832853149) (lf 882790193923620890) (lf 14832853149) (lf 14832853149)) (lf 3359031)) (node (node (lf 10182981046450943836164) (lf 139653412798566) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 864796144030826654) (lf 138003205521488) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 108203214782563847118798886) (lf 7305766428382346068006) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473785)) (node (node (lf 2214846487) (lf 1130514566540247052) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964805) (lf 7969885227341442498568) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023603) (lf 999906876395864132) (lf 2023603) (lf 2023603)) (lf 9150404810258172526636)) (node (node (lf 3288637449) (lf 1103500666297057306) (lf 3288637449) (lf 3288637449)) (node (lf 14295916691) (lf 6051225691885624573972) (lf 14295916691) (lf 14295916691)) (lf 3187075) (lf 125356540198966))) (node (node (node (lf 1206988891270283277) (lf 1785946) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1396180759362191382) (lf 1130514568956166192) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 140202699612319) (lf 91266444738592) (lf 140202699612319) (lf 140202699612319)) (lf 3227973)) (node (node (lf 12282224791) (lf 1103464381204840456) (lf 12282224791) (lf 12282224791)) (node (lf 106115624304824) (lf 6124949611188743929864) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274569) (lf 101166881767472) (lf 7047274569) (lf 7047274569)) (lf 12885426183)) (node (node (lf 53330676293661) (lf 1130500273425743892) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852041) (lf 7010429357724455305228) (lf 48933703852041) (lf 48933703852041)) (node (lf 8523800631) (lf 130849266532432) (lf 8523800631) (lf 8523800631)) (lf 123156845821996)) (node (node (lf 24741897609229) (lf 138001997414432) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330671253) (lf 972858889278324756) (lf 121510330671253) (lf 121510330671253)) (lf 3326217) (lf 8265042170506912530496)))) (node (node (node (node (lf 1335429) (lf 126456722931776) (lf 1335429) (lf 1335429)) (node (lf 8707709974640019669132) (lf 1130511269615927332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101272265) (lf 7010456384819777716246) (lf 15101272265) (lf 15101272265)) (lf 3277079)) (node (node (lf 3288473613) (lf 119860995244116) (lf 3288473613) (lf 3288473613)) (node (lf 136902151184567) (lf 1130512370872401982) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101296856) (lf 828753601907441700) (lf 15101296856) (lf 15101296856)) (lf 3539285)) (node (node (lf 6107144219) (lf 1130512367248523272) (lf 6107144219) (lf 6107144219)) (node (lf 11953940559313576148996) (lf 738665112659066888) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8523735143) (lf 108863999836230) (lf 8523735143) (lf 8523735143)) (lf 9150485866255372320796)) (node (node (lf 1351717) (lf 1130500273559961622) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 747674506507845644) (lf 1695823) (lf 1695823)) (lf 2056411) (lf 9371972904725949218860))) (node (node (node (lf 4630814725) (lf 136352864600136) (lf 4630814725) (lf 4630814725)) (node (lf 16040468655) (lf 134702523793446) (lf 16040468655) (lf 16040468655)) (node (lf 9224371956933029609626) (lf 855766399552307222) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3408169)) (node (node (lf 10134659219) (lf 125358956118106) (lf 10134659219) (lf 10134659219)) (node (lf 35738356211759) (lf 1130525565549002822) (lf 35738356211759) (lf 35738356211759)) (node (lf 130307497435301) (lf 765703203097755686) (lf 130307497435301) (lf 130307497435301)) (lf 3457387)) (node (node (lf 18143888187405) (lf 1103466580496564236) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 999900281473581064) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974947) (lf 104460584615998) (lf 974947) (lf 974947)) (lf 9371927859933582409756)) (node (node (lf 127005875364007) (lf 1103472078994309146) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040845519) (lf 101164465848332) (lf 16040845519) (lf 16040845519)) (lf 1720444884563640414) (lf 116560447045686))) (node (node (node (lf 1122313) (lf 9150611991234194735176) (lf 1122313) (lf 1122313)) (node (lf 12953460881) (lf 1103489672254357546) (lf 12953460881) (lf 12953460881)) (node (lf 1008927827197329564) (lf 84669374922778) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3359035)) (node (node (lf 10537312389) (lf 9372063002007264231514) (lf 10537312389) (lf 10537312389)) (node (lf 9371810785588483047582) (lf 16845176912) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 135805726941383) (lf 909818391173873702) (lf 135805726941383) (lf 135805726941383)) (lf 3219847)) (node (node (lf 4228112411) (lf 1103503963892465676) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874311) (lf 999873890375827464) (lf 57729796874311) (lf 57729796874311)) (node (lf 1859795) (lf 972886377069412422) (lf 1859795) (lf 1859795)) (lf 8412580083304722071596)) (node (node (lf 1333091880531165192) (lf 1130534358689366042) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 1744981) (lf 7231817312605183361044) (lf 1744981) (lf 1744981)) (lf 3252619) (lf 8265123229802647207990))) (node (node (node (lf 85771571798148) (lf 2031736) (lf 85771571798148) (lf 85771571798148)) (node (lf 105015777091751) (lf 138000521297968) (lf 105015777091751) (lf 105015777091751)) (node (lf 9371954918371161129118) (lf 104465953177632) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211591)) (node (node (lf 12416376981) (lf 134699301470216) (lf 12416376981) (lf 12416376981)) (node (lf 1597507) (lf 666607513789169672) (lf 1597507) (lf 1597507)) (node (lf 8121032777) (lf 909823887121399856) (lf 8121032777) (lf 8121032777)) (lf 9371720694350722990108)) (node (node (lf 10625756967207516225552) (lf 1130512368053829652) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 110514274869385) (lf 666609716033650700) (lf 110514274869385) (lf 110514274869385)) (lf 16712130743) (lf 139649520484396)) (node (node (lf 11068532857727317475340) (lf 134704670638112) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9003002017000365523092) (lf 765693307493105684) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260685) (lf 9371846814931498893376)))) (node (node (node (node (lf 1597603) (lf 8486511185782886891584) (lf 1597603) (lf 1597603)) (node (lf 3288719399) (lf 1130514568150859812) (lf 3288719399) (lf 3288719399)) (node (lf 1794139) (lf 82468741054486) (lf 1794139) (lf 1794139)) (lf 3195163)) (node (node (lf 5435957257) (lf 136353669906516) (lf 5435957257) (lf 5435957257)) (node (lf 4228210715) (lf 1130522266477199422) (lf 4228210715) (lf 4228210715)) (node (lf 843875) (lf 7010528450110397169700) (lf 843875) (lf 843875)) (lf 3211615)) (node (node (lf 120407194837147) (lf 1103500665089097736) (lf 120407194837147) (lf 120407194837147)) (node (lf 125908377215173) (lf 7010510420318724866056) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911055) (lf 972888582535184458) (lf 16040911055) (lf 16040911055)) (lf 123155772080156)) (node (node (lf 6778363941) (lf 1130512368188047382) (lf 6778363941) (lf 6778363941)) (node (lf 7449747535) (lf 891789696731185164) (lf 7449747535) (lf 7449747535)) (lf 2056413) (lf 7379562420672666271798))) (node (node (node (lf 13221568645) (lf 9150539933640156676168) (lf 13221568645) (lf 13221568645)) (node (lf 12819226791) (lf 1130512369261789222) (lf 12819226791) (lf 12819226791)) (node (lf 6510321755) (lf 909809595080851478) (lf 6510321755) (lf 6510321755)) (lf 3522861)) (node (node (lf 10403111059) (lf 125359358771296) (lf 10403111059) (lf 10403111059)) (node (lf 69823216672815) (lf 1130534361642156102) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074083391570215076) (lf 882806693175001126) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3482023)) (node (node (lf 121506572181645) (lf 1103472078054785036) (lf 121506572181645) (lf 121506572181645)) (node (lf 127007486189767) (lf 8191210127429340741640) (lf 127007486189767) (lf 127007486189767)) (node (lf 2023669) (lf 999903577860980798) (lf 2023669) (lf 2023669)) (lf 9371981903129110954012)) (node (node (lf 126456052433063) (lf 1130496975293464602) (lf 126456052433063) (lf 126456052433063)) (node (lf 1513254010252492816) (lf 891789699013197836) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 14093884494345342271550) (lf 125356540198966))) (node (node (node (lf 9731907717) (lf 9372062992111659581512) (lf 9731907717) (lf 9731907717)) (node (lf 100067571941522) (lf 1103500667370799146) (lf 100067571941522) (lf 100067571941522)) (node (lf 105785658228184424664121374) (lf 972878684917268506) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3350935)) (node (node (lf 954848892909928580) (lf 9371981940512506298464) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926223028272) (lf 134705073422430) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108016365720846534) (lf 855785095679164458) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3441021)) (node (node (lf 6375858207) (lf 1103512759985618956) (lf 6375858207) (lf 6375858207)) (node (lf 57729259986953) (lf 5534689831825006821388) (lf 57729259986953) (lf 57729259986953)) (node (lf 2040053) (lf 999907975907491910) (lf 2040053) (lf 2040053)) (lf 109962706092076)) (node (node (lf 385067) (lf 137999849668640) (lf 385067) (lf 385067)) (node (lf 12544200349672429731860) (lf 693635713455046676) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3350935) (lf 9371954895824997842998))) (node (node (node (lf 647185) (lf 136354072559706) (lf 647185) (lf 647185)) (node (lf 105015642841255) (lf 134703329247300) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690051161) (lf 972881979022753824) (lf 53332690051161) (lf 53332690051161)) (lf 3162443)) (node (node (lf 14564139159) (lf 1103473177297993736) (lf 14564139159) (lf 14564139159)) (node (lf 13356277955) (lf 738665108095631368) (lf 13356277955) (lf 13356277955)) (node (lf 6644391979) (lf 1071953475720052784) (lf 6644391979) (lf 6644391979)) (lf 100066027552796)) (node (node (lf 2885984291) (lf 1103500665894404116) (lf 2885984291) (lf 2885984291)) (node (lf 110514207752328) (lf 8781316788803793485836) (lf 110514207752328) (lf 110514207752328)) (lf 2039929) (lf 123156845821996)) (node (node (lf 95119232770189) (lf 16442523680) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769429) (lf 972878684514615316) (lf 66526963769429) (lf 66526963769429)) (lf 3211535) (lf 123158187999296))))) (node (node (node (node (node (lf 155655) (lf 116561118134336) (lf 155655) (lf 155655)) (node (lf 103915728511117) (lf 1130496975964553252) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709622493385) (lf 891794097059708948) (lf 123709622493385) (lf 123709622493385)) (lf 3178773)) (node (node (lf 1433759) (lf 139653010145376) (lf 1433759) (lf 1433759)) (node (lf 7010591510958326464662) (lf 16443179088) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555800609) (lf 111056043720736) (lf 53332555800609) (lf 53332555800609)) (lf 3211601)) (node (node (lf 101165137297544) (lf 134702523547656) (lf 101165137297544) (lf 101165137297544)) (node (lf 14161600707) (lf 74772159660040) (lf 14161600707) (lf 14161600707)) (node (lf 893029) (lf 104465953325118) (lf 893029) (lf 893029)) (lf 105563585773596)) (node (node (lf 15235063971) (lf 1130488178931875862) (lf 15235063971) (lf 15235063971)) (node (lf 6107553867) (lf 828747003226963980) (lf 6107553867) (lf 6107553867)) (lf 206716307046488) (lf 8486484153190006341676))) (node (node (node (lf 2483101701) (lf 9371981922920320254016) (lf 2483101701) (lf 2483101701)) (node (lf 7449468971) (lf 1130525563267301412) (lf 7449468971) (lf 7449468971)) (node (lf 12765570287955625000986) (lf 765694407004733462) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3211553)) (node (node (lf 11879456909) (lf 9371954912317672259668) (lf 11879456909) (lf 11879456909)) (node (lf 12953559197) (lf 1130514570298343492) (lf 12953559197) (lf 12953559197)) (node (lf 15504007331) (lf 101166076264484) (lf 15504007331) (lf 15504007331)) (lf 3514795)) (node (node (lf 119857371906203) (lf 137997836943368) (lf 119857371906203) (lf 119857371906203)) (node (lf 954873085387358340) (lf 828759097586614280) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1144045712428351662) (lf 122058139566174) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 116558702215196)) (node (node (lf 125355399856260) (lf 1130522263792844822) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731143) (lf 738667311682322444) (lf 7449731143) (lf 7449731143)) (lf 1941725) (lf 8265006136212335362102))) (node (node (node (lf 13221666949) (lf 136352864600136) (lf 13221666949) (lf 13221666949)) (node (lf 4362477613) (lf 137999850209318) (lf 4362477613) (lf 4362477613)) (node (lf 6241820701) (lf 747682203089240090) (lf 6241820701) (lf 6241820701)) (lf 3473717)) (node (node (lf 7748434236364146507923) (lf 136354743648356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117023) (lf 138002266128458) (lf 140200686117023) (lf 140200686117023)) (node (lf 61029942616103) (lf 999900283486847014) (lf 61029942616103) (lf 61029942616103)) (lf 3408249)) (node (node (lf 990895282651824268) (lf 1103489670241091596) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 126457663250626) (lf 8191237149027105013768) (lf 126457663250626) (lf 126457663250626)) (node (lf 2056439) (lf 999906875724660804) (lf 2056439) (lf 2056439)) (lf 100067101294636)) (node (node (lf 3288653833) (lf 1130512368456482842) (lf 3288653833) (lf 3288653833)) (node (lf 6107603027) (lf 5682272796012252938260) (lf 6107603027) (lf 6107603027)) (lf 1148555360443547838) (lf 8486457137089800208438))) (node (node (node (lf 9887652997286160605188) (lf 126458065109076) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 34638307581975) (lf 1130534359763107882) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202833862863) (lf 792724797103849504) (lf 140202833862863) (lf 140202833862863)) (lf 3547567)) (node (node (lf 1252030385236402182) (lf 1130480481410842632) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 106115691389105) (lf 5682227753418909384712) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047274597) (lf 972870984980430890) (lf 7047274597) (lf 7047274597)) (lf 3408255)) (node (node (lf 14966579351) (lf 1103473178103300116) (lf 14966579351) (lf 14966579351)) (node (lf 48933166948361) (lf 6272559594774731063308) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147495) (lf 972888577166475338) (lf 8121147495) (lf 8121147495)) (lf 116559775957036)) (node (node (lf 1417261) (lf 134702925594656) (lf 1417261) (lf 1417261)) (node (lf 117112149942421) (lf 882786895388737556) (lf 117112149942421) (lf 117112149942421)) (lf 3211529) (lf 109964048269376)))) (node (node (node (node (lf 548899) (lf 119859653066816) (lf 548899) (lf 548899)) (node (lf 8707709976289488486564) (lf 1103486373316771876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564368585) (lf 1071938082557263892) (lf 14564368585) (lf 14564368585)) (lf 3162391)) (node (node (lf 1187857) (lf 136354877866086) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 138003608961118) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709958095064) (lf 122052770775072) (lf 123709958095064) (lf 123709958095064)) (lf 3375445)) (node (node (lf 118759605059720) (lf 1103489669972656136) (lf 118759605059720) (lf 118759605059720)) (node (lf 1613893) (lf 828752500516749320) (lf 1613893) (lf 1613893)) (node (lf 1941677) (lf 1071961177267748926) (lf 1941677) (lf 1941677)) (lf 9150449837458353291292)) (node (node (lf 12013887651) (lf 1103473178237517846) (lf 12013887651) (lf 12013887651)) (node (lf 14631420107) (lf 693631313797922828) (lf 14631420107) (lf 14631420107)) (lf 1121531563521802424) (lf 9150593961442522431532))) (node (node (node (lf 4630618117) (lf 123158724870216) (lf 4630618117) (lf 4630618117)) (node (lf 11879702699) (lf 1130534359360454692) (lf 11879702699) (lf 11879702699)) (node (lf 122610245001371) (lf 101165136740374) (lf 122610245001371) (lf 122610245001371)) (lf 3227943)) (node (node (lf 1543675923) (lf 9371981933915436531796) (lf 1543675923) (lf 1543675923)) (node (lf 4362592311) (lf 134703328591940) (lf 4362592311) (lf 4362592311)) (node (lf 13134550210374361710628) (lf 972867686445547556) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3539303)) (node (node (lf 18143888236565) (lf 1130484879725854732) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026937276696404100) (lf 891813890416492552) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15973843120) (lf 909831585313407038) (lf 15973843120) (lf 15973843120)) (lf 125354795368476)) (node (node (lf 6912663591) (lf 1130534358420930582) (lf 6912663591) (lf 6912663591)) (node (lf 16040714443) (lf 855785093665898508) (lf 16040714443) (lf 16040714443)) (lf 2089087) (lf 109963377180726))) (node (node (node (lf 188423) (lf 8486511190180933402696) (lf 188423) (lf 188423)) (node (lf 12953460911) (lf 134702523826218) (lf 12953460911) (lf 12953460911)) (node (lf 15101305045) (lf 891797393312579610) (lf 15101305045) (lf 15101305045)) (lf 3408183)) (node (node (lf 10537312403) (lf 9371954915616207143002) (lf 10537312403) (lf 10537312403)) (node (lf 1144019871287656622) (lf 134705073340496) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 131407143526599) (lf 8191210143922015158310) (lf 131407143526599) (lf 131407143526599)) (lf 3506553)) (node (node (lf 4228128799) (lf 134699570298892) (lf 4228128799) (lf 4228128799)) (node (lf 57729259987013) (lf 8191246156226359771144) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056419) (lf 909835981749305414) (lf 2056419) (lf 2056419)) (lf 105564659515436)) (node (node (lf 7046832165) (lf 1130525562596212762) (lf 7046832165) (lf 7046832165)) (node (lf 14698569923) (lf 6125012668180596998164) (lf 14698569923) (lf 14698569923)) (lf 3195139) (lf 126456051843126))) (node (node (node (lf 95118293082253) (lf 1835104) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015777091763) (lf 138000521101360) (lf 105015777091763) (lf 105015777091763)) (node (lf 1144037465621479630) (lf 93463857414176) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3260741)) (node (node (lf 100615985488019) (lf 1130485978969063432) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115624304816) (lf 7010393326728413020168) (lf 106115624304816) (lf 106115624304816)) (node (lf 66527500738633) (lf 855780691592855600) (lf 66527500738633) (lf 66527500738633)) (lf 94568469331996)) (node (node (lf 10625612834976808796176) (lf 134702523645972) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729796874249) (lf 7231790286609372577804) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798647) (lf 999917871512141912) (lf 7986798647) (lf 7986798647)) (lf 125355869110316)) (node (node (lf 26941055082509) (lf 138002265882656) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406084) (lf 81370840039444) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3178765) (lf 8412616123096857378880)))) (node (node (node (node (lf 1597573) (lf 136352327729216) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488437388) (lf 1103490771363348516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16711950553) (lf 693636811356061718) (lf 16711950553) (lf 16711950553)) (lf 3293463)) (node (node (lf 5435957261) (lf 123159530176596) (lf 5435957261) (lf 5435957261)) (node (lf 16711622839) (lf 1130514569895690302) (lf 16711622839) (lf 16711622839)) (node (lf 1859683) (lf 747687703466000420) (lf 1859683) (lf 1859683)) (lf 3178841)) (node (node (lf 6107127827) (lf 1130514566271811592) (lf 6107127827) (lf 6107127827)) (node (lf 117111478853827) (lf 6272640657369000624136) (lf 117111478853827) (lf 117111478853827)) (node (lf 7449927759) (lf 108864000032838) (lf 7449927759) (lf 7449927759)) (lf 116558702215196)) (node (node (lf 368677) (lf 134702523662358) (lf 368677) (lf 368677)) (node (lf 5436465227) (lf 101164465258508) (lf 5436465227) (lf 5436465227)) (lf 893021) (lf 9150620983040286703660))) (node (node (node (lf 9463472261) (lf 139651399532616) (lf 9463472261) (lf 9463472261)) (node (lf 11745452199) (lf 138001058676774) (lf 11745452199) (lf 11745452199)) (node (lf 9224362949183415074970) (lf 891795194960723990) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3424553)) (node (node (lf 10403094675) (lf 126458467762266) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956087) (lf 134703462809670) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099008066820260036) (lf 828759099599880230) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3285391)) (node (node (lf 86322065875085) (lf 1130488178260787212) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736546106405347334) (lf 101164197412872) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 974931) (lf 1071961172301447230) (lf 974931) (lf 974931)) (lf 8412724189696705167388)) (node (node (lf 100067236438178) (lf 1130493676758532122) (lf 100067236438178) (lf 100067236438178)) (node (lf 1071978770998051014) (lf 855760900383555596) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1720444884563640382) (lf 1490998))) (node (node (node (lf 4899020805) (lf 9371972920119112007752) (lf 4899020805) (lf 4899020805)) (node (lf 864788446912544912) (lf 1130512369530224682) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1826911) (lf 7969732114849716273178) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 14295474325) (lf 8486529217773582450784) (lf 14295474325) (lf 14295474325)) (node (lf 1144019320927797406) (lf 138004682096720) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 135805726941351) (lf 91266445082662) (lf 135805726941351) (lf 135805726941351)) (lf 3375485)) (node (node (lf 6375596059) (lf 1130525561656688652) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 74773770665992) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859763) (lf 999907975236288582) (lf 1859763) (lf 1859763)) (lf 8486367059599694495788)) (node (node (lf 1333122667527831560) (lf 134701180551200) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 46734814781461) (lf 7305604288900155785236) (lf 46734814781461) (lf 46734814781461)) (lf 3260675) (lf 9371927874227233570870))) (node (node (node (lf 94567664820356) (lf 2080894) (lf 94567664820356) (lf 94567664820356)) (node (lf 105015777091735) (lf 1130534360165761072) (lf 105015777091735) (lf 105015777091735)) (node (lf 1144037465621381278) (lf 12348686368) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3227975)) (node (node (lf 14563860629) (lf 137997836353544) (lf 14563860629) (lf 14563860629)) (node (lf 4765294659) (lf 666607518621007880) (lf 4765294659) (lf 4765294659)) (node (lf 7449976907) (lf 909823888732012592) (lf 7449976907) (lf 7449976907)) (lf 7084369465202851627036)) (node (node (lf 10625756967207516209168) (lf 1130514567077117972) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 119310502125705) (lf 7969660049559096819724) (lf 119310502125705) (lf 119310502125705)) (lf 17114783975) (lf 116559775957036)) (node (node (lf 11068532859376786243596) (lf 138003205521440) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 9003002018649834291348) (lf 792714903646765076) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293453) (lf 116561118134336)))) (node (node (node (node (lf 106663500726404) (lf 9150593972437638709312) (lf 106663500726404) (lf 106663500726404)) (node (lf 4228259887) (lf 134701180911652) (lf 4228259887) (lf 4228259887)) (node (lf 52233044189259) (lf 6272631657866327261206) (lf 52233044189259) (lf 52233044189259)) (lf 3244315)) (node (node (lf 3288604689) (lf 139652204838996) (lf 3288604689) (lf 3288604689)) (node (lf 21072691242) (lf 1130525565012131902) (lf 21072691242) (lf 21072691242)) (node (lf 15504023779) (lf 7969759141945038684196) (lf 15504023779) (lf 15504023779)) (lf 3277151)) (node (node (lf 120407060603027) (lf 1130522262853320712) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111478853765) (lf 747672310303211528) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911023) (lf 111063023288394) (lf 16040911023) (lf 16040911023)) (lf 125354795368476)) (node (node (lf 125905692565667) (lf 1130514567211335702) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 76971182915596) (lf 5302214727) (lf 5302214727)) (lf 2056381) (lf 105565330604086))) (node (node (node (lf 10000375941) (lf 9371900862525073948744) (lf 10000375941) (lf 10000375941)) (node (lf 16040452263) (lf 1130514568285077542) (lf 16040452263) (lf 16040452263)) (node (lf 6241869909) (lf 82470352060438) (lf 6241869909) (lf 6241869909)) (lf 3309873)) (node (node (lf 12013723795) (lf 126458870415456) (lf 12013723795) (lf 12013723795)) (node (lf 106115691372719) (lf 138002265931850) (lf 106115691372719) (lf 106115691372719)) (node (lf 1099008066820014244) (lf 891813892429758502) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3359091)) (node (node (lf 846763051944411276) (lf 1130494775330652172) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 113263121064130) (lf 855758702970912776) (lf 113263121064130) (lf 113263121064130)) (node (lf 2056437) (lf 891820483728162884) (lf 2056437) (lf 2056437)) (lf 9372062967922403770396)) (node (node (lf 1035927981531652258) (lf 1130500273828397082) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1513262256791076880) (lf 909804095912099852) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 140204310388959) (lf 126456051843126))) (node (node (node (lf 13490004101) (lf 1736788) (lf 13490004101) (lf 13490004101)) (node (lf 2523172) (lf 1130522265135022122) (lf 2523172) (lf 2523172)) (node (lf 12913288357932668928030) (lf 101165405372442) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3375425)) (node (node (lf 1237015) (lf 9372063005305799114848) (lf 1237015) (lf 1237015)) (node (lf 175926223028256) (lf 138003608305758) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108016365720846502) (lf 972878685991010346) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506557)) (node (node (lf 10671579287) (lf 1130485979774369812) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852101) (lf 5682263784414951669772) (lf 48933703852101) (lf 48933703852101)) (node (lf 2007269) (lf 1071965570348154950) (lf 2007269) (lf 2007269)) (lf 109962706092076)) (node (node (lf 95669055742114) (lf 138000118136864) (lf 95669055742114) (lf 95669055742114)) (node (lf 12544200348022960848916) (lf 738671705165398036) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3449251) (lf 9150611981338590085174))) (node (node (node (lf 9961593105864873607174) (lf 139652607492186) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 105015642841239) (lf 134703463465030) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690051105) (lf 999903577189629984) (lf 53332690051105) (lf 53332690051105)) (lf 3195211)) (node (node (lf 12416360585) (lf 1130494775062216712) (lf 12416360585) (lf 12416360585)) (node (lf 13624713411) (lf 747672307484590088) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545496207434) (lf 972874283515314224) (lf 1630363545496207434) (lf 1630363545496207434)) (lf 8412535038512355262492)) (node (node (lf 2886000675) (lf 1130525562193559572) (lf 2886000675) (lf 2886000675)) (node (lf 972888033719779464) (lf 5682272791614206427148) (lf 972888033719779464) (lf 972888033719779464)) (lf 66528440295513) (lf 125355869110316)) (node (node (lf 103915460059277) (lf 16845176864) (lf 103915460059277) (lf 103915460059277)) (node (lf 66526426865737) (lf 101165002719252) (lf 66526426865737) (lf 66526426865737)) (lf 3244303) (lf 125357211287616))))))
set_option maxRecDepth 524288 in
private def p30459 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb7275ec22f03c93aee2a7853f0b3612e275cce010aa6151c08387890515195e36d86569d6f013404c814d02de038475ace390c513ace24a846e9d631a3432e85f89d5f0bf419f4ead936e3aae053820304ad395e05382031cad3aa60c4823703c93a9e23d846e9d4b26340e289ac9d4708c40db4ea18b063a7e2cc86c70db61b6231cc6bd0c7137f66fe805a9d3b004c01b814702513a6e2cf80ff05d93a662ce84909d2f08c46f84e8f8b3e167404380811d1e095a74ac59305ce0b3a749c5650b053a462ca812b024e167c2ce8019002602dc0d18e8f8406051a746c2430a2614b2364c6cb0d913a2e301807e9d132714700899a9d0f0a4c1764e859c02270a348c6db0d2137461c98a968cab0b746e886549d072a5c1d18aa49d03058416b4e7b83c6078400c80871af938060af8e009c8316547204e758b2a008c012894512e2390605b8137025137be15c82a08dc71b943718dd885a326f427d89c8849337a416882430b3e164c12082491bdd11ce23988f28493090416882430b3e164c044814902c205940b4852705e6390426c82cf04ca1d445408a8f074a09141248999138602cc2ec4e67874a0e84733495b8b26059413b82d68f1302dc70442d18f1237a412082ad0b3e16747408e7f02c20b440a180d501fe37a44ad8e75039a249a73aca47048209d40db81811455256e0e781d311fe23ec37ac18103450b46289859312b61bd437982d10aca073c6fdc5b71b8f371c12f495b810239d407f8dfb12b639ec09888f703a627fa73dc8f303a6274a4adc8e703a6256a6fdc0811bf539d603c89619cea2584497812f126d258609a813112c139d64b189b3026624ea3c4c2ad0b3e167473a8513048239ec07f8e811cfe05840a187891d0539fe2c98e7e8f13144c156859503823a1c74287889d0f16542c981c103920b443c58e85822a398a741c5930dea1bcc0e482d09d03164c14c8297059d39fe16b829305a539f64f7814d133d39ee0e381c9124d396e72d89870296262273cc14913be052c0a689bd1c02264a73bc0e1016602bc4b04e75848638aa739c59514b236ac52b4e718d8618ba737c6291cdb1b0c2f44e6b8b2a245c6d589149cd316541d183a71ccf28fc6d58a3c8bb3013c2ec4e65814601fa731c25f1b8a0a82730c6e50ca9397e04482d69cbb027c04d88f69cb705340a989b29cb31b542f84d818a7616646c086be8bc7178c6ec4e57808201ca72ac3b11c7d394e0a581311ca301fc0348e4f8bf61b4c2f74e4d81e6050a2eec67b00fe17743024e4b8bfe01fa724c07f066a17fc723c6c30ced391602880531479390e2ca838e9c83167c2c985530a8e0a3417982ce86730bec19c4e3f8b2a164c23c4e3d80320792535c59507460e9c5368dab14d538ee6d58ab49c6f38dc03f45d98bb201fa71cc6c30c2538de30986c30bfd17662ec86008c7f01fc301824b0bb7176c31f4e359c6a273c0ad89869c6b054c0ab89a89c6701040d14e318da6183a717c07f1bfb37f42f24e2d847a09d40db4e2b8b3614ba50aca1511f60d4450c4e2985b205ba713c59305ce09d41674e258c6217662ec861501c1388e0a980e09c430a4c1794e1f8daa187270ec0b3084a046270dc59f0b36084c10b82390d07060c0f246218da619ca2e8c6d50bf9002608c861d0c4217442ec85fd0d0601fc004838a8b9b173470cc62502e1385e059804f1c1538562c982d3011a0b641ca8e1382de384603f8dfd0c49383e2ca81269c1b020412b4e0b8bfe17562ea861301c538260b08d7c9c0f183c36985e49c0b189c304c6d50c1118ce2ed86328d671b6c3594e038c6601fc2ed86029c0316546ff41a9847207820d2c1a5002a06a26ffc0bd025537f636985fa9bf700fc0394df98b2a0e941d08abd957a36ac5644df78b2637d6040808305ad37ce11e8df1830206da6f7c2f305a537b601e80629bd735e42c04de98b3614aa6f3c2fd0685379600b8de3803a068a6f0c5b70bc71b8c2f186d78dae16626bec59502550b462b28d7c859f0b4404382ce9bbf022416946538a3617122f0c5e10ca537166e286549bbb062c0c6855a9bb71574206858a9bb315942dc4dbd9b7a19526ebc6c70c871b6c32145df8d92177c33182dc9bab173434283bc9ba7061c00f4dd18bc6197a6e7c56d0b711936372864c9b9b10646dd4dcb82da0b7a6e4c0d70285191632282df0bbe198a6e3c6e31b8b1b943204dc384c21b762cc86dd0c8937060d782689b7f164c2b885c48d371b9434d4dbd8dca1b126ddc55d0b1536e636586449b6f0954127808c9b6b0a9c2d64db3846e077a6d8c55f096e169c1f74daf8ada0adc1344dad8026006c1934dab87560c141c94da990d2369e27888649b4b36945a98355169936966cf8b5706b22d2a6d1c081010a11c26d0c3b102ce11c26cfc36b06a62d426cec6791b371adc30a46a98b321aa436ec6cb0db9061e0c281870ab536661d5833e9b2f14ac29982351b2b0ed40464d9381760f4a6c8c397077d363e00d80dc8b2315742c84d8d8aba15c42c74d8b8152018a6c4c6731b0f1b4c3424d858b3a1252239c917084a248a237c473011211ba6c1c59905ba1b6436d86609b031b9436b4d7f847607826bec5831af716dc6bcc6c51aef1b943714d758ad216121e5c3cb079a007a6b9c2af053d1fae3f58401102135c63d784010f95) (ReplayFast.packedGroup 6 0x25124c6c59304ca0b3c1338099029204b453581710c521b0c2f4898d14ef2a641a4808906ae0d8c54a8eaf152529ae15a859304ca0b3c06f816b0b2a3a9a4c6c59f0b3a0ad40a2859304ca0b3c13389c501be05ac22b8099009a016c01381c7131a3a3a517cea702e1285616c859303b2099416782af147125a601f807483b3026406f82b5029201340ec82b113763b2c30786150da61adc2f786010c6201fc4b4897f940607445234969856a26ec16c80990102021c1228a331cae095c49f81e7004625a2318c089010e16542a9854f0a8e164c7348df9149629142938169052228e43eb8387147e36ac27142b1856a0ac428bc1cb13a50ac60a481c70132013476586150d6e1804318851703860ac228bc51712fd281e260852692ff070c0e58ef892d304c4033468394ce3b5c5174517809a052476586150d6e18c430080990112021c2c9817f044601fc0d884c10a4e3a0428b829d02d22a92158c1490112021c2c9868302fe088c03f81b114d613042938a7683b30b64158859f0b3a0ad40a2804d029225fc76581c3038e184c361861f016604b40438969023210944c6868314e607640b48ed8931b021c7738eab144e281c0b4829d142125fe15a8087038e070c75689be92d3167c2ce82b5028a021c0e381c312d228747558a6c92d3022472142b1856a04b404c8149011201342ca89bb01663b2c30a86130d6e1b0c300861f02320ac41c78a3e856305242128a4502d228e4158838700fd0ad60a480870b2a05840b18e29131a0ad44bf8edf147229144ee8ef31e0628c473d81e503ce0064094812d12d20b6c5198efb1dce1adc49f85f500cd25a67798edf02de3adc3158edd0d6e25a42fa8e4100ce24fa4bfc089010e16542c9897f142a25fc754816302c205240268ef114a6277c04c8ae11d52277c2ce85930922296c24282bb11852b86570807e9e0b089410d8a689de305240268ae315c23bb60ee807e95c30ad44c68149009a17fc361861301cd25fe75482b5131a058c0b081490102021c0268595153e27ec5308099044a2b8403f85fb0bfe1b4c36185ef0c4a184c77680e105b20b6c0568003015e29cc094897f04ae04b472081e700ce255a570c1630b2a27645618dab156a0e6456849d98112021c2c9839f07462ad457085f189b2149a15ac2b502c609947148a451de2289c0e88ade856b38a40b08149010e01342ca89d91dbe28e44ee8df91de63c0c5188e7b03ca079c00c81830252280c09682b50daa17c4033893f1dce073451942b58bfa189c03f82b502dd3c0e7148ef31bf2058451c8edf02920134112807f0bf61b4c2f28a4700b60dbc5204ef38046009449f8e4112d1399e026802906d2016a6fcc5951ccd276604480870b2a164c4ec8a1587420ea41d28df90a4e13641c78ab093b305844ec8a1503a22a8a50ac9d91d5228547794f01845a299a50aca150cee1b0c2ff8149009a089403f8ae3813202744f949d9942a19dc36185ff04ca05840a4804d1de23c0c50889d9044a026403f4a1584ca021c5718f011be2022402680550b2a28746d5839314320bd417f8a1506653c0e7548ef1140d3c0657182650112021c2ca81b7003a0e4c0e88ac695c73aa41328ae309f63bc477eca071de707445324ef1810e37c2571c265010e01340db81bd0302130419c8ef1145e07445714ef189b228640e88ab89ddf0d4419a498d9c02058c4d48eef02c2266c71489911d52264c112898901320524026807f0c061a8435c85fb0da61a140438ef1131a06040dc84c11de626bc26c89ad133a268c1ae8ef7890a0f02779c5b30a313bc670081d1135938a60b181611c02052402685951de626244cd89a9013208a47778ef71c5201fc49985fb00461b4c2f781c3131a3b5c4c98ef1025204b40ed80669def380477981c713293bce02a8ef71de6026472e89e09de73bdc779816302920224043804d038e070c77e86829dff0ea46fc4ef7810e070c0e58ef71de6058c0a48089009a3be477ece810d6e3bea3ebc5950b260acc3eb4efb8c2a052402680e69df328ac76b8a649def02644ff4eed829201342ca80e102de02b47764ef382c23bcc1338ef583962a8a779c1611c023bcc0e38e8e9de7380471489330046058c4d48eef02c2266c114898901320524026808700fe17ec36986250bde02042ca8ef1025204b40b7806705b2079c12b4ef19c02262405b895f026a01a2714ce0102c626a47778161133608a44c480990292013403f85fb0da6189472081c3131a38a472b4eef8b2a0e841d2899f1b562672776c12d02513a3e5348267132938a60968e01029226344c48e291d1d3a06111817f0b261804318807f0362130428b85271bf22b82504c59304663a022e8c01100fe17442e7468394121a0c5264eeb84ee3a52774c2350a4d3b5e0c18ed68cdb1b0c336467b8cba19ea773c1fb03c1393e727807e9dcb060c0d14ee38bfa01fa6c3c07f0782361c2fd4ee1846a14aa76fc09913b93b7605880af137638044c84e778b2a39dc07080ad02513b6e0a48e0f1cb53b66526829d14d13b5e0fc81e29dab08fc2964ed3825a05ba716c1811c593b462c9873b05661c32767c04d0122019c02d8ecd9cda17ca765c0b301c13b262c98ec782c208cc1694ec58a3a37a2761c59f0b3a165411882570102029c0938ec19afa02dc0a34ebf8566)) (q (ReplayFast.packedGroup 6 0x1cd6517881b035a05240448087009a1654747816902ce3b7478587351e2a36ac4df899b0c3a1b542fe8e8300fd266e08c80b3053a266a4dfc087011206b440d81691dba3aa40a4804d1e1a3bbc03f4735825a1cd4785881b1d1e05a42ca8aa51e1e36ac4df4f13800a016a39acf0b010e02240d6881b1d1e05a476e8ea91e1a1cd2785c087011206b474785f11e293a3e7478de89d5b180435b869f14a6277c5308a670b6611742428a5a954b0a745524e8f835a206c75681490112021c0268e8f1e161a340b2865d1dba1816302807e9dff26a4212899e945f206c0d68089010e165477f81691dba28bc7898f151b5617c4741c29d1d053c5e4d783a3133d3c560b4881b035a3aa47884f139d52295c2f88f0c9dbb3b741128227152a17c45524edd9d52294c52b85f11db928be0a4804d00fe3bfc08a8eef0bf61b4c3128169029216542c9829d145e27a2777c5ff0d86184c2fd86d30c4a05a40d68ea914a63bbc4ef4f1194ae3c3e14e8a948ba71b0c2e94f0d9ce60e8c5334735835a3aa40a4804d00fe17fc36186130bf61b4c312881b1bf2294c7398a670e6a395c77e4eff9dfe37a4785cdf9035a0ad40b58e271036022404385f115013bfe0d6881b1d523c0c0b2829d1e0d3ab604480870b2a3c2477f8ab513b23ab2784c5f1156a0e6c5594abd8b2a2af2747c81b035a022404385f1156a27b455c8e8f15653c1e2ca8a95153e36ac2128a969e0739cc2128a609037206c6f44f0193be04bc4b54efb809a038a77cc089010216541c78075129a10944ab4ef3835a3aa415a82d185a22752778c08100e93bbe15a81ad1d5226f40a4804d1ddd1cd60d68ea913be0ad44de8149009a167c2ce8941028a04c439a8a611ddf059c4c98ecb055e05ba39ac5950b2616cc21287349dbb08947804a2184ca06da40dc0890b2a206c1cf8399071e2afa40dc0890b26021c29384c1035a3aa40a4804d0b2a206c5108a6515aa08941ab807f0bfe1b0c33b838f066a0bec5634a21903602242c980870a4e13040d68ea9009a16541ae8a211dba0cd417a82fb072627ba76ec1490cee1b0c2ff807f15c308944ef4a21809a02240a481ad1d52021c2c985270982206c1ae8dd10b2a288476e83c108f62b8433b86c30bfe01fc112846f14c12b8602685950b260cd417d846f15c13b7640d82b5035a3aa452d829d139528860268089029206b475482b5010e164c29384c110360d746e882ad1bf2115c0b58ef703a2288454482791d2d37462ca86890d1a1b0c32e86770c0a0cd403f82f505f608941c98a589b0f26f44e5822514d712146c3481b9bf206b415a881b138a389c4e1481b8112164c04385270982052440d8aa315aa05941ab8edd1359206e40d89e91bf206b471389e48f4b1e944fd481b86ba02242c980870a4e130402685951ba2115c0b48ea7153229ac19a881b0ce529ae002800f14d537466fc81ad1ba22a7c7138a8e9ba30d740448593010e149c2608149009a37440b28eef1dbb02cc76e4dd18112165454c848507821a243618677066a0bd417d8dd09ddf37e40d682b502d6389c4cc4edf9cda1a2276ec04d01c6367419b45f18b2617c276cce4315612b86044804d0b2a2b0c6d58393156a0bd417f8ae09d5b36ac5614ea7953e059c4cd4df98b3614ca506c5fb00fd25fe782821f14a506b60d689dd013225fc0a4804d141a29146fc807f0bf61b4c3428a4714823a3e242836f078129d61d08abe835b06b415a81c70386072c4e98a75145728ac76b829d14c906b60d681651de939a62ca83a1074a2a5c6d58a9492ff06b40b2897f04523bd24bfc1ad02ca28e4112821f146228cc76b897e9c7738ec115822d147138ee5258229154938a614e8a609c2f38ec5614ae19dde2ab253bc1830386289a4dfc29d09f62a5a0d6c1ad137d28360d68167137f26440e589ac931b021c0bc817f03ca264a4b6c25103511e960b489e8835b1e940d681cb13fd1b0636d86c10a7524fe03f85fb10371b4c23786850faf11ec1e047a5835a27722f4c2af0fad07662ca85930f4a0ae440d41ad83b217a40d6893f12da099474a8a3692db07642f481ad02d2291415a89bb013205240268ecb0c1e1b4c3128175090a290249fc5e903b206b44c642b185fa0fac19341ad82d20ac449f896d0c561adc30080990292022402681c7035a29cc03f83a11c8629b24b6c149013205bc0ba859305620994167859f127e0bcc0b482b5038e26fc539812f090625b40818a70927f0ac413281691d2a2a3c49f81c3141924fe15a89c301320524044804d1dae294470b822300fe0e847218a848bd324fc2f482b0942b094417745e983b217a449fc93f1471280e14e8a30931b28cc0e98a46927f263449f82b51376021c14e8a3103ca3b9c0c18a33039a280a4c6c2b51376076404c8149010e04c40b7862b053a1adc51885f503c2079c01180668bd30ad404c8149009a099c4e280b30bd21756096816f0baa18a22f4c2670bd107662c982d903b209941678a1504ce26342f44a6b856a271405980df02d60264044804d0b3a16542c9805b0bca1b4c2e5801105ea0e4c2378a97092a0be417d8a93152a25161b9833e8bd329dc15a80df02d616542c9894508de11ec2f44945810200840118075128917a615a89c501320524026805b0bd21b0c3148171010204bc098897112d2) (ReplayFast.packedGroup 6 0x3b6239ac7351bd12ae614e8a5a822f045c0078eef022e2a6414e8117001e3aa452d46039e5e17f208bc00f046206b408b81551e51045e08b800f035a164c11882d30c0636da08bc603001e06b408b8ab91c522a7c72a8a9495730134301800f0462045c76e807f0bf61b4c3428de90c06003c2f88e8f1571045e30181171dd938a675481ad0b2a164c23c8e289ddb003c7548f0d1c522a7a08bcde906ae003c7548117009a3bb44f48f1388ae206c5354eed801e08c430185930a4e13047548357009a19fc713c29d13bd19fe6e88ef68c07003c3018e270cfe37a41d98a809d6b3ad40ba467f9bd2180c0078e27076a2a3c301800f035a08c41da82ad1e523aa408b804d1dfa3bb41d78603001e06b42c9823105ae0a0c1568f29009a17fc36186130cfe267c05980e28cff17f436a867f022e3b2a788c25100ed3bf62ce84910b2a3cc44ef46038c0637a277aca610762295a765c2fb0715180e0078ea9076a0ecc57086031e2138fe14e8a5695c305540ab8a9e8c070134570807f0c0638fc1128a7a9c7f003c754860314a1206e2ce84850922206a570c603075e0d5c7968a7a8c070ebc1da800f04623aa4026860300fe14740dc81811dfa089455181d1142129d657089e88c07180c1ab8f2d13d1180e0078ea9022e01342ce84910c0601fc40d8485153e0894530481b8b2a164c46781dd0576294a301c00f06ae08c402685fb0bfe1b4c36186850c26180c26081bd04ca09e477b8ecb1351180e2ff86c30cee28bc53b881b152d003e0d6800f072a180c6f489bf1caa29d2301c395073238fc341400f801e180c11981ad0b2636dc1694e83835a164c11982d305ce2792007cde9035a164c301823305a60b9c5448603076a2a941d98233035a164c16982e7001e2a02552c1571549003e3018233035a164c16982e7146e0ed43018233035a164c16982e7151e180c1d78233035a164c16982e7001e088c77a8a8505f63a0c5174ef5899209440f08a649d07045c799400f86ae06b42c9823305ae0994026807f0bf617fc36986c30d0a19dc3178e8314ee003c0d84e8389923bdc4ff4a75872a16544df8dab14ea2b42301c6031e26290270bc4c915a9180e30181ad0b2a164c78f84789bfb1a141e04a478cea1ae636a867e8d4308bc04646039d061a0c3018ef514711a0e2ca839b072e385a301c6031d0606b435c8e3b148e16546d58155009a01fc6fe8f39053a17f436a867f022e1a843414f3986920bd419f4dfd9e720a742fe86d50cfe045c0d68a03071639ca523c29d14ae280e1178a2a8d7306b42ca89bf046a36ac51586b91406055408b804d045201fc2fe86d50cfe25241b7838b158d2526026895a8d73055402680050d72291c1b78a311292089403f4a2b83c22866129808c929301346fe46b98396070c51546039d06180c54a83b31bd1180e1ca8e83022e01342ca8155129238ec03f85fd0daa19fc50c8dab1e7e180c350c5950b261a842d9887e8d430e2c56146039d06013408b8949072a055471d807f1e7e286430086b70d3e3cf479d83490c061a8435c85ff0d8618bc17a800f068613040d882b90a313cfe14e86829e7b05541ca8a45149616cc22e848513b93cee2fd86d30d0a0e541de4f398bf61b4c2f28f0e943328f414e8a571dae070c50c494982aa0e5404583af07662ac451e822900fe17ec2fe86d30daa17bc33f838b000a0a7452b8ee703c2252479bc1e700d53a0e1988e831e6b26fc6f44e839d0628e46f48399022e0ebc54b82fb1e6628bc2648aa29e6719d4797c6d50cfe0e2a741c399066201340aa8f2f1c760edc03f85ff0d8619dc1ab8399009a16547414f2f82aa0e6408b804d0b3a16542488f2f00fe08a452289dd1e63121443c4f2f875e0d5c1cc8f2d809a17fc361867710360cca790c5530a8e3c8407880fd05113c860aa808b003202b405a81e502320a74780481b85f60a7440d4e7f9bd2164c12081ad05a6167c73f82f29c17382c03f4117822e16542c981ad1e4211e2795c23f1b113ca608985930296396c4f48f2785060b5a792c0a71e3936261cc85930a4e13046c44f238b2a0e4a6c4c3371b120f02790c1171e3f0ed46f44f1d8462023278dc9511dce296a4dfc54f0a8e164c4df4f1986c60eea2f8c23f0be13c562a785470b2608d42938e5509c52ae611887350be20f041b78ab89e27072c56a4f0f809a3c4a4dfc235137d1c1616d87049e1b06b471f468394ce3aa452581c30d053c2e7858ab115670e5c5594f0b873e0e6455f4a33843e08a45194ef3876a11e2773c22f1dcd3bbe7138a889d1f12144f64e8386660bd41c84e33804601aa08bc1171bd12a960a589fa945f0e5c02682fb145d29de0268a2f86ae0cd24cdc39712b701fc6ea85fa822f045408b895b133628bc1208a77153d28be4d481ad0b2629dc54f82d705a6099416c8eb713f5266e2ca899b145d07a60f48248945f28bc212895b022e04540d685931dfe2a5c12082d705a6099416c8eb713dd256e5528a77153e09044ad8a8e94ef0a745308ea90476079453b8a44954b1094517859513362a5c120895b150928be14e84250b2a266c40dca591d5208ec40d49bf89c6149a4cdc3af071d206e0f28a3f0306070c50e47358be22aca0d6cae303590ad60c082031c6506b60d682b50112021c2ca881b0e6a271c6d585f11de5))) (q (q (ReplayFast.packedGroup 6 0x1f2420fc5b1083d06b604d81ad14560ecc5104a2b8aa6151c1488595137e108c14e8a9714722a7c21287c9035e147445b41ad846a154c2a38291001e240c5298a591462264c0548267035a28261d9808c835b16542118a61084a1f2204dcde9046a145c007809b11e6272c4d980a91411026e04d81ad144308d4007829d121a2876054808c835b026c28b81ad053a17f230ecabf014227ba2feca99014227a215dc00f11ee028448d409b94b2287453383a3146201440078903015226f428b859f0b3a277c04d82bb00fe024c4a0803708bb393403a42bb8b2a164c23c8a67074629842128eac8137277c52c8a67074628c40288517013601fc0508a5a8137299c1d18a3100a2003c48185ff0d8619dc04d8ef505f60aec52d833506a603ec52f409b8c021adc34f85fd0daa18744ef83a314a616cc212845d0906026a50eca5b046a003c48180a90a2e277c504c0a1035a023228bc517044a088c51c45179dba294a0d6c3b31c8a0ed41ca807f0bf61b4c34281ad0a2e272c4d989cf090a0efa4bfc425151d145e1ca83b31c8a01fc2fd86d30d0a0ed414e8a9913d22a7c54a8aa306aa3bda0d6c6010d6e1a7c1ca8a59137a296c53089df084a121422d409b9e42297a007c09b12fe06b42c9823d05ae09d4169859f05e6282404d897f035a164c11e82d704ca0b4c16c85171e3e003a306c6b70c19003e2ca81ad025602b4707812d1c02003c50e8eb702b627ea50ec98902a226a2211c3b5137d003e571809b12fe06b42c9823d05ae09d47548423001e06b404d859305ae015475c400f801e07744de4423813625fc0d68593047a0b5c13a82d30b3e28241798595035a04ac05680191c1e04b404d8593047a0b5c141804d0a2e02141ca8e1500fe108c4c44a09813625fc0d68593047a0b5c13a800f138526be7648a0905ce0a324bfc97f1cfe026a4bfc09b001e06b42a985470b2608cc16982d705ce3a14146496b809a108c03f4949872a0e7c2f88a94884701342ff86c30c2628840704389871226ba20fc423083e360204dc09b1bf1180e782897f1499145e2cf859d0b2a385a04dc09b1bd10e2627d89928577299c2658a308137003c0d6859f0b3a165411a8ae30136271454c8e0f025602dc4b5800f138a39d40268395075e0ecc54b8a9505f639ca04dc235001e06b42cf859d0b2a026c76c809b05760e2400781ad0be23c746db89c704a63b0a1c4c09b0712003c0d685530a8e36dc0ec82911c02145c4dd42bb86620e641ab89bf1e1a003c39a8ea915c606b40268f1d1b6e094c76189cf1b0e26ca04dc38915c6003c0d685950b260e541da87351292026c4e58e010256268c05688bb0576180a4a4c00f076a1cd41d9839515c608d40d6804d0b2a28744e382251c0204ac03f899d015a17fc361861301c23a0c1338a3c8137003c1da8735075e0e541c48ae3046a06b42ca8593013638a44e482251c0204ac4cf80ad1176180e15c85d881372524754800f076a1cd41ca8ae3046a06b402685950c0638040958019015a06e42608a2f013619e411286b713261854071460392923aa400783b50e6a0e5457189bd044a180a4a4c00f076a1cd41d7839515c606b42ca8949147e27241148a2a9293003c1da8735072a08d40d68595129204ac00c81e51d1e089476ec22914613a3e17d835715c6013403f85ff0d8619dc1994949801e0ed439a839515c626ec114809b0992274a1c4cae3046a003c0d6859f0b3a16541c489c51532383c09580b712d6003c4e28e75009a0e541d783b3152e3a3c54a438995c608d400781ad0b3e16742ca838912923b664e58e179c1e04ac05b896b9db202324a4cae30712003c0d6859f0b3a165470b89490be2271c707812b1e3a02dc76c49498b2a2b8c1c489bf1b56385c4b58225001e06b40268f150e6a1a0c03f85fb0da61a1476e8ac706de252276ecae31b220ef41b78adf090a27fa70bcae3071225ac112800f07323c3439a86028713003c1da873507660e544b58225035a01342ca807f0bfe1b0c30983891d06180c4e58e010256385c4d14e83801e06b40268595138e3804095899d003202b407082651d45385e05680e2871325ac112800f076a1cd41ca804d00fe17f436a85cf07660ebc1c48e831482385c55f4389801e06b40268595138e28f4558812b02fe0e2405680b7002200944ba4e83801e0ed439a83950c0528ae700812b133e02b413385d892d708d400781ad0b3e16742ca8e8314563aa452d89bd157a383c09580b712d63c7476cc0a7028d25ae00789bd0b2a06b409580b712d6009402683af076638a450e8e8f871239ce1ab805b0666390e31085e494573a0c11a800f035a390c4df8331145639cc52d8a3114ca0e5c114836f1caa1cd44a44e439d0608d400783af076a0ecc7218a1d1c521cd41148e169d07024404e8f1a9c2f0e54026807f0bfe1b0c33b86031c2e0ce250ec00f035a16544e38a1d14ad390e00781ad0b2a26ec50e8a309c53003c0d685951392296450ece3d02551cd60ac815d135238044e7460386ae25222f4ca591dae287204dc04d0bba28ba007c00f0132026c4f085e9001e026474145e9801e0274048809b14de2a6414e8f1a83b317a40ec400f801e37e208bc07f05f6180a007c00f0462045c1ca8abd0e6a2af41ca839f1c862afa55ec39507320e741cb8abd0be2) (ReplayFast.packedGroup 6 0x26c70085530a8e0a44168859f0b3a16542d88ee70ce7079400c8129028e3a6c07f862f8f3e26622d8c09b1c02154c2a382910b3e145c2d8862f05da19cc3cfc78b04ce28da3c5c7d50f3d18be168853f0a8e0414317858b8b160a6a317c2d1020a03fc70089c705b218bc51f8e7d13de18744cf8abf12ee2b0413380af09123ad4070462f85a202a43178749806e3c42339cea5132118be2ce82d101fe02a411a862f1c02167c2ca859b042a051c0948013015a018c1a481db0b2a164c4af878b05721d222d8c09b1c02154c2a3829105a202a411a85170b3e00ec6c583490ce60bb412b8eab03ce2a1449d81d9138e0e1c4cc815900fe27142fd80030da616c434283bd12a119ce1688547020a19cc4e4cdbb0535257e4e3838712bd271e02780511321257e49d859f0b3a051c76d895f138b01fc2fd85ff0da61b0c3428613077a03841338a4092bf167c2ce81471db6268c499898912be028401585b08ce700ec6c5853f0a9e166c7488089137e0dd412884b7034918be7008a591462277c73c899314b601441338397014201fc2ff86c30c2618bc07080510b2602b40058d7d0362022450342d19c02003c47f891711ee23bc0288229029e099c15d892b074613ec4818e7b1dae3b9c0f388fb11ce024c01685b085770144007823512360aec1cb807f0bfe1b0c31782d1036205e40bf81e512050b4611a800f0b26130429383b3124e132448a409b8ce6272404d8ea905a217c44e382fb073e08fc4e289bd044a272c4e983551366014c2c9814f014201fc2fd85ff0da61b0c3428677066a130429383b51dee273a510c37709b9284600e832c941306040d3494981d6031a49fc39707462b5a40dc081010a11e2339cdf91bd2206c04d82310b260ed42f88527098224fc54b8949153217f454a8673154524fe04d8593103617c4754859502aa282452c8abf0c3a2ac4563822500a60e641aa893e9413026c118859310360ed429384c10be20a744ea8ea913be296c5328a57014219ce1aa805305f60cd46ea8672927727844f9809712752786050809312a127561cf8ab2937717c475489df14b63c2c5328a5701420d5402982fb066a19cc3698685078212240828a5e936f003c48182bb123624544938225072e014c17d83551c91206e04d8ae1136e2a5c54f84251bd22a7c1d089e91d5217c454c85fd152a206c242805300fe180435b869f08b526de04d8ea9136e0a7452c49b79bd2026c2f889d51d5227844db8ae1137601fc2fd86d30d0a2ae45048adf156a0d541de4a099d52109414e8efc93c3089453a8a6114b6109440d49d584620e541cf8f0893773aa455c8ea90142389a4dbc0531c7d17c61d985f0919f00ec03147d58b260acc3e1409b813637e23dcc0f905211bde1cb8e64835b0e5c03f80a30142278204dc09b010e05240d689c5139226ec02882290dee0b444ea8ed71dce07841d189b7126e079c01685b1012626ca37bc9bb13a61bdc76b81c5136d1bde4e489cb072e021c04485930a4e13044dd81490dee02844d946f7937a05fc1148051001e23cc03f85ff13861b0c31780f90362099c4c341ad835a164c007890d0b3a165437b8a2114f51bde37b87b88f9300dc77846f7835a2a5c54c839701362a8c51c87c90662037c0b38ea713d217f478386f71dae071450846f794720144007890d02920204789834906c237b454945e98126394a0d6cde90f92026c0a48089010e164c29384c1035a28fc563805104521bdc4cf80b304ce17a40bf8e25036117a60e285e88def2afc19881490112059c4f7861d15861a0c03f85fb0da61a1477b834906c23abc55341ad8136164c043800f0b3e16742ca85530a8e1bdc14887d51dae3b9c0f0825103b2233c0a281ad141223fc5108a369413099c75241ad83b204540d648cf884a289c52281c515bd1f562a985470dee0a4404d87d5119e0a745044a21820a3aca504c081001e16742ca8593120600dc23780631283105424a48cf8b3e16740a2829d13be28c44a089930262099c37d47d58f721bde04d80870f9202042cf859d0a7e154c2a785470b36059c3ea8ed71dce07840f284b9028a094400a86f701f2018c14480f306ea07644b084251da22b7c51384ab15591bde00788ff11ce248c47b82bb11f6014411483a10ded1f5604d81670f920cc4504829d0b3a12442ca859314b6277c7818a61090a1f5415c88ce941303b404d4a038b3a12442ca8a5b13be3c0c7988a608f931f2404d495781fe050a3e4c0891e691ee60b5809a8def00b4729409b813637a20d6c5930e060acc37b409b813608bc0f2800f0aa6151c0d689c511e626ec5048291130e099c3db41ad8136280c1d983b50b2a06b454b8a9f084a21b20d6c1ad013608bc0f081e703ca3b9c76b8e451e161f2450487b9147e267c55f894d0452099c05980970bb11ee621185470aa60a447228ee7045e07940bc81e103ce3b5c3dc80b312ae109412881d892af2b4455a8a2712ae0bec016809700d6174e00885d30be51ee62ca85931dfe21fc15c87b8941300642a9854701f20a2407847c9801e23fc48d88fb11ce08a401680970b63393c035409b813637a40d6c5b1138a06b439a45b195c206b672a8422813737a42a9854701360a440078235035a27144e488f3137a02a450489bb130e099c27e84f90b2a164c21189cf0fa6)) (q (ReplayFast.packedGroup 6 0x37a44df83311405002604d82330b260b9c1698eeb1cb607640d68169055a0aec168893b00fe26cc3d280ff01660e84212896100110b4604d82330b260b9c169859f0b3a255c3e4407f8112396c4e3859f0b3a05144f080ff1cee258430786150da61adc31286011d0205bc318807e8577167c2ce8595137a277c5308425020a03fc2478a5f02863c04241873283b3003c47f8903044613ec15d892a835b026c119859305ce0b4c0b480891dd6396c4e38991131226344d483a1035a026c77582330b260b9c1698169130e3bfc4c4859f0b3a16547738145126604c438d41ad8b26264c1c482230a4e268c26080a11c0606c204dc41f150a026c168841f0aa6151c700828b0b3e0bac53d862f035a3aa430141ad81360b4420f85170f16154c2a38e010516167c175859d0b2a166c0ec83870c5e3aa429f8d7d0252021c0408163036e06041078077028e040427e81ad13c914fe3c58e010a9e151c00c80b7036e06ec0858083047e2884031441f85a2026c089800f0a7e3aa4301841f1d12243454b89e914d2013c0a680ff013e25c40578105153a162c0b185fd1c15162e04d81131d1227a41688a69152e05340278ea90c06162c707441f8b3e0b44177809b001e167420f891714da27bc07f809f05b6041456085cd02c62b0c247848310211736700899f12ee02bc02789ef1cfa1754707441f85a214fc75486030b3e0bbc04d841f01fe041427e804f02b2173404381630bfa06b44b180af0be106b62ce848f02b217ec04f82db035917f61d089d8835b013c2ca81ad025204b470945fb8b2629c4539848310220acc46141ad809e006405681b704ca06b407045cd81360b442cf82ef1d52180c20f84fd02b2013c2ce85951c1e04ac0a380ad014a17342f8c0e3035b185435b8601035917361ca808d047e24fa27ec2d11d52180c04d8e0109fa17fc1cf8f170be2267227ecea900a626742f88388883f380400789051cba23bc47b804f02b20b6c20f88eb015e13f40b189230742382a27ec00f1c0223bc02785950b26383c096816f0c561adc300807f072a0e8423c8922883f003c48189050b3e16542c9859b1c8202dc47382131afa07ac3a981630eb613e427e841f124514fe168809b1c02044c00789c70a7e3a244868a97147227a4534814d01fe027c10e8971015e04142e68e0f02c62a7c7348e0a8b9b2a744f48a39043a05344e3858b825a2a6404f86f7091217342fd453f813638044e382d1001e14fc48b8a3f14da39f44f7899f01fe099c04f82db12ee0ee4082860f15821b4c312817509122afa29fc09b05a238042a985470522167c17785fd020a14fc2c541ad835a01fc537809f13e517fe7008989132a053c04f82db00fe17ec369862502ea05bc4d38483025a26a40b18e0e8bfb07641c38a331c02271c007859511fe241472e88ef11ee099c0ac82db00fe17ec2ff86d30d86189430983b911d602dc7698128877302bc07042d185a2026c1dc8a9714f6044c744800f121a1e2c05480ff12e202bc0828a9d00c60d244f4814d009e2a642fe83970912187475180191bd235f42f880891e562a5230ec04f04ca03842a8c60f0da637f21dcc2d104623aa404d8e010b3e154c2a3859b07720bb41458ec31d2e3a8c0de82150ce6005400c84c11c82029c0318d7d02160d24044814902c60ddc54281d9070e154402789e515122a0454780a10cfd154670089a3131226a44ce80a11dee014c6e843b981360b441dc8ea3003235f433980150102041407f801d1d2e37a42ce85510a7e0fc4031854f0b3617c41bd84b906590ee61688ea901363804132867301fe0ee473e8a59133e25dc112804f015e038430a86b70c0238044cf804f1cfa187455f8abd00fd19de25588bc8773166c295867301361e2c16880a9020a167424a829301fe018c1a48265022616542c985f106f611bc39a83b90b2a164c33982d1020a11bc14b8ea9044a29d45328a5f14c226ec24184eb11810ee62ca85930b3a125470085510be211bc4ea82310a7e0fc42a7859b0e923aac25c87d50112149c2608703009e0cb417a86770d8617fc344807f121227dc4f989fb09020ee2484c5950b2611bc0508ad1159a120c4374677809e19dc309833501c202bc4ba47039346262405087028fab1654095879f80360cb23a4ce010b3e16740a3893b1c1e0224381804f1c6e39da381c5950b26167424a846f134626244d389a9133a120c0298d888ce70b4404d800f122e19cc495800f1d5213ec4814673801e23dc0a782311d5216542c985f1136e130429381b9011200640954517801e2422168c09b05a22a5c007890d0b3e16742ca85171dce08bc0f280190252051c07f8a7a8a2f003c486878b0152018c1a489e902263a240a68e01138e145c54c85fd072e01fc2fd86d30d0a29ec1cb800f121a041454e85b189120eea168c09b1c02154c2a3829105a2167c2ce85950b623b9c11786728b63026c70085530a8e0a442d88e3b0b3e1c0c17687488f1700e43c547499c021d24542478b8b3e16742ca8e9c8e930e243cf878a8e070b4408280ff0a8e1c0c4e480a90e911c0e2cf859d028e383c0b181491c02167c2ce85950b2624ec0a38129015a1f5451f89ef1592267c4bb8ac3129a099c2d981350e051f564e38389127e01fc2ff86c30c2603843cfc267146213ec52545b1846a) (ReplayFast.packedGroup 6 0x3322540c3b3068929de11781de94eb07e44e34a73976a00ac5ff4a718cc229be321825e8dc71b8c36244b1893612c24ccc999066529b6011806894d308cc1664a678466095a532cedf07791b6e01986da94c308e40464a5f847a06da52dc0af01662d7a52cc04f1c15295e024801e94a71294528c57b0ab529361d384c50669292e0af80bd01e129161048a41814e01da331cdb90cc528fe15c8d751af216e224cc499095928f622785ac947315d42c64a33816e048a518c3c907dd28ae2868532944f14342d64a218aba0cbe154850f0b590c961928017065d2866024832e941b0bfc1934a078c96097a30fc68d0c3d280e22583c907e127ee1e483f493ef0adc13549ed8aaa12e425b804906020c9a4f4c31d1b61279634686cf0b0927862b2858493bf128c250801e93bb0f2421849d98a9610c24eac24d1431274e291808c939f035c1f849cb9d3e16024e4c2510a5d271e0c181de938b3a7c2c249c3874619f24dfc0130345251617e8944937b05bc47580669377010c03a49b7808a069a4d9c04f0672367407049af8056013c04989a9077238c42f749a9826a019a4d3c55f034d268e22881469333390c02d4995802601d24c9c15f017a048a4c8c4150925263603388eb02e126260ac826701c1261e04b802f00d525fe021807692ef14a42d64975883a11c24b8c97107360e946a749719ac20e646a8496d803602e405d8347099f133c26a855a92c716a4295496188a616b24afc309060e156a4abc303064d254629085c2929b07740f9493f873619f249bc165011924ce173825692570ba42d6490580460d8c482492786da248e02d891f8bda246e33583c0922f00fc03b491585ce0b32488ce311c3124360b2823305ce09dc1664909846a095a482c78b00b5240e0538041040601da47fc1690fd523ee17b833291ef02d407848f380920c9a477c17100d223ae72c862691cf0ec41a347eb848236523eac3b106891f2630585f28f4b0bf41d8833e8f17179c72c80688eb719ac1e1475384be1d266e2829e8563011c158473584be190c33082dc8e6712240b8470385fa0c9a37bc01d06511b962ae85ac8dc316a429946df8cfa386236dc3d901991b4e36982cc8db30bf41a346d587660bf41a0453b8a761902369c2410b851b2e17b8334842300dc03a420d842216a410646c38b82090416a46bf8166052c2f985f51c7218ac070816f04ca0b6416646bd85fa0caa181c3030602156a35dce070c35082e020820b00ed1ade1ce83bc851f19343204287850e153414746b5808e363a358c09d1e311ab61cd8ef686730e8419c46ab8fd6205a1dcc14d07711a9e0a68efa8d4b0e6453b4473801e11ca351c04503451a7e1b68d9e80b7013402d433580a60cd2199c05306650cde0298336836301440d840e3809e038a072c04f01c9039e02780e681c3013c07046998d961ab2328c6cb0ca118de36586368baf1b6c2eb460b8d86182a33ec6d31419172e36985ca8ccf1b4c33e46658cce199232dc6670cb5192e333864a8c7b199c31e46938d4e1a92346c6a70d251a0e35e86b48cff1af4355453b8dca14ea339c6e50d61197632e86ba8ce31974351466b8cba1a32329c65d0ce118ee35b869e8c631adc34c462b8d6e18aa2e7c6d50b9d18be36a866a8b331b842cc461f8dbe16622ebc6d90b3114ee35f853a8023175c00845cf8b9e00422e5c5cb0021187611c81e48c3702cc0278e228c2b114c6e445c98b26194a25cc55f0971171e2c985c88b8b164c2e245c38b26170a2c7c5930b8d0fc62b083f08867165421944358b2a10d221bc595086d10c62ca8430896f157c25b44bf8abe12fa25dc55f097512f62af84bc87ef15841fb43f38ac20fca1f7c56107dd0fd62b083f48b1b15742c644398aba163a1c2c595087100261c280088c270e64341460f801e39aa301c5731b7518061828d988bff00ec6c545fd801e248a2fdc00f123d17c6007891a8bab003c48b45cd801e24522c5c00f122114fe007890489fb003c481445d801e23fa211c00f11f5107e00788f68713003c4774387801e239a168c00f12190aee00789268497079c0d141dd8c8e050635e863a827f05042d5813e83b30b6c12541ad8d0a0efa08bc21f0495002604d85530a8e002470089ae8013026c2c98009059e25b404d80091d2a270c004809b022e3a542c982cf14a209442ca81db0ef5045e04d82330b260b5c0b48e9512fd002604d82330aa6151c2c98009051a0594169896d035a002408b85470aa60a3405480370b3e167422e41178136151c2a98009051a059408b8e55084637a208bc59f0b3a05140d685470aa6002414681171366273c4e58491090a1c740798960822f026c55281ad0152151c2a98009051a0594119808d072a07644ee89fb13be014411184251bd20ecc49d811713d90766552809b0a8e154c004828d02ca08cc0d680a9011a29446f483b312763914079896103ba38520d6c517001309940d6809b0466164c17382d302d23bac72d89c7055a167c2ce80091dae3b9c0d48ebd028a079c00a81d901fe39dc4b0860f0c261b4c36185ef0c3e0aec4d98e1d0f490aee0f382d1057624da168c0b302323be415dc09300d9076600788f311ee11cc47d88e7016600b4098809300ce04642f7807f8da6186a004c00903ba026c119859305ce0b4c0b48089137a)))) (q (q (q (ReplayFast.packedGroup 6 0x15e42c74f4187fa220279fc30507560e3279ec37b007a0e02354c49b0a0e1aa42564f3b848214ba79cc4e50b093cd604482d49e6705841694f3181920982797c56d056e16da790c49d0ace1b047904f2d84c2375c7494f2b861a0bfc25b41918322060c25c46c98d921ba229dc53b04c13ca60af80bd024938ce71985849e4f2b7c2c34f218d8e160a78fc6c70b0d2b0e24f8f1e87bb2b0c1ee4f1f8ae6137278dc41906f5225622c88949073100441c44e589ca1b1a6d2c0cb1e351a7e6d2869e9e3705b4130866305c13c6600b81a69e2f14f42d64f15875e14ba47bc8f7021d37161518dc504bd3c4e37185849e23068425e46c98d923a4a787c5d70d8e3a4a731c2b31cc53c360858379020d3c2e06583e115872b0c1314f0980c6041a783c23b0a593c162b8858e9e0702dc06e484787f60ff44234add93fa2b742428ad29dff3bfc240848913f13c062b289c49d3f3a7c2c34eff93ea121456c4ecd85362a2a51fc56d147d2636049898c9b73027476648ef812623ba556c5a1155931ce04e8db898cf319c6394e69813205c24d9c15b136525b61d9896c9c9f00b47344dd986ba376271bce4f1c6d3bf604b8068935300ac4d44905812e2412356c0a10d590ce602983389d9f008c7674eb7872e3ada77dc1631d1d3a9e0538ea69ceb00ac73a44b18a0e12c26c7c1651b1d3be615b8dce8d8705a436143b9809e0ee277bc5950252006c09380890726058404d442d82c610b26a7c0371a9d3bd6045838c9de30ed411d808c9ddf0ec44a24eed87923bae06b83f483eb06740fa4ee78586362276ec23103793b6e00c8013034d3b660c081ba9da7155c2714e079c0e016a37ac03b0de923de47b811088eb0ed40b485c108e935860bf8d6098a7011406e4b91887e111c38d4aa597222a946294ed1889e0fc2726c3571ced38a62bd849f09b936967148da48d3f38a45ab869f16b138a67268e28885b031421647eb814a1faa766c36d0b61084605282109d930f242194ec38ab60c0c75cc4a7003d37ae2b28deb0b693ade17c838a9b6706246d94315806a0d8425583148de3065c0cd86f09d6b143c12b432f88a20cba759c2a705d93ab611881b89d4f07ec02180729d4b10fc1e383da9d3b10fc1e38e829af316d46bc858491df00ac4774e9b8bbe161a748c1711cb7396c3164e8f885e0492744c1a309793a1630e82ee937b024c4de4e838d220f6a5c8c135025e2e42740c54b0ab20a4273fc5fb0b5939f628b85ac9cf3056c0714e779cee0d8c1b48d589cef34fc1b78d429c930acc7244e75826a024c0344e7394060c9a477c13511dd1f2601580930f9139ae2aa83f4964b08745924dd986aa3762592c223164939a60f7806a9ccb14345f14e5b8cd60efa72ac64b04c519c630c867108bd394e22b848e9c6f38dc6a083711a8538de1b38e369c9f0d441ae835b1a9539361ad835d06ae35a2724c6e31d2539160a681749c832acc13041ad8cfa06b20f4c1e909f938fe00485d49c77070c6534e3786c63552719c6c70c860982714ce2906da0dbc6ad4e299aaa0dc46ac4e278d8e1a441f04dd9869e2d0a627c49f09712ca65948b2289cb190c13144e189ca15242704b9d86a2344a3e4c1350f912e365c68c4f02662e725c6c135025e2e32513c55f144d2bee2b285b495eb0acc6ec4af38792112c08183f49527054c5494ae98336097a573cae715ea2b940988af295cf2b9c574813315f52b9e09a812f15cd1f2603487c9019938966888b2e9c47143425b462f8052016c18a862f0bcd3876152825105e534461ab83631a210a562ba82950b1938661ab835516b5385e28885ac9c2b19fc12f4e138c5e0c4a707c5711b75382e16e8e038cca1baa594c1c1165138062d68453064d2c360e48b0c96032bfc0e48b0098cf072c0e98c669bab11c42c74c97889a16b2588cc9703962c42650c1c7038632826e8c1c316ad372624f84e2955b16945564db98bd619e41ab8f0f066536c622681469b3f0bdc1a683329b33005c00e83cb07e536561d9834098e731cc0e38c6c9b1f08f47934d8b85fe0e4a6c4c5790b8910b6216812a9b0f37740db4d8185fe011c00f4d7d885e36aa6b0c2230361354606080f09a9f02940314c9d875e0c341c646738ce61902648c51b159315dc2e145378a6e2b2262ec4510921307e2bc82c30b1d2ff62b2858097cb16a42d38145122f245c0a14be3893e12da506c4b9096e01245064bd386320c8400f479f80261e7a5e8c2b705bd2f262058a0280f7010c03d4bc79966330427d8cca8b9315dc2e44ba18ae216325ccc5730b192e3e23885c697132f8c5e8813116d52dfe28985c48cff19fc3234ae397be04c45b14ae18dba097a56fca6f0d8d2b5e24d84ac95a3327460f826719212b365e38b5d02622f22564c3dd158f0984561c64b0d292afe609813516fd2ab64d382148cb314240ed82a30a021a0c32c4aa39546316a553caad154e2f940998b98955b2ab46254ab38c962aca55ec5850bc21b4255cc02300b63b347194ab5826a04bc5c7461f8c3e0f6a559c6d10b052ab65e9813517112a9e097813116d92a960998ba095472ebc0988c74953f2ff462e813317652a7611b818903712a6670380e0952f08c42e54a958a12076c36b8e61053d063e0c781910ab5172e0c081b882f701440bd85ca952702cc52c4a8f83a6) (ReplayFast.packedGroup 6 0x12846d6824f064e149c0448047205d420615c87c0a0ff02bc071507d84a2085a4b8c3a112e12a5654a87729d0b0944742820e83d306a40f4507b834641e61288532a0ef007400c85950256382404490759e46026a839c50d20e53e5e7cb88b88c8b191412f5057819e415a3c3c5150f0d41ae14480fd052141a611e81b8948341ac520850d20d20104839c1a3094612da838c2410a4d41be0ed879a8fcb0abc3f2506d85660b7a538ca71108d41ae520850d20c212fa834ca411f95401e22683d1023e401c833cfd7086d401e2268433023e007a4fbd00711710a3e12f828f13ed419627587608e93076c3a450638a963eb2830c2030a65417e41c883720932b7c4f04f778af637ac2ad485b8566412241fc83f10b6214422185091eee2172650c1971b892c9e5938b0f1942325282ec3c920551fb60cb87eca0b7020c04082d2a0a71b1c700c6431f4d29060218e01148228aa6aec4f520a52cbe6ae8e191ad528fe1aa836f165d1dee3bd8a3ea0b31d8c829c4ed0f2d1d963b2879a9ff3102c24a49cb939635e2724cd33138937ae12c9052939739247fc479982ce043a3c8c7910f323fe472485150f2d1e666f587728f231e443cd87991f72410c4e55057853641560758108a07f020c0428526964f40fc593504b88de0f24825505384b6007a700ce0120a3080c515504f8a4e14c2826c23f037135ee2b28d7aa09711bc2268437023a11dc1da85309af315946bc504985721eb244ac895112d411e08d8142a08b0c9c25084b89c03010c7005043888621aa820c0bd020d40fe0e681c1163540ee08e81429c030aa4286855f0972153c2508e0099db2cdc67681c71991389e08d8a07819e04fa471c13f0212057c075812a901f203c1ef48d391a6217427688e291a73f045038ea509d6234a503ca070d2922c62c28e271f81229e458903b114d40f607681088fdb3c9c44947e98ab20a221fdc7e90fe620341fd881e8fd31fa41ff83fd0fd922c642e88b107f6237a81dc3ff07fa2142593ccb719422c9a81cc25d06051e8615c87a0a06f11d40b38286a06b19443745033817202ec2ad503188a6051a812d025196e072c593502f825604fa816cb591d9e2f12815c44d08611d2612f82b30e9140a66e38f2e91b706bc46d502787a210ca39ac2af0e6940960e481d31635408e064813ea04311442d646c98d922bea80fc41b021140761fc901b88a2125280cc54b139d405e11982d4901f0f1c40745df8bbe35d280ac4171b75404e20b8602a0230dbc47c500f882a0e0a036ce5900d9104e2b9841290fb21f421f8868a01b0c4441a500b88ce171a804c4171c1d401e1e3889c90cb110c4324e159b6e0bca256ce1509593ae62528eb8a00b19ac3164f138aca3c4a3bbc3fd0eed12c670a84b0a0073ac41dd500181460ef27ffc51b0a551dee22c877a9ffb371c77c4ffb81ae10441f84ff98a2a1d5a56bce1515ad3fde0d784cc9feb03d40a14ff3875a11c27f8c4111c1d3fbe4af83469fdb12dc7f5c04903453fa620c8e0e9af735ec2c24fe7875a0e3a304c6090ce93f960498e5913513f8e20c8f9e9fc32f4c25b4fdf897212dc6f1c0491bc60c9a7eec2970b1934c669884369fb7006400e83d29fb3021423b4fd7875a0e327eac30f1c453f4e290852a9fa308fc0db4fcf893e12ea7e6c4570b1d3dd62868c4e90c73dd44314fcb8a1a12fa7e4c5090e893f1e28487668ecb1d9427487989f8b005400e83269d3b3a747e24a518abe127c5284fc58a121daa7e1c5090ed93f0627584f510753efe2b485670f8d3ef625181a2914f229c200883e9a7315a413447e98fd22022423c24705b91fa620087e8907334e4423883911393dae6b48c8d090a35ba69cc8971ed62302699c5650ad2159c3f14d31875a11da67cc2db19f131fe6988d33091231fa698c483090231ea63ecc7d1a62121469c4fbb85fe0e327dcc5090ee93ede20088489f6b14243b94fb388a6035c20783f69f6314343724faf8a960f8c6dd4fad89c6137c7d5c3b3067d382e79782b71c153ea60c381a29f4f065c12f4fa585fe0e424e5c56713953e8e56f8e9289cb13942c34fa188223e7e14c8590893319fc24c4f9d846214b27cdc87d087a22127ccc57b094e156a7cbc45911813bae2298eea9f2b221c21e887e9f27169c2954f919986071c5984f8f8ffa10f43fd48bb8aca22ea1acc36b06ca0d6469f4f8d832e1e427c5c5650ace22427b7c08b1edd3e2620783f09f0f2204222871e9d8715ec7614e898a1a3a227c2c50d0a55218e43188609f07065c0f949c98a1e27227c0c5df0b053dfe75a85309efb0adc39a4863887a218a7bdc3fd10dd3de6287852a9eef159c4e24f75887e110c43c4f738a7a150426e4f7188321642563cac707c13dbe04282570a613b8677085329dd33ba42994f6d832a12e251cc29714713dae1ff88429ed32b7c6ba4f678ae2170a209c4131b753d962898f63848614c272ace550b313d8662784e10a6238a474b4f5f8a0e3d7a744c01d002e3a227adc08b010a3d6a7afc5090edd3d760ef822f1e0d3d6e12b8f149d130c3417f8e889eb30ff40658e329eaf3d5c38b844510c53d5e22184470e393d56121852c9c6714dc7194f5383820b727a8c50711013d3e289852a9e9b141c38f4f4b9bae16027a4c38d075e14aa7a3c19504bd3d1678a838c9e87)) (q (ReplayFast.packedGroup 6 0x4aa1c3c3910135047e1c3811f0552290406b90308cbf128c0cf84b8832306440f2456b8a3e07921c3c387093e14345068e65023e313c0d0832705fa27b46d6819f05521e24520855f0cbe22c410985ff1cfa35742b5465f870e127c2868e65023e313c0d0832705fa27b46d6819f032a0aa43c48a410abe167422887910bfe15ac32f8e971d860a0420d810e8cbf138c2bd865f08361a7c82f456b853615ec761827109c50e1e520850d023e0aa41c382170426060c3c84387823e0aa4520850d0abe1dd41c38787114e15aa32fc8d3112515ae2ff811f0552143441b438784860e1c3c4844d08a2224c4018f9705660b7432f8d770ad51dd61c3811f055214342af8775152e17fc0cf8dad0342422c71f9021064e0bf420d88e38d3e20d2469c29b059e216c34c47758a1a047c52082a90ee91f963f288288ad716e42b5888e906f157c20d88391cfd0e1e08f82a9148214342af8387114e20da458ced703ca08ec29848a7a042268c0a28ec10b2a033c8488089107f0e3c04d48379482047c1548387106e067c286855f083620e441f82130bfe39fa41fced70f210e1e08f82a903ce2904286812d08a20e1c20d8839176620dc0cf87910bfe2ccc76784f51a4920de2868775842a085c3ba84b88d331a6468647ed8946407a3cbc35d1d9d1a6665d81cb16550e1e28683870d32047c52082a9070e1e1c0cf81a10f121144286841b0f2217fc82b801e8f23084c78381e48f0f143410a8217097a1dd612684a303c91a6625084b68c2b033c4a4438788a2113408f82a9148214341878387114e1a6400e84e9032a29bc4698f1e870f0c3c3c4829b08a2113421d811f0552290428685650c2a007427485330bfe106c237883913c21b1c34888e3019222c41f083868c2b047c1548a410c291d266578b590386336234cc2a90c2b14341938015034213a610a8217049a07921c3c8951add047e1c38e6509d20c6c2868c4f0092127c08f9083034606041fc90191f5913a68428386899b0acc6fd4387870e407408f41f383b607ca1fdc43f0fed0e1e08f838711263edc42888dd0f2213d42b38ab2870f0e1c1fd811f07f2035c50143fb9072047a1c3c3870a1a1e2427443878f12047c841838707f218541fd8555139d0fee28684b9137e04ac04380891c1a413a1c3c3fb10c63f043cb84cc823f14341c38c4f1cca047c6f189cb0f120e1c732850d0abe2904841811f0e921a62247c40b091d1d264b1851d0f0d1a66846902089d31d244b14387870e3ee43c484e90d311d2683b85328d3320a43cd906f048e065c4a68fa689d31dd4448883709d21fb2339c1db1f4e19cc28043878f1229043a489e10d8e195c34c883f14e21d3a124c53f04920e1a538cf2d1e2a108a4e5c0d717911e1e28685331c1a1e1a423c163027d1d263a487728333066412f478788f212423a4c803056613960cb8a70823f047c27290830a1a1d247dc87750f0e0f241fa84b7097e036c7de4749823e1e2427290830eea3ee43c383c913961d223c3cf950cc3065c570411f8f12143408f8c4f032a19823a4d05d086e058c8258fed08ed198682488030e921dca08fc4e50f12420c08f8661099a200c77687968cc3047c272878921063bb43c3411f89ca1e24841811f099a200c3cb83c90566211c3308657139610dc08982a093973eec1d78f6e8f2f3ed47cd88470bae198208fc4e506460c6c3c490830a1a1e5c3c383c9086e047c00f84a313c21b1c3218f6d04bd1e1e54a878713c21b4433288468f0f20fc4e582b31af61e1c22c876c952b3e3c3a785091e011e5e3c4850d1eb63eea34cd05313c1133682c87590f2e0acc2b5849d0a2a16dc37386e90dd6190c34c866504be3d4c26644e589ca1e247da8f310b3218f454a88290f3641bc1238f82952b13943c48f3110060acc54a48478566211a798c8690886221278ac1132045382682188869abb167c04d8e09028913962728a2a907f3574832442385660a820f4c53f013607a421148058a1a3c5484447919f1a097a3b2c4430fed13963c48fed1c1a420c520850d210a422483b880513da258c0a28147016e0324095902b08ae3cc4272876509ea20fa272c791032e1392798c9e10aca1b146bb82b30b7120163c4908520ee420c5208963100a278436386431e62051a813c11f204d3b062d68ec102894226744838c9fdb022c7f650858a1a424a7e0c8a71f82421484450939cca378c6275083a10628aa7e0cfc107fa0ffc275884e9c1b021c70650838f12114c28690830a5641dc6f18e64a107143462787891f0a41de81f8908a03f143425c4fed810a095a3c4ca410a1a157c153901f08a240840a281471fda1e2450a501f854e2904286855f203e114c2d690770a1a114c7f64249835209240f584fc9dfb00bc77e4fed8abe0a9c2d6854f211a3fb425e501f854e2904286855f2106407c2d68fed20ef094470d82ee9fdb0a9c0a2814720ee1a8a0c2c557030a3fb280fd01f0a1a41e2848c1610255407e841850d203e03540d1801d09460c9c25b501f889a420c520813f137e04ac04088cf02be407a4dfc019137d423e02484b6a1070a9c520850d0abe420c2d6854f097a42360a2814720ee02dc3c480470136422e17f801ea1133f0c78750878722128417f84bca10b0ff47e38f0ea10729047c2850d189e113425c84bf0a66) (ReplayFast.packedGroup 6 0x944b24aab953a2a5c10a40118022243c1a4855f0ac20c94554401184a2079c5558055009a0d9c1a8836915b62adc862826521ca03f408190e3130227f405783b9135e366c4ac81fb0406298c5148f3f02fa004456250e595560da45484aab921e2aac48c50c58aba4312556c01d002e2ab2871c8ed06d226aa555c90f0692094c031803d1552243c569836515960414543490f921e0d841af836315b624940828a908d7b010c35e490f8692157c2b08325155e0dbc1b5890f1556041453e502594b21774676c00d06652c3e5878ca91992070c59b4b0f99da072c0e28b0e99db32540e88b1a98cf40946764b0198ce2c045844c63830a069258ccaff15fb318c0e58afc95ff07440e28afe962b030c0914b0b962a2c645854c938fa62066157881896332c540e781d1038a2c62585cc93161543861ab834b1691437e0548deca1bb0d846aa50db941a0c9280ec015003a0caa6abcb5506ba355a77cc44710cd39de22889409b7b15542a5901c9ae7112424a4bdb9aea36f46b94aa5954a2f6a203c407092937862b28de097372e6c77c4c45844a17625efc5731b992f361ae8e7695c72b8c5e64b93972631140998bde9927072c0e981d119252f3e0488ab8972b04cc5ca4b8d971a2f3a769c54d1da543665b184ab16dd435e75a852a961b383c0828ba096172c3458550d5826205c27adce4706690ce60a980b31eb60ce22cbc597214b13c48524729888a110c39450d38b2616b2788c51106463c42868c215219f029c03a50cd888a175a865c92515a60d5c55b50c99e3a137a863c0af01c9384e70985e6a18b0a6c54850c38336065c3c644ad895a157486183fd10e9430e43785a31b4f0fe424a44ad9b4e430c25646af8bc21aba256c5610abe22642ae889d0a0e12b2861c55f0ac2066c44c48a38abe15840cd88a29c87390c7cb50c19cb239d285fc3f91dfe27c42418489159d42f60ac907ea17702744cc46bd8abe158435e50b98b4612526d3cda7216e157443a50b787f2168c2af83fd09e2125445e4da78aba15846d3889ca16b147c2964da78abe15846d350b38ac21cb40658896a16315ec14842a383b60a8a7fbc56f1fed3b7629a8edd0a5942be05b8efa842f01bc10b49618ac20aa44b050ad847a361a855c30b08560e4a854d033003d1bde00a86f6a14f08f413a8d86a14b066c2564ec38a2212e265cc51b1f09328e6f58ec29653076c3ab4b1599462ca458a4ca39972071c0e18ca29973326c0e68cb89887054c0ab8c4295f3013457c41e98b3e166c10781e895f3013c0298af8a147169c2d48144936f06044db50a185860bc284fc5610b2a112c2d649a3806e268a701d07505fe026a624c2b9053d2e1e7018c49170d427622983f4a13716942d181429c0704d45c34b85826a04bc5c24c4d9a06132465d47e98a961fa2413c82705721eaa5f6c1810506297a5f0c14f0142181211dc23b03c919566b982af0ca92f465d9858e9737380c5e84b8b971604cc0978b9a97172e2c09a8c4c979f2f3c5b84b97972e2d925edcb7717b604c45f64bd797aa04c45f34bcf97d204c45eb4b97979e04c45f04b87972e04bc5c34c498266312262ac135026631523a5c19b032e1d2a475c03b1f5105de04981351cea23ac0bb5099804e016a84bc1bd037209ec6ee50958166038a849c0b30231420e153814483bf063c0ef5065981a0d5c603505f829a3cb260ac14f18294176011805a9aa3059c6a850598246413e009904ea0af144c4b1504f80360ca281cc01d003640e2825c44f1ff1194e32985f8a08b00ec0d381a32087144425b473381421cca63ecc7f18f940d60c48237036d40c646b88a907fa2382815c3ab060a0d1a2d8c3530b61409e17f8fd68a6b08fc0de44ada04614d4256502395be160a719c0cb088e38ca80ec51b09b940661cb83bc9ff701247d68fcd8366068a7e0c555086610dc1868fd69f0716547c1469d88b6046470f869c942b0a9450a428f8ada0a3a01ac42518b1004617c80350021229e01280b1025e026408c88a700b5367e1d28d9e9f7b0e646cf4f97873e0bec1994f95890605447344f8f817a3bea7c6c15b01c13e261ec83129d93112c7644f83889a1b927b7c2ad1f99381e04c83b9004a381a7b6c3a7066e02bc0ac8f5b8cf2366c07149cf88a6273a7a9cf5f13893cee22980d71f113cb604c816f1cde016a6f7c1131bdd3c7e1a88d489e2b114c6da4f07863a388a55ecf2f206a36ba136cabd04d93bb62bd87890aae0a42735ce6b09793ba62868ed1863a2f8a760c23b1d3b063c0f24e7f89b241324b8c45712e139f62298ffa9c9f164c51347eb82d21faa6fdc0951c9d26a604989a89bc71134813465f8a22197a518c44b1461177602785dc98e7053483f499986c600a402d46a798e60d5c6cd86a7001a000c4cc4d5d8076374a599c44916653366252833e995f032c1304cab9b6e385464fc5a90a5d315e023832697fb102c76849d38a42274a5e4c2331e752ece16382c501192cce2318490891705b4222848a952b3ba429546e38dc62ff2538c043008e04fa520c0eb0519272e15782dc9347029403b47fb89420c6c25b43fb87f61fea4a6d045097d234e62b8cab053a327a458c5570a920a2a453ce1f0bcd224e09f8a4b020d20de26b855a8f231b1c74e8fc68f1315ec27147878ad6084a3bac3c9079a))) (q (q (ReplayFast.packedGroup 6 0xee24a5c93103f60f0c4a581d114c5252e49880550aba094449c83c3053625544a581090ac20cac311813712e602644ae497393ce0a744d8495d8aba094449c83c3053625544a5895d03a22a824aec93100aa04242b0832b0c4604dc4ae829d130925760a783c304a2157449c829b04ca009c4fc80e6929703d413c894a92ab09442ae893905360f0c02a80c9021209e425681c31485252e0e18966928f005403a49398786074454849318786009c12880111296027402d85e51c62251c4a1855d05362554132892d12ba03f449c83b912612576256895292ab157414d826501ea24c44a78938928f252c04e8011128d253e0a680e6929700440f38bcf129d251e0f38ab88d770e6c24084aa8c4700fc06e43c3849a09441e180990122275c75589388787004435d855f0ac2093412883c3143e2aa475581f900922ab419643c38d760cac2b081e70786188c4a589eb128e3b3c096813518a625ca4a5c1f9155a157c2b0893580920cb23cfc39502c62752311c56113ae284c49e8ecf025a04d44b28475808e03721e1c6bb0abe15841018a1300860f0c17f832c87871aec1018a13008607ec50289d7009a0cac2d1855f0ac2150c1268a1b072e24d402d8003004a259406e8137025a26d421b829d064a0f0c196814b141e250417e879f0c46181408c8227084a28b423a8a248f3f285c33d879e926b0e5c2f285ed0c4219ac3568db9144a288c77783c3142e1e7e5178a29098213240dc8a008d77093412881e700521e7c35d8203143e0d8c02d8e6d0bda1a2449a9019143524d61018a1f065619ac3568a25075a0e3c20e842f136a052c2b0805b114e17942f5896500fe18ac01f80dd025a1ccc08c8a23016603dc4c546bb83ce0944126879f00520cac2d185a50ac21aec4a7893d06c607e4556805b0bda19ac356895512ba0ed480c894b072610742178935028a052c4538c531259257635b895c8d770cac0f38011005225e435d8a1e92f300a42b0805b1d9e179c09681351cb2314c4c389788f3f00a44eb89f11d560d8c49c86bb930e43942f943c38abe158400a8a108657157c2ae825304a2004c76d83c3133202d405b832b0536033c13286bb131626d44eb861b0132366c2f5801120ba01d449e46bb8abe15843cf83c31332033c009825313421aec0e88aae93430264048807512711aee128855d06560a6c1328999016a0f0c05686bb06ce42642f28e3101ca1f5e0e889aa8d7709442ae832b053609944cc8103016e02d41e189cd0022269435d909886570f0c195809913c50cae4cc80b50786157c76d8a0b134227541ca80550036004c2ae8561021e2a1c77f832b14fa2b141b187d69343266405a855f1db6282c1e18019049a26840b48a8d0786266405a855f1db6282c4f18099132e02b456285e51c6239e24d0c53d0a8a0a2c0db8ace93330f0c02a855f1db602b42ae8251133205240748107053609944d089651316275c01280e1013227e66cd85eb0022016a4d0c3c3004e26642a2854301d2031c128855d07860154083829b04ca058c0a48a3b015a168c2b08abb0922106c1a489f900b62a644d04ecd9cfe14aa4fcc9990a8a150c07480c70786058c2d285a3208e094c1a489f8933328ec1e1855f1db60064126899901d603f40db8a0b159f070c51a49998abe3b6c1e18a3b13aa2aec1ca801b00262b3c50f8965004a3b341ca855f0aba15841958a1306c61f5c4cc4acf878628ec4ea8abb072a15742b08027159e3bfc008805b0faf17b433587d708353bfe1e18027072a3b361a48a6500b52b3e1e180ad1576094c28789a11d9a17947188e7921ce2b3a766c3c3158b004484c4abb813a02644f84a3b895a0f0c2af8edb1446074456d49278aba3b32255c09d124d0f0e12980130786018c128855f1db61574126850f0a5612ac28e808d01d22aec5628a3b0536282c0e28a34958b004c031852b01d22aec00c85a30a7a15142d28ea3158a42e485b828b01fe439c82388c1159625f477f90b2a16f006475188ff04ea2a2c460d0bf112f15742b08897216e2302562c0e90a7a15142a1810502020a2c0b080c6957705242608349015a2b4c86289ab04ca038430c867b1476136455b8a4987320cda51dc53d0a8a150c858828d02c2243e07f80c68957094412683c3003214f42a281b909564314075828d020a12b456d44ab8956093400c81b904a20f0c29e85450a1e28ec524890f01d60414146490f8a1e094c00983c31476243a524c55d053629fc2648a34947714ac00d88c48957143c295801b095623161d9834689570f0c2af8edb095628ec0828a0a8957094c1e18a3b0026018c2af8379020a29f425588c49477094c00983c3121f018c2af85610f3e0dea451c8a3098e132455d48a39492131451d43c39232243c47a82511382099405688a3016a02dc47688f102a6038430c866b078527062ae829b120d0f0e05083c309122474081890691470944129850f21ce23a447a80a10b46124449086ad090a1a243458e390c5605440568171025e228c4e080bd1cf2265a451c55f1db6157414d826501d60ee44c580cb114527e62af8edb13f2009c56249f9813a157c76d801303ce43a402d85e70bda396433590eb13f226a403a8954a1d70e6c1de50e9930207444b250e78a8a150c6cb816702c6031a872ce6d00b5438e75883bc958b) (ReplayFast.packedGroup 6 0x6042eec1d116c506260c0823d003a0054031818916e2242c19e8b7b126e042c49c8933124d062600a8063069206245b38b7d044e06cc00c84c1074e0cdc2ee89a716b917765b0814d0bba02845ba49a782ca03c23f7c15912f116ce5ae8b61134a02a41188265037213042d9806306921fbc0858f0d06ee2dbc5ba8b7105ee0e6419a894b8cf2366c07347ef815208c41328293020a3ad45bb8b6116ea19747668b708cbb02844a786058b6219ac30c45b384622dac13a8b7b007a2dbc0828b7706ca2db401d8fcf21b202a4149805f1d6a1fbc7ff82b310ad0c0e140855b060603041e583d28a330bec19a4237846e2d9c1188b69047e2df402782190116021c051839d0c0a197428c84fb0b5e16cc5b98b7908f210bc4a5400b84ce392c2ec8e71001606c24d2c14d029e2d741418b6c93432dec0428081010626645728a1d124126660e88b7a932f0e6c535498f83a62dea4c6c39d16e9261e5b58e2d16c5261633e868492fb053c10f867c92f30894725497596ca25ce0e58b7a92df0c0c52b496781460d2c344901892bb1a14356495592ea3ada4a9c3531181250e0c48181041a2dd41cc805316c2250c15282150b4e051c4a982e716d5254e0c48b6700322db4091894b853a2d7a4a1c189030208340548f1d16ea0054031834904622d9c75a8d971fa62de416986ad16da19ac1128be0927306240c0820d16d624a41738a1492630e745be49298312060410680a904623ad444b89630429249e5b18921839e2da248cc0a916d2244e0e78b7a92170ddc483c33f010a018a480c0a3078123d613c8b6a91e30eb485548ed84ea2daa474c3751bd923960e48b7a904f209c34448c196ee04145b5485b953a2d9a413ce47066d1f9607c8b6a8faf274c29747a98f522d141ab8d448f530d2c1a88b528f3f2e1c5c4470f904e0abc3f146778fc20abc41245d185660ae43d445cf8566209a256c85b0fc90f0e42d82b30f420ff4195c2b90f4d07ee40680cb0e1d063600e818d203e0cb2018c097072e438c0334011802200c447a803103f6041425689f483f7278c018c011065615742b0825304a20f0c132829b138200c401c80f300c603740808997069204b4493814d150e028424487330c5a19ac2d883c114fe0e5c79f8a82806309442ae83c304ca0a6c4b781e70062250c00889c1150e07ec4cb80fb095a249a0fdc9a90bf219ac2fa862b026a00ac049855d053615840a6898d0e6611ec493841b06ee0d2453f817d87320ef2018c2510aba0f0c132829b12de00444e082530a1e07ec1018d4f006e293c505817d095a00c449380fb06ee0de44cb8677150e29fc53e804f029a02bc53c80a107320bdc11285d08787004412881e707861f5c2e789c1123223b4050814d0f3e041c4748275135e02bc48588e503f62404622829d072a0e6c47889d502c624823cfc2510022173c3eb88ed123227043cf83c3065614f42a285a504a609342878103051623044898aab0372241c00e8395068d244e0d98ecc918314f42a287d704a200442e789c10f3e040c14588ed12320f0c19585a504a6143c4898399120e2aac0d988c1008a269a460c3c304a200442e789c10a1e169455581b31181241e0a680a10ac207ec3118137120204b447880b30c36176471c82270c5224a40b888ff090a24822e7c79f02020f0c483879f020a1f5c2d2850f126240d47518997141625bc10a8179009e02bc1dc80311a9e18441bb83790b9e29fc17b8a7c92630f0c483879f020a1f5c29e85450b4a094c126850f051619dc00a80370372230646082148cef04142d1806312820de42958a0b11fe2a4433b8a87090a2a3233bc55f0cee29f2483c03b11f91f5e3cf801101f6241a3cfc79f0fad23062b5852a8f3f0f0c008832b0abe1574128829b04f209d43cf8109121626dc460856103f6188c4808137053a23c2460c5a50a1e3aa410a479f81fe1e7c256897c8f3f03fc2ae825107860a6c13a827903ce12b44d288c11536053405783b903f6353c30c8a5d069219ac14e89cd159602843568c450f3e2b6244bc3b3112d23f62af8a08912f39fc26c801d068d0f0e00883c311fa225c2568a42912f041451a43c380220f0c44b8931120f03f44834931802212b448e4897878603ec07c87d7895a2a2a2d8c3990b610f0e1e180110b46079c3eb893111da23944d788e90206247424a89190912247444b892492630f0c3eb80ff020a079c25688c192a626944d7897c8faf00442d1853d0a8a094c12881e7051a27044a18997135e25bc01c810100c62a2c4a08a8709121eea1e1c53d0a8a094410183c30fae151429e855d04a2143c14d82910a56004410188c1076627540b08931038a2492498c0ff21360842460c8f91a9e0ddc2568a228787151410181fb0022168c29e855d04a23de4498829b05220f0c0e288f91a9e04143f589411182288a1e1c92514c626ac5698ab701fe088c0a680a107320f0c4c049318a7a15143ebc28d218a071450543c3815e1762008c94b013224e4128855d05361f5c13b827504ca24c41e1832b002242642f28e31038615844c783b90c36259c4dc81370c45252e49c82510aba0a6c3eb82750786070c4ed47d787861f5c0e889fc8faf24e44a580fd12aa1f5c1e14955878624e44a5810312aa07444c0495581320f0c128855d12720a6c132802713f2)) (q (ReplayFast.packedGroup 6 0xcf42ff8ded16de3f3c86c8361106106c6289817f16ea2d841d88b79090a220c7c9849082ff2dec0df817f16d207240e78b6516c600ec0c0801f05fa0c24822417f843a2d8400580a90d42287478e8b6704662d940bf87e516da01445ae814f04ce2dd40d883151ce225aa319c399029a0d4c8124525875e23b226dc39906961b2a117cb6107320ed45bc8953090a2402013cb6b04ca09e413a8b5d004e2db20dfc01b045e2dc426d8b5f037e0e541d2839f0c662de20dfcb610d4a14945ae81bf015a053452c46338c662dca486c3ad0c6710bc1c944db8a4a2d741178b71037e1a945ba839915250d1e2e0881a846f030c06284da845f0d1c5b2852516ba08bc1338b6d046e2b94319826500162dac486891516d1243611b81c715c918ce11981c716d10d1e11b8ae5045e099400c8ea310b508de1a384c1045e09942928b5d00322d840a68633046e2db2319c633068e002c19e806116f60234119823d16d2241e0e48b648c67006c00989068857021419f423784ce2d940db823716e90d1e00d83470a4a2d740df80ad072a0ec45bc8b7502b60c5452c422f845e0ec45bc852516ba0e540ad8b75062a02b40df85d8845f006c19f842b15ca18cc5b2822f10b7263c5b4422f803208bc118890c8c6710ac30bc97315c910ae30b86190cd60d241ba837716c22dd45bb8489129e10ac5b4822f123624c230bc52516ba216c2928b5d015a0382117c52516ba02b44948235046208cc1178b7d16ca2db45b38b7b098e35843198617131124a62928b5d037e02b4005808d011e2d840a685d8921b26345be84d903711496292890d16d208c44948b64921b1f942d9c98f15c914962d98b6d0a4a2d944728b69121a2daa494c973125123d600581c903962da450e8ae48d4b0c545ba45b3817a2d7c00c81e5053a2d9a292c8f50a49136e26984db0ab5149600c81b6837f26e410c8019036e26e40df8b7d045a16ca142c6a501c106fe4dc8219015a00644c383b3076a0ebc5ba8b7116f22dcc29281bf04ca26841428b5d1f1a1a966ce8f96850b00644dc82190a4a06fc497892d01820a141418b6d1d821a924d0c35712a62b92292c9870a4a13041d78b73076a2de41d98b71137208640568019001607945b3822516da0b5c6c7826513662d724c3c9b904320064005808d03ca2d9c1128b6d1342261a41bc4d1106d26e65b2822316ce086471e49b789f62dca4dac151132d26c62bd81b309bd216e0a68b608d4b08945b3402782b2013c18a80271362179473686211c620384006896b16fa225c5b883990d4a25e4260885a93630c5402d836f16f5009e0ac804f062a0014001802701c22d8c30c8e39152e19ec26086a516e213645be896b873a08b47254913866a391c34486ac88570c5421585b116e110ae1a4842b0d5a2de2215c305069212241fc892f125a0e0c480839d16fa32746d5891308562d8c46284d5030e41124a7c31516e624ce1cb83ba92370ecc00588ed846a2872302c09900b517764768494843b002c10c8221143a2da2005c60515ca002c1a48b7501022dac0828b771bda0d7c5b7418986ee1802005cb75001617745b883971265002e5ba814916c2002c5b6816502c205a45ae8a5b16f2038c48d861880172dd418a821d16c206245b28051029208a40058b5d02ce265c5bc400b83122d940288b75062a0524114800a923719ac356431581422d8210ec4c10bba2dc45ba860515ca2d8448d837506ee2dec5b78b77091217745b8902b16ea06245b280510292021c5b982f907761a24342866d0cfa0c54111821d16c62d9c53a8b68923717745b88089068918160c489748bbb2dd40c48b6500a205242ee8b5d02ca059c5b68b7916c208a4050860515ca0d5c4cb46058bba2d7430280fb123524e61a588fa92372dd42ee8b5d16c2059c5bc848516ee124c1a988428c0b2dd42ee8b5d029206245b2805116c202840b28b6d0452059c5bc8349132d17765ba8b61073202843538ae511822d845ba80a10c0a06245b2894f0bba246a494c7e515c9246e1338b6c91db169c29945dd829205940b08b5d14b6038a2d9c8ed16d906260c48b5d0fca17720c4c1890b661772485c6190cf60cda0c4d03516ce021c0db801d002a06f402780810bba018c5b0834912521364485818916fa2ddc5ba8b6d044e0e74050848912362f82494c087036e005404085dd00c60d245b0903516ce06f4260814916e22dd40508399066e409433c82251b362db4071816114b516ce49480810366099406f8b6116f616cc5b481cf16d62d8c01d88cf034e041424f8b77208a0dd449c492996c2020404385cb037206f45b1826516f6073c5b58b69020a0a4c12b8b77125224e65b8865d16e917765bd8ae5010e07445b18b6b1be209e45ae85dd16c1249e22783f48bbb2b9404c80870bba2df449381d116c637c454b896b04ca13045b8835d12722de40b18b5f0c3618646cd867b0bd6016c00286a516e9249e4938ae48bbb2b942ee892783a62da22eecae50132249c5af816316f20ea42ee8149010e0134497892d03a22d8c5b581811be224e454b827b04e22dc4269855b018a25bc5b78e2f1ccd25ae04384d90b9524e604c83a50d4e2dd2493cae5124e1774572898d01660524043896a8bbb2b94113822116ce2da476b85dc92673cfc5b9418989b206245bd8ae5124f) (ReplayFast.packedGroup 6 0x306c5044c4b980630446068c0717f2087c3194a098076282260dce2906ea2f8a60ac3e71b25304e629847509792f865f08153029a05646254be197c2052c0aa8c1a97c330546094bcf888e032c72a4bc99e020dac7874b89803e06e40db83d114a12e1e1d7904d1b160f4441b4b7d875e0e325bdc3d1018d2de60b08b1496ef11644244b7595be16025b8cb71191612047b542f585ea018a5b9c03921512dc62418f6a96df00f41964b6d876a14ba5b5c13f1b62057a5b4c21b1c95291e5468a471f2d2bfe2888aff0cbe2f4a5b3c54d0aae137a5b2c5070a121e4a24cc19b15d2139c24c4b638b523dd45b0c2010a652d7e2d5894096bb096c4a44b4d9e960982385c56709d6160a384c70b07fa1c22590c29b02152c7e588810896272f2416948a18196228257fcaff096d2c4600d801701b92bfe4ef81a1097d2bf632f8fe095cb18a456cce39145d2b5e6d68474959f031c75c4acb8aae266253fc19b14fd221e2ab825b1fc121ae4438725149e21aa562c5ab0b523f0425e4abb8fee38cc3834225845208946594677825e41b22e8c5d10ced15162a685450aa6156474e49a7817e269a55cc96b086d2ade0618128955b15a42b287d29557034406c801e955303ac6514a3b829628ea453c14b114d2a861d283368c67028431945b1814216c254dc35521c107ce28481f295330e748004a7d803229f253ac55514e9071e0e38a8e951b0e7c76549c1881e2702497c541125d245614b891492730e6449c494f8506253a124ce1b04912a2e048905c94bb143c52e49dd889627720afc15f1bfd2a1e2878e849507143c2744a7f8a0e2b5a53ec013200d29d61e7906294d7167c8464a63816e41020fac50b03e92976152907c94b7113481d4a5784b23e62527c4471eb1230621788c0947b01146e94a3b81264352517c153212917660dd81b904ca08642ec4a2d80860bfc1944a2582c22982413c50d0a3a0cf47b047a9904e1ea41ad8353069a2d0a413c827144a0d9c1af8b4a944b34fc1b68b40904f209c6a04a239c4a3452497c5490aae153c4974a1b847a06f250bc055021128461e285551faa0f6a328c50f12c109a6328826893f315bc6e049f583722a5c25184b893e3095451549eb8a363b9a4a8c46b12a1279e2b98ac31b92313c11f8df080df018403780aa93c70e0c36c838093b70f2479d49cd854e3a1a4e0c0d9063e0fca4dcc55f1c2d123e227848e936f158451e49b389da06bc66949a5876a2a52413c8271aa91b8e0a8814f0dc526864df8c5293330a2c146823d02fd265e2b48ea08ca700bc189865300d1263e0758290931b059c23b49898eea04fa30bcdb70c2d009e1da82410b8205a401382a71c2a0a4c16b4987803a3eb2013c24102d2009a353c3990d4d25d60a6817092e7155c12d825917a6388a4b5c1230252058c218496792be0cfa4a9c4471e1508760fc821c8da71b4c2c7494f82ca08f416647f5855e0ae43fa49439f2a39bc302493f8e66381436d46af9b821abc7fb4931816e0492497c95f0685215e2788856925b0acc3d14929875e362a257c19b095e098a490c46f123705a42e4430d861a0e4248cc91912362bf449084851621248664c81cb1625246e57f81d1038a2c842428b1e923324646328cb1090a32b248cc9191236070c636848519b5246e584848516b524666e88cd6922b10642ba84389227143c83c48bb9176159c45b8907197222d2483c507214919fe1548142895f19fc25748f59a1a338414e8c5e91db113c24a48e58a1e14ca46cc5a905d523060b18ff290b7152c2ac828a904f1ea41b18b4c900f0c741f985551c45182e30580cc8fcb144c7b182dc8d9713c446c46a582d211da350c5570a920a2230bc2a705dd16ce0b0813e8a4b028449f445f83022a5c0d28feb1cc90c56021908a837f026435340278b820b4a005c00b15ca25d40df8b69004e002c5728e9713322d8a17ac083036d009e17a8b6500162b945ba802710b50c2e0c0896e804f002c0138ae48613121422f42f58016185a133c3fd100d08be1a48600837f002c2d941b1a06a3a5c10a417f9bba06e2005c00b02fe2df413381bf03622da411a851d011906c65ba81bf04ce13040d88b7102fe2df45bd800b07320d54184823f011a0ebc1178b730d120bec7ad41bf84ce13040d88b7102fe2df45bd81bf125e24b404180a916d22dd41cc8355062a2d9426b81cf16c62dac01d8df1030209c400f883712de0bd41858b6f066a2dcc7238966862b14945bd426796f6099c5b283150a4b020c04288f4862b06c45b88b7b04ce2d94264817f16fa2d84005830916d208d42928b75011a2dcc1cc8355076a0bec4898b78861323945b2426783622dc40bf8b7d16c2002c11f8535153a41342e589a516ce00545b18919011a018c1a4894316c205fc5be8b75076a2de42428315072a06c45b880530782265c345821b0c562da40ba82d91fd906c6133817f16fa06c41d980610689099e5bd817f16fa246c5b484d9120d087601d8ee4836305fc5be891b16d20ecc5bd800b011a08fc483417f96f606fc0bf84c1098e13145b28b71153a2d9c0d88b630076060400f8305136d06c648c8b7b02fe13042628b71098e2d9454e8b67001626dc1d58f1d124105fe5ba88c102fe2dc45bd8355062a0e9c5b088270b6105fe5bd817f010a2dd47b28b690362))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5be524859d14d63bda0acc03b030232c41ba80bd036a282425a8319072637ac5e9857b04ca1304051806106f20d240ac828b021623fc6708e350c2624ec0b783bd0d12391c71c851901ce26720b7c9ef133e2b0432e8ab082b306045048bd3140e05646588915063a0184051803b06ea02f418c8deb034602b425a851304ca13041a481950356015407f8e2d05262dec2b582130486147428d8f1d02d6115c0b787251b8e16ec57d82b3102d05be5f08b8d154e0e641028acd02de0acc0fd8afb0dd218dc0ea4205921603820b7cacd1142045455f4159830200ec0d180e584021b82018c0a300622f2a05ec1811c52069a051c181007632b40d380eb17a500c6064803101ca02f401d8c171866028c4d181fd043102f65f680bc81cb0dd41a4818100762a5c74b823108be081415a84c1034e38a40f3831917a60e4c0758c3b186e2e041cf85190cea39644d48c1c80fb01f401d818106ea00c41a480af01ca3a5c118845f040a09940d38e2906320e4c5f08c83050a321a072c03106f20dd401d8c5113e6320c63d8b9f18e2025410f829d152631bc1cf9035177a321a03ec03b06ea00c4260834917c2082c55a821d02b2092c03e816f01ca31cc5db8cef0c22091c7f2424b815e0d240c08e970462117c1028265034e079c18c8e29135e0e4c5dd8285177d0876018803b0146305c619821d04330a74612420b80c2082c15a853282b32f843148e3920fd01f603e809f19e2242c63940e5815e00c45f084c106ea0d2416d8cf104960ee4157828519e9028e0c08c1718522e0460e814b01460b6c61980bd9c5a30ba018c3490062039405e8bcb06ea301413d897b007623f40c083371d2e06dc6f98bf7043208fc6008c0f02b20e9c812809f17d50cde0d384b3149109ee0c08ed920d241341328c01181e056426283a71216039a072c1810076069c5e980c3018a12cc07280bd06f223f40c089f30216156c13d8cac81cb1bd405e8379007632c407282ad11fa06040d3810b096612d44438bd304f603142ad85951f4a026a072ccb104ca02f4072833703ce30cc67789af04062eda072ccb104ca02f41ba8349048603941dc8337186634a469680af029a0a12072c0e51a6e0cde7168f0c81cb090c1ba8181044228247148bd320d202b4072424b985233c467e861918e503966198cef1a5234dc0a6809f074e296205ec181007602f2018c0e50062092c61f40bd817a317a125c0f91a41028e097802b049626f2018c03b0302069c75484b5063219ec11f8df10302413426880310bb20dd40728337007623f44438bd301462fb4060809b1eed028e18c904d09a2130411f839900a60d244d68c3d1856309c5c48a490a32028c10d8c191c8e392c0a48c4302aa0ed423c85c1186919ee01885308bb306041dc85d9036e022c7dd45d985fe060460d8bdc87730bfc01d8181211623f411f8df11bf237ac5c34031830200ec54b8e970462117c0d38c1b040a0c64018839399320e4a018c03b07723a5c2ec8181034e117c0f38a971836134410188fd069227fc5f78ba3191229240158c5500610ee674b85d9007606040d3831908be079c54b8c1b0982080c1a4837506f2039419b83990142147428d838d077216c41e086ad188235bc23d80ed08ed0ee61a486890d0e391c72c8519181626a45e04337987203e468b40e58bb20dd41a481810772039481a8e97036e37cc76c823f190a1304027867b07322b5419b8e47180e2fd45fc87ef1805301e85e8c8095ab0e64485467b981a34d47b68d6c8c330e9c48540e58bb20dd41a4803b11fa060413280e5181a356456a90c7034e186418c84b50cf63e5c6b1908b110e2e1c7148bdd9dea06e2072c26506ea0d240c0803b17ba3ab454e81b920d2413404581a706322f4c1c680ad01ca357c6798ce31a560e740518159188903960728399009e186471c867b1f2e339467b8d2f0fdf028c3f74bdd8692130460383991216306c26882650bb200ec47e81810c36069c863898314922f72603c3b906ea32121c9c3af0726221c5c44a4986322f4c0628f7687733aa41a4837506f23184669826501be17640c0803b1896172c2608c1b034e042c18c8e2d0a3a0e341dc8c110cba301a1dcc0a1029a02bc1dc8d9d149132661d78f22949329246718d2b1aa60e5c6224c1b8af617641bc8375007638a460d84dd0b4e155425283f10659312e1ba837918c2334c13280a1029a037c2ec803b0116086411f823d0462380c6518c4b177a32640578d671ab6339c69d839f1889334e050814d009e060481a8e97036e37cc0418219047e328c64c8d5b19ce34ec1cc82db0c7e079c0f5897f17893266050814d009e12243198d2b1abe0b6c1ce8e111c8931860a685d906ea06046068d59015e318474b81b719f6086411f809f14b20e9c6b64c6186920dd46ac83790bb2303463986190cf63e5c6b18ad501be00ec5dec1812116096c47e81a7021612cc13d855b07a23e922ecc5d901fe34822ecccff016e02b464c8cd3029a32c4132837906ea0d240708e390c5217646ad8c6109121ccc51d812d177a02944b445d9815a053413280e10c3219ec050818107321764260833699ff060401d8c5e9947328c6794ce1817629440d34cd381e603fc6184cb1830232b674b81b7047e14c2651ccfb0c6633fa64cc0ff18f1317e5e981a69837) (ReplayFast.packedGroup 6 0x258418180a30b9206d410a88378a621ee604090d68607028c4b0893b060605a43dc851b04291ee6051830302d20ab44b0893b0af6137c4b18531048608cc10a808d1ffe029c28285a712822964238870d028b3d5c2cc86650c960b7457481448e1b12940a38a7d01aa3ae2181c9611276028c2e4813b0a2608540b390b104b63b4c19d8deb00be0c0c19bca5914910c0e20a8e77201e11d4084421588ee11e420a8d72827724ec5b3898d1f262502051c96101461ee46488a070b0a1b4433282ad14e2090c09d8a92828b0cdc386413b8b0a1b443328ebf1025028e64889610f72264405180f5954227ea051c0f51d5204ec0da89610af6378c05180850a3a0cf44b1853109ba3fb475a8eb900be01c41be80490429028e09d8145089a378c07a896103661ee4648857b123a0a744b185311e4a028a0a2c0ed1485028e0a2814701aa3ae405184dc827703d44b089910f723244503857b0606239454d89d5027603b441b8ab702d520de076857b15360e3c04d81b302d6239412980110252004c76d80c500ea20dc4b18a829537147419e83b7061a137209dcc9112c2281c3dc899106060aa407a81b311ca00440da838f00de026c076816b02362ac47bc8977153604ec0d38a8295630aa447280111ef225dc41b813b07a63c6454143b78a3a0cf41db406f811a27540374aa1940e161436886651eae204c52485131e023afc2828f54948704740b547b99322296207ac9611922264407a8a5914e2416c1568a0714b216143688665048608cc75a8a931e9e35ea07ac9610af603d402f8a43031f1ee414440f592c215ec07a8ed320d60e0207acc9112c2264452c80f5123a2d9a07ac18f12c232444c88a590af60a24148906b01ea03ac1c1891d09be258c2aa8eb900862dac79f8993070929c6298891d8a2629220c7c9611276264452c818f0a3e2474030805f011a03b48588a439da60cec6f5491d92c2264452c818f1922281c538891d1da62a841298302923b15ec8358ab11486072c48e4a7194b229c2558c57b20d60e042fd833b0af60a4426780eb07a52a864b0833b1276264452c818f0a3e3244503808d01da42c412c8deb14e2095c54dca0714b21614363864302d62adc15480711e8e2a0a538c8e50607218c7a9418f927615ec6f484df16ce14c414e8555094e1a84148906b01f203d407580ed02be0e0c75c896f13aa29c4021818f154a0c0a456c4f111592a4e16e89fe94d7225457d4a598afa36a42788f40949f010409f498d8af617244c68290949327ec40982b31af529062d085328b3b167419d84cf0182092a504c8972161281e2b289fa902713c440949ff89e220924fdc4f1119113be7c384ef105d27ce17e8faa933f129c4cf49ef88ee058c21b49e99bda04224d6caab0211267e2aa84a515560fc24cec85709ea1eca4c4c4e109be0ec466c496189ea258242bc4f510ad25ee0088e0c80fb058403e45dd85ba090c2ee496189e220c24a5ca3d07e924ee28e833d09c1245605b81289217307c1da8ee68b77035c2dd48a984b62902331c25f0cc63afa39cc8a9149e1ce2421c64d1a711fd62d3852c8f67210422c88428f3b0ae46bb8e611b9e115c15081131d91078e0f187f50f39078e15782b30f65063e0c781e291fb158478a48e18af2307c149895108da36dc850485389d6214a417c711088a20ba469c23b04251b4e21686d30b1d2286234858e8da7277484845b38da616cc2c7485988a63fe242ac46905de205e12a8db713a6402a405c0a700f11fbe2878ffe8f0f142c0ce8bce8efb118c62e477785862732392c29917411bd641e900d10a91bc62088dba8cf70324720467596062cd42428b308cbb0cbc03b4637889627ea30ccb1918ca2c240e18c6c8c2302cc308461387320cca308c41d0231176628889608b77103c4c489ce880f113c203456b8ad6238427988588ad713b427388548a8b15ac5ab8f1f1ab108e611c85448ad7393454d8b508a3315242a5840d13d112d620788068857158481983e714790f3e251818109710ee6321825f0d82065424b901e874f1ddc3be41bf9a4e345c1d28d1718f2348461881bf166d0e4e0b48ac9059d0d3e01c8062866f38cc4054285850a2b8a181c6f111a50bd617a813302622faa17ac00b025e2e7a15ac5a7028d0a762d0852a850b2e4c09a812f170509ee6458bc3135e3032125c449089e0f4a11bcbb5026a31e20accc8f091235aa05ec2fd06ea10aa018c03b030200c40318083010a172c05e8eaf02b108761a790dc8433352c6ad834b1ad102f601d81810062018c04185cb017a17fc0d38159096a068c6a78b630f0d082e140816f060502f601d803100c6020c2e58181017a0bd2102c15b12962a82018c1810062413401d81a71d5a068c288852c80d70e5c1dd8eb100d5028e19e80a283f72aac1f9416f8b2a156c1e883cf003d00c6018818102b300ec0d3849f2089028e19d9075067608dc00f407d8aaa2b3a036c06d0d0d00c60c080311d5a41342984031830200ec50484b5034641840c08a0917a602b401d8cb106ea02f40da84b506320e4c26882650982028c1a488fd02b2081407f8e2d02de00c45f0807d03f508160ac8181141200ec6588375017a0c64268857b01460de447e8a8916e6042a0fdcc0518120e7c1024159807606046588375017a282426888fd02b2)) (q (ReplayFast.packedGroup 6 0x6ce075828d006217ec819810c80f701e40a280c500de3ba47ba81950a1a2f8c18c8321061e209c24f857b12e601ec0d189a1079e26c46e485130a3e0dd408480ed011a044413b80ab20ea090c52883c5036615fc1d3820510d607dc0da42059f860ff47e341f79eae16642eb86650c7a192c37382e103ee16d4241872d026a098a0dac2670e1214245e7880883673d5c43589e11e021b1c7418fc6818b14345f18321104e3dd44b9829313e238741bf81a3058203b41e790b080df051403c8ee91eea14345f18321104e127c2bd84c112e60d242af826507f20de41b98dc91c5206cc0da851317a605bc0d180eb08de08145289033078a03141c4806f02d609d4786438990c60c3c43589e11af21b1c7418894840b0e242e682050bf91ee628687899c4623cc25c46b58a1a155c35a47758ff612dc2aa84a303f50a2e2ab828a828b051439bc4f509d620ca386c4bf09720c8c4ef41858aae061203ec28903724134127807c8dd714341e7904d1392068a35ac4a30522413454b852c851715241054185830a12e2105c28d04160a2a2eec4a3155516ee118909684170f3c83441458afa01e408f850d1cca3dd4024849f0af6082c3fd8fad1bd606cc0a2801f07962aac77b89488417012424f857b0abe3f1419389ed083620e417e8dc9006217ec52886b5041609c408644ef8886219a26ec48b1ede372a269c4490b59129e33285dc87eb13ac818433b89d6208a19bc9410b7626441da8f9280f301e4181c4f106050c3676483ad080d0c0e275888885d713c47c3428389d6235a10ac2a7089a0474252414389e213d4429407d91b214b203cc07d13d60a4c2bd891302860b0403c85bb010a147429585a705d612444a084571312118442b8283042a2f948488013016e3c22175c07d02860a4c16085bb0a3a14ac2d3808500f2244c2be830305d62f9419b8f3f0762106c186828302be29d42184337810a1384141841b061b042c08780d500c50bae03e814300f20a4c16085bb0a3a14ac28289eb05d50c0e03e814305260b042dd851d0a56169c2828963010a01e448989eb0af60cf426e830305d61c344bf89a306f90c0e2378a9a85d73d5c06cca5901b1050e03e89eb05260bac4e6825500f2050c17685a90b562d7c248885708ae365c2328215922615f47af8303067501e68258078828701e403e8a5913d6244c4e68f5f1eae036678089fa80f301f44f58913052601e40408089058203b44e682ed061a0a1c42d88b10b3e16ac26c814301b20cdc42b8063021e0fe410a4337881e0cda0a1c10702160fd42078dec80f3158403e89eb052615ec27785bb0a3a3b144b185310a56169c253807901b2034475c84df1362137413e895f155501e62d385050b7601e415a81431a9e298c52280430c6e424203cc085122601e437583c90c6e134c82783ad15711bae4898857034a049c4ce8737067610f4222871a8b7736dc37082f289df01f414982eb1b6e14744b182ec89a718dc82c8ec8894f103c19e899f09b90bae37082ea894b245c84144078792112c1fbcab9016e10da1dbc2550a650dfe6db90b501190cee2eb85e30dce0ab457d905705d90c364b18cab05820bb2181cb911b5109260408fd8842b3d7c2778f0082771724203846e814715842ca83c90ab501f60518961027601f40b4830302d2103c2bd8de9061a14c42dd84d31ffe13742d3899e80fb04ec4b080a3081e085403e81b3112e0a0c13a837b062e2aac085407d92c2028c09d82150a3e1474207824906fe0e043c48ed31d72018407580d100fa0232124c961014604ec207856106760edc04081611d9236ac1fb8375207a2aac06b83e712d2295c71f824887ef2584051813b042a32441db80ed0676144c50382ad081e15ec1c1805f1bd60a3407f83f70b4e14cc12189fb0b6e1bac33282dd10250ede4b080a30276085428f83b6842b103c10a8837081e08541dbcc9105a50c3620782150a6237a42b0857b1276137c50e8555094e12941c189c1155226b210ac57b036a08cc26f87f5133d04ee4b080a3081e1724186813b0a3a08540b383b7080e3bb41bf846f036613441e58595066d04ee2e4813b036a14c43dc85bb836a2472186c9610146103c186851d0b7603b41db8f3d06f63bb418b8e03036613440a245bb92c2028c186851d1322147c289840f0ac20234030838107060cec44b83b7063e380c55487e907ca1dd42dd8a4912ee275415545bb8b763fd405386e08e6f430c14284f10e6d29262e4886f14922c04244848318fe33e4409437f881e017c18f837e876f0cec44b90b10ab227046f5430d92c2028c53881b5106e29c40da8de9081e15ec29884d309ba0e044cf8a1d08960c341db44d3836606d419d833d09a62aac4ea8f25143a05140d2831f009529c62bd84df16ce155414889c101d63ae2216c9d511c90cde2b0837b1e7a0c5c7bb41458ac20f2c7bb40a38146258419b8169028a0c0e28d851d042905164b08303036a028c19b816904fa0ab42bd8de912c614c414e824314e23ffc28285a70a1e3ad44a08fed014e296423881450b4e428c386842d0ab529c60b4891d8a6208540428a42866f0c0c0d980a312c2172448e85130a3a225c10a833701022d7c20a8e77092a0dec1c085a7137600c42998a831c19247618181b50146247404280890a62290e75a8d96923b) (ReplayFast.packedGroup 6 0x1ee4277cf75155a0654277477b8b2615dc7ff851b0b920b1c2d085311b6e0cf449d8dbd21591dbe3bd876e8fa714c474b84e08f9f020c040808505ae185a3dccf5f14b21caa3c6c6fb088a1eea223c4f11b52111c38f477587fa1f723b8c03109e217423b7c4f10f191b7612f864b1ed208142cc466189ea19847748f75032a1b74018875d1eae10ec6d38f688ebb1ed422386fa8dbb1da47d385090db91986330875d09e21dba3aec43b09e21d743b884951f0d1dc61fc90531ae91d7601887bc8cc33d7c33087688e5727142b4872a8e6f00c427887bc8e5700c43a58ae08e1b13c43f047098ad21f3a23ec7bf0ee211f4400427d8b0a09f436346eb888e032c56346b59c9e047a32dc407140516d6284875c8b3b2f346ec8b4106c22d2a2bfca3f16620d7468a44f7a0720c9a27ac4f51055121e7b487d288fb076c5ed428b88fa121c5cd407982060bb2018c03100f21434170859c85130aa44dc4279918a239c2e141f7953a07da0c7c57905260a22060c49f1b920bf47d6407d84f20422018c03100f214342958521197215e42c9855f00fa065414584b30b3a25cc18c855b01820b2c21689bf07a62ccc169810d15c103062af85930af212cc4b9855b0a1a14ac29082c9197213dc060830b031e41ac4f144f78b960a42145c07d006201e4286852b0a420b2465c85790b26157c71185571fde167414582cb0a6628741be428b8a1a388c251843505161ad407c84f680fb00c403c857919720b2480f850d094610d47e5859d17a63f4c2da852b0b8214cc165808d015210b41568321132201e428680311fa632e44f185570aaa0b4c03e810301d6031c089857e8c7b0b242bc89f10586307c04685fb82ce0a422dac557131d1676018807919721cda2bfc10d0b32196c15042c98592148c6c444f78aae1524835838285c7020c4dd41f7837208c4107406f85c616b2018c1f700f201bc018850d0a56117c19bc3b5132107de03c850d00de00c40fb8aff0a5625cc5f1857b1eea209c1c4842d01de264420a8169050328241c041f780f2143403780310a563b8429989730502095c7f680a9207e14345f1857b1eea0c8418c89bf034642241e781f71b9229441b9824b09290a0603c806f00620a0422f808905260cda22fc50d15290b0622484f6850327c4286852b0a6625cc2af8be30af63dd4413837f06320b0483a845f1b9242c4144859d125500c603780790a1a00c422787fb05460a0432f83cb15562ff227bc46509210a8e009832305461c32140c07900620a0439b42a38ff6157c25b85550a9e15244a542818a1a1fec2bd8e651eea127c7fd427d8bae04362848768806301bc03c82a30afa047c39b80790a1a27b4732849f1b5a2b5c3dc8a0d145601e473282fd1c5214747ba857b1b9200c42af825304022754086827d11fe3a64529410d8af6372404d8a51137209c4140844902520434246816a854701e48428736828b3fb454a407b81a64272037c07b028a01e403780cf863a3eca037c0cf032a01bc7c582a289df27148248fb885a70b4c27584ee87b713ac46e42a3818a0a1a067c079028a01bc03d850d09ee0f6c25c84a30a9215544b980eb019e031c08d8a95011606e415144f78a1a12fc25c8321052601f221ac1b9209a3e7220fcd5d17a60df21edc50d097e1fb45e9407b828a01e4286807b05c30c74207877480f701bc03d80c5818a0ff4169c4eb117d01ee037807b1f16065414342bf85ba2aea145c4a303721a8203dc28b0112022c03c814500f601bc4b9850d097e12e43f683210a92277c0dc80eb05470b4c148428795be1612105c4eb11490316275889a80f701bc0a28079052601ec18e807900de0514149807b0642143403e901f032a38747ab80c5040a2b820dac0091509031603c81451eae01bc149807b0642143403e901f0dd638744df8287024606541878f8b13e206d42a5828b0a56365c1d78385018a3f1c4e240c584160312143c293058203b4143428b80f214340378a9484170f1c4a9872a836b01bc0a28079052601ec190850d00fa407c3758e1d03460c3c4b98f8b13e2157c1058289055a0afc49b8a2b0a560ebc0da81871c7e002407d8ac0836b143429585131eae0f146bd80c5036713ac45740c593ca0f6a03ec28b01d6277a03dce1d13e225cc286855f096e3f2c2aa854f0a92128c14588eb00fa0afc49b852b07660df2037c14500f23ba424f850d17c615ec7ba8389032a01bc062807b036a2f4c57e89b10a2606cc2bf820504ce13347048ae083ef38fc51541b380f205142868be30af63dd41c489730bf606cc52841b5819e41520d9c3c5028a01e42868be306320c841878827093e3dd47748973034626fc1e789b107a6144c28f844d071a06cc4c68435022606d47048fb90c3e227a0dac9e11af61b1c32b82b305461d420d9c6a51e6610d203dc079028a01bc2868be30af63dd41c48321104e127c4b9855f00f606cc57e865f02de06d42378d8b03ee0b821c4c37500623722170c079093e143482a8afc84cf099c40841f799c203fc05b85fd083e11cc24188b2836b03ac2bd828d0062043428b8ce0836701e40a288270a1a2f8c4b9857b0abe127c190807b0cbe05bc6c58ee908de2bf40758f5700de3dd418c81b3036a0f141c4886b13c21b1c3488a11112a3c0427b8d64836b3ddc77b890f0bf5))) (q (q (ReplayFast.packedGroup 6 0x143c27a8ed10ee215f414d8ca5006201e448987ef059e15f414d806d0a1e13d476887710a62094c0748267018903d618f840f00be0e0a06cc5590a9a361c5b340c5838a32ea036c0d9025a01e428781e709ea0d24018857d12260a6c15f83a70abe2bfc32f801b037629f41c8820b011602241ca8fd305aa026c19780f5018a3aac0da8d07175e025c03683bc818b00c4045808905aa3f2c0628031036a342465d8ca506f2070c595420b81b213d403c83a715fe244c287837f085a14cc770820b02360aa4727865f203e0596541813d02c90e9e15f830286ff0f6c15fc0791226036427a82bf15fe209c7ba80f5049a082c4ea42bf81b20afc1fc901b14b10afe03c80f504860a8c28987ef12261dc46bd837f0bbe27fa0c0d035036e060410742a39ef201e2133c53100f209343f78913006240d40db801d071a1dc41678d051a1e13ec66e41658aaa155c2a480c702ce05942c7420b9d56389a06cc07901b20204042842c81b300c406c808900f2143c27a80e904160fe40628d970925082e018807909ea036407a824301d200c403c850f09ea3f4c69989130b0a1b44332808b037a022416a834904160a8c4e58aba841715f4018829b04ce35ec7898c751976341c0508051045626d207ac8e500f103a6045850f0a3a24ec2988963036e251c0d840d980f213d407a83a701b2111c1fa84f500f22bfc00d838d05a60f0c03c850f09ea2bfc0748533006201e42878fff036603142c286d10cca1b3c34986c70d2215f414d824304023f2c80f854904160ab415f420b861e218c06284f50b1e115c78680c907c2082c3fb848b0e2d111e5d98a1481b301e407a83a709ea03641fac4691321036603c850f1ffe036207ac0f507b701e42878a9484cf00c40dac4eb067503d627a807901ea0f6c57f801b0cbe157c0188aad0a1e15f47328f7505360e34187819504ce239429584151322275475181f90a26115c0b386c3092a11940da8f0d087603244b683f51e72324c22343f595f635e4373869107ea111e65d8c2d19ba31d46838d03044618ca1fac2b3101e1e82133c0f509ea01e457f801300ea00c41ed8f75032a0fd41218267090e3dec44f43f587ea147c29843f58a1e06445b1821284cf0fd4331826687eb2ab414343db95fe004c32f850f054a09444e4807511a503d603c850f09ea00c42be83db053603d4472852b082a42e44c889d502ce3614590810f1622017c5b780dd12da0dea07ac3db14b203d21edc91300f10f0e57f8e4f00360e341698454874f143c4ea87d681b313ac06c433b8b9e1c3a06cc0d909e21ce215ac84708e109f624e8658828f11b44ee407989ea01e41d380cf8a1a0b8203cc4f5019e09f40a3850d056a3f4c03c83db082a278a15ac4f5019e0ad413ec079006209f406284eb08f90b4e1e8846d02420e12141cb97170a2e54623427d828e0a0c067859305ae10ec01880790366031413e428380f203147ab8031036609f20a3c4f5050639dc03c8147006201e40d98f5f05a62712175cf4111310a0e14182eb00f213d406782b506763d7c20a83c30e6d0f6e2998ee11c1a28721e1c2af094e166215ac94116be169c4c8852b0b822152141c0791ebe036414181470e550a0e27887288367159c38440cf80f20ad41d3850d078613d415a83a7019e0a0c7dc8e0900f200c40d98e48854700c427587e280f7114c783831d0546155403d89de85070e9c15a850d00f20a0c1e1c52b152a0ed462e428b916e116445f4283851601e41698282874f01e4181439390ca2202175c57d088d0ad627a8079056a25042d38991134a14aa15ac2b500f213d417583f907260c0a19dc4f106750e4e783831d100e128c3518fca85d70bac27a82b5063a3f2c78384a3006201e46998393087609f21c9c50d0546068a175c07905d600c4699827c85bf22bc1fe88dc856b0a2c15a42cd8fb20ff43e342b5806201e46998f5704f90a2e03c80c48507043478041b387b60ff40d9414789e215f41fa40d989e20a0a03cc4f5006201e43bd839280f313d43308e7709ea01e40a38ee901b200c41678f5f0afa06943b8829b194a430c4fd8771056a1cdc1458812856b16642f1866509060b7c40940d989ea01e433080310f9e03620a3c4f500f23ba44fd87370ad2161436386570d8a1e7462481db0edd036615384531f66035c4bf814680f300c403c8c910b9205a428d84f50ef60b3203cc661006201e42868f75032a0364295901b07f20ad424340d980f23dd40ca866101b210ec018857d1c12218c0c685951ed20e9c16b83c309ca099a16bc50d0abe36d203cc66109ea39dc52c8078856b144c6bc845718b901e627a86611cee01e20c6c7bb08861ed203cc0d9031a01e43b88d7b13c21b4433287e5102506363658443115901e601886610f9e03644318215054e10ec27a81a509be022c28e833d12760b5c29585311d4600540c68a4506f601e415a44df811a1b5c23b851f1e7e10c42a5855509de137a36bc08d0a3e1384277c23d0c2d036633084f51cee03621bfc0310e1903661bf803101b20e4e28d85c907260b3616682330a610366277820501b23dd40ca8ae089df00c42778f5f0e550dfe01884f50ef61ee42868f750cc21f3c413837f0a56144c10a81950fc21b5c44f86dd0ee91b5e10286d71aee29ac1fe86dd0f951f8601884f50ef6) (ReplayFast.packedGroup 6 0x28ac128821484170bb42d4901f04161a8210ac0f5052608543f683d6842b03d451582150032143425f829304aa202c6f68f8b0b021b1c69283eb0c8619dc7d386ee842b08547e543d785863b9c82683d6842b08547e28a2b04aa093c6f681b9161d0f5e350901e854b0a4c15243918b3e157c25d831f0aaa155c07b899885e72db423b42cd85260bc2152c2a505e5085614980f58afa03d410a8301054e0cda135c54b07b508561808913042a3dd4135818d00323f24166421586020e443f68214872303d41808391054e15f419b43919eea14341ff826b10c615a400c8583059a39043638fc7040a1a44330830f07ae0e421ffc0f5089a0c042ca82d684d703d413582a706010cde22980c50d6909ae286855f1d76408207ac30101ea0cdc52e40f59eea09ac07a8fbf00321a9c3b3433793e226ec7e540f58a6e0ffc135869d06021ebc19b80f48a6f09ac34e875d003214dc06586fa8a6f14dc5a643379eea1434299901f13e23b842958549066e149c5d9867a8d3b3dd43f681bb060200642b485830d8e190c72080cb1f4e1bbc1288a5d04222c2a33dc8a1102d09ae062869d06020a94825801914ba09446a786a305de0ab46b883f90ad2160c362864d04d6037c33d81088d470c0434e8251054a0bbc3db82ad0032161c362864d1eea34e40d788728d3b412c00c8f750d5e1b0435186a70ace15a43c6869c8d831abc36080190b0e1b1c36990cd0ddd1b4e825876c8d83006482985868d5f3dd482586af0d821d7c82584011f851b0636086cb880216d2360c8831f4e375c38546af8032161c36386431f4e1da2353cab31f4d1a8e3b68401105e265c3a1469d932e1f6420087b0888311042eb46778f3e264c08342e385c60792330c5091f8e3a943b546598a1a128c21a87488c9f16d41ff8fc68a17142c3a240ef8af203ba319c47d06fa20aa2f8c06113c5177e4ef816e8327156c0c983ca81df0b2c07782908b9f02241c645b79b46095c3eb450f842211f2221c4430ecd085e2878216859b3a7c1668ea08b3b1f442b788ca8a8b03c4236838489eb13d437a443f8b52277c25e400b97162f5c00541a99afe06a42e24127824e05840b1858e8657219c21f887a859b159c2b482cc85671514159832a8b17419457b457f950214aa2b6c1db0f2515ae0458f348acb165464b454590420abc3ee452586b2324a134c56d0b6e09a43744359857224b210ecd5706de38645a7421984320d642928d4906a6350a10cc219043a35141aa8d408a4b0d7c1a68d588a3b2cfc69a83571a5513ee868820e89eb13d44558311111513d6188886889df10cc1c285a71e91134e2ca84d288831104222c44510f113ae698843285170a2c46644df8daa1a7a26cc595107d0a161428ae689a3322c1ab8c8486e31364268837106ca0dac5a14351971a2b9c1a88b8b0016137c0988bd489bf2f9c1a88be889b3134426c836706be2d5a26ccb4906da3522268c4d109b20d841b18b5889b32d4c1b48d6889af143425184bc850b0a140e18282898f135c58d44c5898a131c2648d18898b32fc2628cca89af32fc1ab8cc289a3352c6a2836f168913067518a5f05dd129e19287a88917006469244878f6621045bb885082eb02640ba447d8b3a1512223c5f10b160d2c2e6442d8afe10b2203ca23080e2e74598442d966e34841ab8d1688471f545408f66880f34441a58b2c87fb022c72f43f58c9e27e21efc595089a26e206dc32301b618da1e1c3c310d90f6e1e686d28787110438c43bd88821c7216fc5670aca0b7a130c4230cee0982180c3010f6d0e461c886c0874f14e41ef4391892e12f21bfcd4f16350cf673b811e842f275410b808c86732bfc35a431f8b5616a4735430d880222fa180c7f90ad200642c186c50c9a1b1c32182af06010c260d7881486070f248338ec8860315a412f8f81038234e2069c0db01a6277a170c5090e9d01e603c871a8287050c2b541b5873606d216ac0990d4d0afe0b0812685470c0460a427f803629f2136c27f134d099e2b786ae8447013c4c2415782ae1a7210ac2a5150d082e11889f483f3027c4be41cf82a214920dac151061106c639683fd0e4d06ae203838d011228cc186418b8032218c74f418190920ffc44f413b8102085207ac7cb07fa1f12074cb910e3211044304079887a1c72036cef90e41006603c84f500da143c17080190605031618e8fca803301e4489806d0a1e13d476887ef0ac200c42be829b00320aa422982a30a3e1dc41678a7b12ee03a200cc079122615f4018829b00da143c27a8ed10fde0d243b882cf1a0e0064062851d0a3e03a41008eab03f23a5c4ea909f175e337465d8149071e025c028822313363412074c50f0dc233a40c081c9197503166838913069214c43e98d0f049a094c75581f91d2e0cf41ce808d175e337465d8149012e089c028895a803300c403c89130fde0b3c036850f09ea3b443b8857d05363294062803100f2244c3f782cf00da143c27a8ed10ee215f414d8ca501ea1b841038baf005a341c04b8aad01d2147c28e84c103ce0d240d581b709b2134426b8019003a062c68180a3071a04a409d8d0518b6342c03583390e6e120413640f5806201e448987ef059e01b428784f51da21dc42be829b194a06d412980f500ea06c406241b5839e33a2074c03100f2244c3f782cf00da)) (q (ReplayFast.packedGroup 6 0x136211fc49f0ae63eb46f8808b047e0cfc56145698a1219ca29bc2470a3114be363819514dd14660cb81dd83e607747d3450b8fe6213442e8715022a398a27fcf8b2045067e0d0819f003d13462688b0881ab15242ab80d5116106c60d8873089f30ae43a644eb8a1a14ac64e83af1f76388a26ec2850e61132e2868f2b071a3f5c1d785c6897b066c0cb8754894b0e245f144798092010c274444583ee0c02221cd950a5511061cb86b0887f0d2c0be43a59c6218841d28ced1cf11086014805b2176026463543fb9fb6061a1f3c95f04f10f7e1b7835516710f6e6678b3d039634f21e5cae705ea0d5c5c643c38faa2a042e143bd9566098a1c8c44d09d50cde65f83a5198d0cae78684b685eb0bd462882f5156a2f6213dc27b187d0c7e2aa8f1107950c367068fed08f109f6447827d0ee50c0e2bd8e651eea03040248fcc843b087459742e18ace22fa16fc92f1bce12da0bfc1b91fb605fa150c19b0d5109864858471183d0596221876c80f301e40b2844484b70c344224217810e022429342058a8e3c5a0fdc01d1e3107de254891303cb069406941df9a56132c66841938cce37f20c7c04b120e21c20c5c44b060506062c988fc81df096c0774165887a0ef208ec5191bb5046e73d81de821b02844da40f58a42185a076c2c3031d03ae22b8b7081b7096444340d58b760a42069c0191226034c06d819b01a9034e06d90a515d2034c28540db809621c206ac2931951034e2b48ab281474014356407d8b2e0e4a02ec2a907bd012e7ba807d00ba012c07a87ed0146407c57f82a90a220b247278fd3042e046c0b240a380fa012c02e8aff0fda407c288818101ea15242ab8555055207dc075861505223b1c0fd405d809603147e580f501a615e40258321061e079403e8019203e1fb42ab80a300ba0fe480f850d064210d42868fd30aae0b244ef80ef011a28ac05489e281a707940258321061e01f400c901f0fda155c2a480a310c6081402e40a38abe09fc2ef407186360c8c6f5827f13be028a025c26100fa012c2c986510fda0aa42868a8300e22532025c50d00fa012c06a80d309790356025832303ca01f407a82610af215f419b80d5059207840c0850d0abe03b41fc89cf0aaa156406d40ed809601f406b831b0646079407a82610af215f419b80d5059207840c0850d0032157c2c386c70cae37ac06d85550946277c4e781b9129241ac08982ad0541036e06b82c90af2164c0c9855b07c603b42db8f43129e09d408540d584fe036c4ef843f01460c6c6f5404b83ca012c2be8839021a062a02ec5870f22062a025c26101ea0b24286857900fa157c13f89510aca0b7c21f8ac501aa047409c808d00ba012a16fc57d03ca106c41c850d0032407c4a6803d0cb109861ed807c83cb079442c807c83cb3f2c03e81e508a2143407a877d0b260a240c08019061e12541fc85870d8e1a4433085d704c2159c19542618b0e1b1c34886610d663a841fd832b093a3c8413085131b1214bc15682431d35098627f842110d907ee30e820e80d7025c03541e580fa1144286852b152a0ed4248407d83ca0fe403e8537003208541e1859f1d41079626e80f5030214dc130850d00fa15e400c8441042a427c15581fb15e60e4203ec0f504c215e429b80190a0a01f41fc80c50592137425288730ace3c8472083c501920fcc1f885ab05c101f626e826101ea0b2429b80190b0e1b4433286cf0d2614142bc81810a120b7c03e81fb09ae12f40f281b90aae12848358aab055a0c7c107824305ba1fe20fdc32306360f8c1f583e680fb141429b807d03f50f9e16485790b26157c6f5855b0946277c0dc80ef1292049c4a881ff93aa28aa03ec53704c2137438c80f5030215e400c85870d9e1a4c36886650a120b7c10a85930a0a0b2417085ab06360c8c6f585dd07ce1554093908700fa347454f84f903fe337a03ec0f50af2049c2af85790b262a940ff821100fa064a076c08101da27a22eec55f0ab617741f842e18646164c2af8e4f09f60f9474e42df85c20b7c37744dda09614da220c5871d3e110436342df89ba3f0a130c537030200642be80c504c20b7c7c585830d8e1b1436886430cae35dc33284bb0bc61aaa0fdc4bd09ae155425081fa85bf21dc29b844f04c20fe40c0801905be3a4a130c87700323e2c2c086d10cca1b1c32b864303021fe4130871885bf1b146bb82df0ff1110622080788bc741b41308af509061cb229bc85f003214dc32586d10b06167e2b388728a6f32bc38c43ff9ef6217a16fce5315e90b3656b8108854b14340a28a2a840b0b7c1028ea08417022c6ef41819eea0602069c55501a642720c0c0f50416060451582e70a1a407c7e587ed086a152425083211152007a145c5550a9e2b2a105cf75041603d20c0c0f503020b0c7ba820b8526082c16641818afa047c15282510301085632d8a0314620bfc0d5418181ea08540c083ff1eea0a4c28684a5054a0a2c172820a851712ec84f82ed07860ab414543ffa096060610a857d10720854327821507f2060400c849508763c3a152c57d023e03d4152821507fe412c1fc84bb094a0064402865b07863c3a25dcfb711850a2e2f18de10a2a0a2a252c6cb1f850ffe2be8215107203d410a83f91c4216ac24a421581ea08543bb821507b715f408f43d788a20a9c25242159eea) (ReplayFast.packedGroup 6 0x32dc5d48065198a3bbc65f8053073207ac0fe810117e204fc01580ab00ce17bc0fc867d197608840138cca83fb31a40028b1b007a02945d48065198a07ac1bc80a90002138c0478081010607bc1368b791842316435f82d683df32dc6348cbb05e21c120f5c12d026204d462c8bf107d63c0a032c005163602945d4800118d20204032812d02622c5462c4065800a2c6c0008c690276330c399862d0cd607ac03282fd0b6232fa0f5ccc318d2000409d87330c4e39640028b1b014a2ea404780688277053c0a68cbb01e309b46104065814a2ea4000854d0ab228d451b802d005632545f880b91ab9001602a8065000a043a05ec13501790016000805518d23bbc65f821b014e32dc0268065184205346618399011e00147368b69196603c411c8cba800b015400240f180aa31a47778cbf0436029c65b8cc3073201340fc85e50009019602a804d18d200042718cc3011e09b465d806517e204440128eef00b632fc2f283990436029c0fc8cb680cb000404080bf01e209641368cbb18d2138c661804701ee36046f58cc519820e5c032812d08ea0c5c4154065829e330c39980650c5232dc0fe80a71751046e20e811a815700042a68559010628d40f381eb0155046e75b8cc08157046c65940059636138c545800480cb01340fc813a800b02ac5d44001821a31a40028b1b00460194662800109c6330c24486050bce17b472c866b09c6330c04780811cea01a41dd8bf1072e13f205ec29517e100160328cc50002138c661808f010202945d48c690912001465e80bd025a04d40988bf118b20a544988193998210741cb81931d6d02f60528ba91986001465e8065198a31a424484e3011e3bf43ad85f8800b001405e8cbe800b330c1cc8c6900ca331400084e30b621a243438e470d7239640f7800506650ae60798c2083df02945d48c691cea2fc4047808100d207bc0968131083a071e4988c5880cb0004661808f00ca32fc0298399038e2ea415c8c69060a32f401784251976332421f86890d0e391c35c8e5909b607bc262841d068d109663480a9196e138c661808f043e053c4ad430585720de4271882a8573071c5d48065197e2c6c661839909c6023c5328a8a84372ea458d802319860e64271808f03fa17cc3408689077611ec6d1841d03df023c0408e7500d22a3429d41c7814a2c6c0538a8f196d0196032810d97520294055c0a718cd01962718cc3011e019465b80a9163602ac35b8ccb021a40ac0c6d019198104366618cc90002138c0478a35146e133c4788cc1072e0eec23d82491742006443a40ab83fa1a22032c00100ca28dc51a8085048604341bb80aa821b1f544b384d50a6100066618cc7000201ae2428c688003331c0008cbf031a2ea463480531986138c08681ef19860e6c0e38b1b015232dc10d8cb300d61a1c72c8dfb192a060c11d41fd89c607f20f7cccb03de32dc0548b1b18d2138c66186ad0d1207f67368a8a83df014c66184e304420434634418d800232fc6638c69014e32dc0298cc309c6063426f8cb2831b029c0528083164e07f44e34001998e00040c68cc1060a0ae45d480a703dd0ae66638001031a330418281c7163602a40f7ccb704422df466541c799860e6c271808f123e138c545418d99860e6c271806b0d121a1c73686b91cb2071c65b80a7015206345d441c79986087c65d81ef17520ae465e81c7017a2c6a15cceb71dfa1074212812d057e31620f7c0a5151e2c6a035c4e31986023c1dd40019986331c1cd8001175202940538cb700d62c6c6348cc3039f01340e7868480d7138c4808cc2800331a46618cc70736138c041853f039e01340008b1b015232dc2cb8cc100d6079c0f781eb057232522cbc04d16360184300453f89c6330c0478dfc89c7330c042834909c633141af8353197a3abc65f453b97e213f614a8cc089c7330c04284e319920d844a28cbc89e304d44888c7289c7330c65f835519910e4e07d8c2085af39d40808bf08573271c6594295825a04c462c80b71d1d07de77d8c58831b2a2c58d4165879e3f4209dc6851b7103d64c189810b5901f603e80f50a6e13f207ac1f708763d5c431859505ae0e4c4318f5700fa079c7988295027606340b282ad0572382407a8dbe82cb01f40ce81db0ea501f603e81650876218c2ca8f5714423cc40fbc8630b2a3d5c21d81f705ae0e4a03ec4e309e214ec03e86c68a773cc41ff858680fb190c798825f032a012c03e44f19e6213f4018818d09e20e4c025819504be1cd415786410392210a27ec7650ff9138e0b28f57087628842ca8862878f0f1c065853a80f7114c03d86b4874f1a341d344df84360432253c4a71055136626f837089a334845398d1f00d62ed2255c0250955111e1a68d9f0cf218c420243fd8aaa155c063425189a209441ae8355160d0946641836f1609090620e846e83d30694514800f8336065c3c94009802e006c00e85930b2a003c26c80090b36117402882510136175471f82cf1bee0ff430e90910a7e0b6459281e91bca079c715824111fe24dc2fe8e351cba0e8431f42518b2a005c00d801d1b56422c2234009802e136428b801709b200742cb859b08ba16542a785470b2637e474a8ebd1c7e002416884fd1b56183c0f184e3099209440ed87608b37166c7518ed5036d165e00b82bb09b3164c03180851bea)))) (q (q (q (ReplayFast.packedGroup 6 0x32f401a8101198a04b423d849300ce32fc1a98399057205344ba80a30c49019e1ba87a4805f00bc01ac09318d100be001802f198a00d46108101025a11ec58d8c6912ea02cc3144035806a00be0338c21005e030c08ccc59000611ec1b38a8b0bd618ac055ca3b18d100be0338c21025a02ac65f834d005e018406140ab98d200bc096800308f6000403485f50c5605c40a8814f198e32ec1d88d7d144a23fc5e34067800600bc096847b00d217d4315897518d1018654580910f1500d607b8cc48007330c001806701563312001c061197a019c6628cc3006a0d24634800306ea03cc65f8c210732053405186850b61028e3108e31066600340714003998631a405080a3198e019c01a83491636000c0988ba91516043408785ed02ce19ac14a89331981000e58d8cc318d2019c01a8349025a04345d48003021d04360508a8b0bce39645364003825a2c6c0518cc700ce33146618035069204dc62c814b0e6618a43138e6d1c3e18140018119083a36841c040a380ce33146618035023604b40868c2101e62c6c634834901463e52086c11b025a330c0338cc5006a0d240ad810d1636049471880e318d2000c4a1410d823604b46618061197a00d41a48375197e0434634411b823631a2092c349013a0e6c2408dfc8237330c0338061197a00d408d8c210692043c1ba8cbf074a257208dccc300ce33142408035069203cc08bcb1b01cf1ab40a880a10d121a2c0e78e6d0c562a2c84c81751752091464a8e57196d01860338cc5198600d41a48117198e12041cd8c6900c230840798b1b00cb42ec2f6866b0d6101860a880a10736120403281b508b610740308c590aa228ba030c0b700c204941dd81610d12088c65d8e39057a039a030c12d026e01845d440658142019208bcc69061e019c01a8117184203cc1c141179986019c6628489014200d41a481170236316405b81631df6064c092411b822e046c6618067198a122451d8ba9026300044b4411b998600d40338cc5091202841a4875b0c59045e0a68cc300ce3314244812d0e6618a43138e471c72387c72c8fbd1dfa32fc5d483b1026e316430d9093083a11c40b48cbb1d660abc4084067998600d408080f718d22c6c6108067197e0dcc65e90bb0bca199c0988cc70236045c62c4131a17617b4335848507361ac208dc3b11182058c4aa8cc0822f42ec2f28e31145d019e63480f7184204040338b1a808f2c6c7368046821b028424283a50c4a25d203fc9691751011e5458ba918ce240c587403598d200d40808b1b008e32f4661807f197a330c85d85ed0cd602640be8cbf0c020632059ce6d1cce332201accc5006a20e40238cbd000236340598cc3069e11bc20e8b1b217617943338eb719820eb43cc84768167331c2be8cc5008e32f40008c690906111c3018cbf06860d1421c8017011215d403188f6808f02cc6628047197e330c1a9882a8167040458d8c6901ee30840238cbf00cf0b546614047806a011c381403580ce00d408780b300020d3a078c00106be0db465e8b1b008e018a01ac067198a330c01a836d018703cc58d403580ce331466180b3018632fc0788cc70902035c300803481e31e945188da0806b330466389dd10963ca401a40c380ce33146618353016620aa05ec5b118d102ce0338591019e019c6628cc318d212244428907110102ae2448c68814b1804660407f86c6040458d4067881e0fac65e8cc307aa019c65f81010c022c6c6608363005242ec17c8e1280cf0fac65e8cc307aa0d2c17b8101163600a470990ba804f0d6c7218a8a800b025c8718068800304340028cc718d2054466184850736138c04783bb0d1618ac0b8802717e231a40008081025a04c40e34027998600146638c69090a0e6c271808f005604d480180688003009c0338c5900022ea40988c688003001400080671d923164013812d18d204bc5f880b90c45019e013812d0002020458a4027804e31a2032c63b0d160f02030d0031df9009e0028cc702a2330c242808f02e200146638cc309c6028a002c00109c6330c0478c690276001465e80611636108401485e50bce17ac03f8e590c56009c62c80651dfa3cb40b88ba908f6029c6d18cb7083a0b6c08c8cbb016603c2032c0650219009e0028cbd09c6018458d84210bca199c01380011986020406181251df6046a032c005197a138c0308b1b08421794333802718d200046618081026202f462c8cc10186049420e8eb680c3009c0028c69000202040528ba900c204c409a8c5917e2030c092803901ba04045184061800a32f466180a5175202a465b8027000231a409d84e31dfa17bc2fc807f0cd62a64665806104da2de41a38c210c223162030c0a9004e138c03081ee804f001465e800118d204ec2718cc3011e04b40328c5900ce02a40528cb7175200bc77e85f50bf218ac3358a991996009c65d82f105b6087c37681730fce17a42448399198a0ddc65f406780ca31640968005197a0004634813b09c6330c0478b1b084200a448285e50bd63cb45d4807f0c56029c0b88cb708f60b6c6d18cbb083a09b408c80b3184101960968005197a330c0328b1b120a0432032c12d000a32f463484e31986023c05480a5196e2ea477e80ab0bee17e42ed866b1532332c0138cbb05b6045a002c00118d204ec661808f000a2c6c05480a5007a) (ReplayFast.packedGroup 6 0xd7c1a98cbd0f4a32fa006ccc7001a009c01f80a3008e131a02dc02300021fac0b48a61178d011e6a78ba8807f331c4158027804e0d240118cc1001a32fc17d839f00a6000c5f8800106f2330c58d8cc90142009402d80470bca18847188335098a23fc65d814f03f225e46598ef102c6059c62c8c21016204bc82f865501c1009e0068cbd069232fc0118cc11986028421f86891c8e3e5a006c02319823bbc65e8cc3014200341a48377163642ec2f6866b203100360018eef07620cfc183800d124e009a006c7d517320032015c9ef08dd00361d8833f060e005c00080031dde106c31b909d08e201d40b18ba90f3e0032011c00317e231a401180971751008e634802b197a330c050802307560eb465f8cc700d60d2c0a8848502e204b41088116804701fc6618c690046000c5f8803f014a32fc6d586011afa10741bb8c59114e2c6a052c07f0046000c0528b1b0422268c055848d016619fa055c0a51636268c108807f0006230433f844d071d0296661802b197a42ec2f28621127101fe6348cc3014200ac65e8cc702a212140358171025a084458d836301cd01ae0158cbd004618a473690bb163601ac0c48cbe80d700ac65e86291c8e24e201fc02b197a0d241a58601197d00ae0018bf1005602ac5d4402b85fe008c021802b007e103c196403f800225fc32f83151f76010c0008075075a378c7d2402b8086000403a897f05fe28dc19385d91459008e00180ad175201ac01b8023007e32f41ba802a807f01fc0568ba900d600dc0008074804702b45d4806b006e000403a80a5198e331465f833700062fc40118c59016204b401f8cbd198612040ab841d199224a426284e1092622fa035c0a500d6331a052c0a5002e3f5a052d027197a02b45d4800100ea01fe0968c6900062fc4662802318b202c40a5893f1985008e0568ba90002008c663807f025a265477d407f998633140118cc7075a10bc6c58cbd00062fc40528c21015e1b6c30386211f7a01fa05ac6890b61029601180a5198d008e6618cc5090202d46348151014205c4316866b00461ab205ac0ad175201ac0968210816710bc0b1890d003604aa056c00317e202ae04b8c68814b10bc0af40a380062fc404bc135001901ae662800317e22c6c01286bb198501a60248381064d00ae17f8e731b55008e1a9822f197d0036661809700062fc40158023198a01a465e835f07b23bf432985f3001a182a034c023198a330c0018bf1005601a46608397000a0dac664406980d208bc6618c69021a2c6c1ba860080d3008c6628cc300062fc40158cbf06a60e6400240238046330c04b800317e200ac0518cbf06ee1804660839700d217bc2fc86670cd60efc0528eef00d5029623d83770c0233046618cbd1d6e1074052806b80d6331a052c7d50762248423840a39986000c5f8802b0732028c65e834b0009028e011800106f237b203fcdab197d018605786711cf100fe6cf86090db500e651585ff203d009e000802711d2009c17e847b1986000c5f88b1b004a027401c833f072a33241b789228073330c58d809d00062fc4012847b00020d241b9805b0bd617b4315866b00720f041ca839d0db2023428f8cca807311ec249803580062fc40b38163184231a462c812f12e9009e0138cbd08f6330c6348035163600bc66084150c0100d61bb86010726330c6608397014211ec0018bf1029a23bc5d48211025a396c4ba402fa1763b7c2204027997a33140018bf107b233242c8801910d1000e001802f006a009c61080b5198623b40798b1b00c201fa013c039007e02dc62c8027197e28d451b8c69198602844b68ccb0d6e2b64344403f807e32f401a8cc506ca332201cc0df005e000c0518b1b0072412c06e40a3806a0154087407f8c462ea2032c0290c09009e01f8cbd006a3314017800308f60d3401383d5089e0fbc05d80651842100c34b86211c620e947cb8a2f198e07dc66040658006009c01f8035146232f4662834d005e11ec0008f2918d231640798b1b0052026402d85eb0c5628ec03f4027806a3314017800112d22ea40328cc10146308407980271635028e0328cc1073e00bc01f8cbd006a33141a688fb148e19e420e8d9b145e245462c4065800200bc4b48ba90662000c23d80a31842019419b8c69014a42bc62c40a595ca28ea051c035198a00fc65e834d005e03cc58d8a8b0bca18846cf8cc71f1e0462032c02f006a331401f8cbd069a000c23d88fb0cf2366c3188a2f080a31640c780b718a500fe661803f197e00d4662802f00020e641a980650d121a14736896917522a2c58d80f3184231a40a680a280cb00fc65f8035017a331201fc035198a00fc58d8375198603c4415403f998601945d4803f00c300d4662836d151617b433585eb0c560244017800308f60eec1cd8397198e330477d80ab18b100fe017800100fe02d461080b718b2054c056800308f6038c71c8629015500d6030803f006a0ac465e4035998600fc0308101163600d41cb80a480cb0004017896880c3040458d8cbf1986131c1cc8035197a0274017800308f600044dd8ba9123e2a2a01fc415000500d6001847b00c900be51b8a35000600bc5d48001007e1972017c003025a00bc65e8035163631a4661810d08a2125462e8eef098d008e58d8cc31992008c1b78060806b31a46618003005e)) (q (ReplayFast.packedGroup 6 0x105c14d82bf20d5010e205850d20f62532009c0b108161434055800b129a128c08180130162040c07b855f0016127c021828b0601010e05880c908161434055894d032a105c1fc89f710fa0f7443440418162102c28680ab0016153c2af855712ae127c49784a30942125c4f68417015a010400f8b5d06021674021883d109a0f1c38a40438a1e0d4439140418aae14344a684a3094227b400f80c701fa004e70e81a2801702ec05680b10946004c021850d097e011424f8435008202d409480ab125e00fc05e858f018616ac176847d152a03f41ca8af917c21c4400582f515ce0a0c55390bb013a08a471740c3807e124205ec49f0a1a02ac49780ad0a660b9c23e879f0e2102ee05680b10086143425f81a1093e02d4055892f081600fc074853304863fb423e8a950b6a1f9c2c782ad1b0502d601f8c5c808700fc62e80b1082e127c024804b00861284055840b18ae004c25180ad0a1a04a421a84dc8167423c25c40b1807e124a056c0ab007e14342af80ad09723f2c2a785570a9200f42478956815b02ac28685ff0a6502ae01f8990814b07145764073974e2eb40e18af0807f01cc286803f016a119c052403f807e01cc7f3850d0abe0204044816302d2059c2348a1501360cbc515852b152a3dd47328b63120602b42d689b70af61234055838901b60a02056c301053612b455187308157233c166403f80e6143401f846708d202964ea8532807f01cc7f3850d016a02240b4809b007e085c7c2403f8a1a157c7ba8e650c0615cc2098b99007e0684060840904e2255a039c50d014a01cc7ff80b280e70294286807320120c3405a82170a5901ce0528073100614dc3b940a59f0a02ac40d8073015a115c2868ef311fe058c10b83d71eea412c05888cf094a104c5af82ed0526158c4fb80a507721b9c84085bc816302ac7798163042e3f9c40d88ff01360f5c825850d0a663dd473281670abe02c42468c63137e379412584cf00d102c67ba850d0abe24ac4d0810680e701cc246850d1f2614cc1da80b112120c340548cb913c6136441540b18a1a01cc29982431f260ed40258451091a113c0ca8019015a115c0558db702ce1b244df8c53142e00643c281d71c0218d2039cfe70a1a02c405580b502c605a404d850d0abe012c03980190a6624ac47a40b59036365a055c50d015614ca058c50d0096157c18080b50b2632e423490d3059215e429584950b96170405840b58a1a02ce1868532816337944df812b20d60aac2ac8deb147a293a056c5131f0902ae23384691b6d029646a873f0f3641bc08a8ca0814736dc15540998ec6025e24e856881270b3c4158525009901fe1558a2680eb26fc80f407383063d72035c19b032e1e52033c00f1415019641488df02da1cfa02dc089010a365a029c089010a022c521404d8a3a0f7c694835d1675011e0d78000807f127c25b894513cd00de0248329081a24d201acedd193500be5f18c4f13ce01243814027903e14dc3c7402581d605647b54023989a3432006c16307fa007a003c083046a4322000c00118d1000e1da85c120e100060518ba90002000c026837e8007001c66184850142008c66083a102a206b40518ba9001a32f4000800719861214050802319820e840a880031842009c01289f3199608841138cb719663a9c0968e90804b330c65f802f098e0d4c012402f8046330417d8e470c26330a013c00719861214050802319821a246c8400380062fc4057800719861214050802319820e841df86891c7239e2006c00101462ea40038cc3090a008c660802f06fd00060038cc3090a02840118cc10742000c5f88349004e32fc0008cbd00660be401783bb16361a241bb866d1f123312000c027197e0d240518ba9000e330c242815100062fc400083751636016c00640278692008c66082fb000e330c24280a107420eec3448e470c25009607d8cc4801b00943028e6f1cd1001e0118cc1000e0e5c6614007801a331c0138047199600fc65d814f001a3314663800317e200040038b1b004a0264302806b0bd608943158ef1006a12246614007808e332c01f8cbb001a331c001800100ca001c01b82251de2059c0854007801a3314663800317e2013c0038053184232fc0338cbd07b201d201bccc7008e332c1da803f1976053c0068cc500062fc40008e8b0bb6028c5d4803700fe04b4097807318b2079c0b1808d046a076465b407f829e19f431287331985011e02380a3175101ae026806a808f00346638047004f009c6614047807e32ec116814f00062fc40238b1b009a009404c806b9c5e1812023c047197a00fc65d822d001a33146638067197e014c661814f0002028424486df00b704b44dd4047807e32ec116814f001a33140018bf107b2011c58d805b009e001c61087c9175201ac03ac02319820be40018bf100660c4c334866f0cce18341c580cd083a04b40978f2918b1016e0068cc5007e32ec0a7822d008e2c6c0018bf100b601ac5d4809321823b8a035c3491a9d016e0068cc5007e32ec02d80658142330a02dc0231982053c11682f900062fc41ec80331c9619b41894047809a0d9c04c8e2f00c900fe0068cc500062fc46618489007e12ac58d403f801a33146618001198e028c5d488ff1996009c01f8cbf0046330417d8cc9149a391c05a403f8762016a013ccc50692) (ReplayFast.packedGroup 6 0x22c1628523171d055e297810e8143028436f410f8062043a0aac5190de5054e6d68fc504b9052e1da85c10d4905062d484b91eea128c21a413b868a2a042bf808b010a3dfa09bc5710b2615742e48b990466049485382751fe23f6c0db413592363242099c16102c63c12092c5711922146c4c4404990fe012409241318a0e1262092c125105904ae32f850d032208ec126852c824b04946e688b8824b15c445c411f87a6157c1fd841e8233063c0ca801900f23c9a024c0191176160c36386430092097a069c019204501a60c38fea80c3053424284f080ab336c66a83a119b6308c6368bf319ae056c2428060806b15c41768549142a0bbc12a812b0b8e144c29489d3006a0fe407e816b022601540ca80d30972003a02ac5710aee158c143827c806b285429e82ef04aa164c2bb85790256171c4e985290a26093c176854b0b76090c2b88549023e223c0928035032a06946f284b7118a01a402a8a6f0c6a07540d7874d0ad2130c0eb40358a9212e42e385210ae215dc2a58b65006a05ac1c280f920563eec1c184a6806b15c40078577111e15e452581e102322b440d780350ad904ae235846d1b6d04962a589cf0429047e50a80d3023e0694286909e823f0bbc29e8243142a158c00c80d3032a06944df850d099615944d080790b021b3431c811b021201540eb411b8af2152c52585448233223c24c87de813b27c4275811913a6006c176846d013904662e3846b08da0bb46db8c9e822f006441a410f80f2161a086c27f0671042e3cf872281e70a6c078c88f01df011c3e040eb8b4e13ec2d382e309d103a670389aa80ff164c22a807e81cf06e42e584d681c7025c3bc40998132223a052c51b0a6101ce03980a515d6072c5d240a583a20292070c55d0b2615c41f340df8686379c6cc40dd8336037a04dc69f1bce0dc203cc09b00f203740248ae081bb141c438409b80160ffc03c801901360124354409b90e2033c07080c900f200646e1850701ba012c0ca82630c961b4474984bb01ba012c65c81950136096a070c07900320384200882b031e065425a86a910e1038603c8019031e0654570825f1f463d4432586d10b060b8465c88c281bf065c3bf40dd9062100445e407980f20fe421d849480f3037403c80dd07f2085403e40dd80fa21bc21e84011056276c43640cd9c762cc2063c24d0a4614b2061c27f055503060cd8263095e0e9c32440bd879e10d205dc0b918a502c60d9859c80130b3c2ca8009070d008e48985110162008c7328f7513ce0bf411f40b19b9a15242b185710ae6407c1598195110602c405e87a68163097c320864d13f1008e45f85111226008c14d857f017602c4060856f0f95030641585110afe197c0dd87cb018e0b3c06180c109da077a063cf670a260304061c53907720fd2060c4ed04cd02f63ee8515099902ee41585111226008c14d80bd01620304707810501750306124804d020a37b410c40bd8d8605a4534852c81773e14001804c816b23147c240b19226204415787ca8047197c0dd851100020c040588591174216342a4901f096e065405a82cf0566000468680230fb2237440e81c91ef902d61b982de8163236c3ed40ad87d20c92055cedd1645028e57f80ef03fd00d62738034813b16ac4ec4095833a126c28481db04be371425886470c8200cc0a086831cc207d40f985010a060a7c04a8133045a0e8c0aa8e508137159c1de4049832a063a021c6030083143473289e706e60bf411f8c4e807f1d341578758803714844e9846d17a1002e00584491282010400584490a1a01142188463001614340228041089200fc021801b1571010e00584490a1a0114020843108c22a547ba8e650092412c19340418a1a3cac020403f8abe143400584d300ba0a9c021803f01360c0c152409b813600fc021800b0abe143426982a700ba16542958a2b01b6294483b409b8a1a002c2248941008900fe005850d0892124423082c1092a157c02184d3054e0b3c01f852b1dc214cc54a8a1d1cca05947778dc90ae60a6c2568698808b0f244f640439666002a01fc00b166600fc2be833c8083002c2248fd7092100fe025800b007e1184232855f0a1a134c2998201014500fe00584490921002e058800b081614342a484b7061e0fe401f80190b0e1b1c348886d1d4a217a01fc55f0016151c2868549097202c420580ab096e3f1405981a3065e105c187819507f21c8c4a98868802714342a48fde801702ac28680b10816002c25b80b31f8a010c05880ab0a1a002c25b84b90026010471680c1081602cc19382fd141a27b420b80ad007e02d402282bb0b9a3bdc239845d0032132446840458abe156c137829a808302c420580ab0a1a002c25b8dad002602cc19384b9141a026c01f858f082e047c4f6855f0ab60bf40568103032a0a6c1388129018214cc8678041003213fa020c50b07961cc2009c50d001612dc058840b015602cc6d68fc50972105c01f80130b1e047c62981a303ce02c420b80ab023e143425b840b01660c9c17e84b9032a2834056847b0a6610b486784d10032142a009c50d001612dc058840b015612e44f680ab1b5a02b42af80b518a6145c083826d0ab5002e058840b015614342a784a30016253400984510512068a009c49f0946143421a80ab0162002c056801300823ca408380430aae))) (q (q (ReplayFast.packedGroup 6 0x14246c14049905613b40d789b301560d5c66b403f800632e4013801b006a14340c2803f0ae203847f48dbf0352144c024804b00aa14dc3a3405580aa017c157804c80bf14dc3b04055905613b41578cd08097012c3ab8b290a322c5c0e98cb48097025c3a840499b7e144c02483090f56025c3a040498a6e1d1c0d782af009a1d8201fc3010536223c34c8001007e06bc29b87ac80371c9465c850d0a56144c02580190036044c13e401b8a1a017c04e80bd0a56144c0028fd313e22ecc770808d1972012c00c888f01c6002c0a48a2b04860fe4190807721121b6418c808f05b20c3c01a802700fa16bc00d804913ee3a9434786950d36192c02a807f02d5015607e80f71d661e7c0aa404b8a1a3f4c4f880031766017c05e8ee1011a14ac8448cb90db200d4013804b00aa029c00dc2d3003611b408d816a814f002c28680031972009c01a805f061e023c04e8fd30db227c45d99089017a0014770808d009614ac289888f01c601540a483f9064201dc18c82d900fa16bc02489f71d4a1a3c34a869b0c96029c03fc4570b7e109c03f81150c3201cc7d381991379029e0b580fd01e1015644785af1496058c0df8103014e0152025c0bd07f232e400180b1009606545ba40bd813a14347e98cb9006a278a053c1af0fa10276415808f8e4a32e4286834905be00d4002800b08361a7a03acfd3011a274c29682330b8901be15a858e80bf143425b8549197212fc6f28279006a18ca01ec7131076213c6d287f0806b143401a84b70a9201ba01ac50d1dc228ac29580a90a42095c5d9803d00be0274174803480bf14347708a2b0152095c01e852b0b7e14845d98a1d13460b642898005161a017c65c807501f203fc0b5811304fa006403c8c8d182200940bb8bc480eb14347708a2b0152095c01e8549000a01d429585211766268c1218b0d00be002c7598c1302521e7c0d8848b02a900f6515850d1dc214ac29080a904ae000c5d98a1d21be0dd418c803d161a009c65c80050b1e006c0b3807f203e012c3f6800d111e03fc077407f8b2626fc08f406f8b26157c25f84b70aaa23aa02fc50d0016106c1bc805f20e612fa001ca39000615e42868027030a01bc03dc2cb0bf63d0a037c50d1fa60b240378a1d0a6501be286806f00fe001403d8de50f1201bc03f807b09660dc4415407b8a1a14ac03785791fa6407c64e807a80ff002c18180050abe029a037c02700de143406d8fd30c7901be286852b197214347e98a2b0be22422013c50d079e32e421a40039972143405e855f0016001465c841b014e15e42c9850d01b60f9c7e982c920d60b2c515852b143a000c1be832100de020c047802702b62462037ccb90af20014005841b0a1a036c835852b0a260b2c515806f0abe029c03f80cf020604fc089808304f9033e14688a901ee40ba053c2c90af2164c4708c1f1dce0a4c0bf903704c1023e65c80a701063ed404740a79fd2143476e8068811f157c2ac854b0b2614342aa84b919720f9c1e88e2306160c3c1e2800500160b2404782ad059628ac1218a1d07020fe403e8d830c3e2032047ce810fd203e407e83808107012c0ab830080f732e4002850d0016164c2af84a9078627b420d883900f6020c0258019060226fc631818711d6356c6b38b59059225bc17d8e37011a352c047862e8107002c286807b000a106c65c83c3010617142918a2b143a238a041cfb500f6106c03e82ad014e020c2998243143a1a7c6c187f2814f299c299407b9c1a14ca002c005145501a618080f2800b033c28687fb000a3b4418e8279081e0dea002c069000a1434067859300e31fec55584a300e101a606b806880e3407c21584b680d314340378069027d01be48180a712fe12fa034c0cf01a214347e987fb071a3b84034800500f601bc0af826b020e437c775406f88a60f2421b81470c6e04e450e807111250016037850d000a0aac84f40058a1a3f4c06887fb067e01a4067880b000a049c0854005809600642ff842d1a2e34845ff8bb514e60e6411b800480d3143403480c38bfe437c25f40698a1a1fec65c844300d211f4415406981a632e40688593019e01a4025901f07d2393c2af83e30b760c8c037800b05363fb470682c913be02340618da31232009a034c3e300d1034e03780d1019e002c501810905363fb470682771ba9034606786f080d3157c03440cf80de15e418085490a1a12e404cc5770ae215e4043c29b1db203c2037c087063a01bc2a480390a1a01bc2a484b90aee021c0ca831d1bce15c42b1855f01a614ac2898099013610b42c983e9125614ca037c08700de14340c0831b01a2112c84f818b12a2033c4b581211b6e14ca068c50d01a20b1c1db89d30a550346043800b00de0c6c191855f0b8a163c290847102ce056c80f84a313be0344006406f863a14342c9855f0aaa156402283cd07ca0a8c1f184b9061603b401c8593022204240378d510b1d033e2868f4505ca132a043c50d0302021c22583c90c6e0fdc74481aa810f05642908087058e36dc5154087819e002c0438e6501ce14340b0858f1b460564290847102ce144c2c9855f150205947e58195137e379463184b708fa0a442aa8a3d07e60fe4208809901620a1a0b2c50d119e12fa0b0c50d0a9212da0adc5931f51056671185490b861714163800b0a1a368c6cb4087810e) (ReplayFast.packedGroup 6 0x24944fe80e901e900a60038029082a42e2014c029061e0df41bd810500322a42014c0290ac2157c22282eb00062ab42c286c70d22195c03e85a50a863a941f088c90f9a22d406480cb0e5e296c6f78390805315842af84451131001e1a485a30b4a16842a18007000601e400c8a9115b610541bb8373020603f44fe892515a62abc07a89ab005242ec703814d0bd6099431590c505b23cb40ba812f15ba27441d88d7d0055001e003801f803e00e42af80110aba1584463889d0f0e1e0a01cc55d0e61007e2af855d0022003c0d285a312820954127853d0b420784502856d005e0b9c149801f141e259484d80771496163c4c5906f009e025427c401f8192158403e855d0abe2d9472a4007800e02a42af855d00220a740d2800f0042225c50081cb11f1001e00f897b0a8214f40468233046a001c2e285a1152900d603c801915b500be2af855d034a019a013c011004725ec2ae829b0abe0694505800f097a1d2c001901700d60adc53c40218abe15740f4401f87660a7200dc363155d004e4c58e0712c900363318e8d0999002e02585988007000c0ab818e801300242bc800380060c02004c57110e9000e48981e51226000a002c0091f4200147f1829900261632004ca390a1a010c515800500060512002c009001600342888a2b0186001432f849f086a2464010400b801215246e640058012127c25084b3000a02d478d4005801200145158203096614447c2849f1226002c10b8b13147200fa005c009001a15242c68dbb122628e408185b2800b00242a78549000a28ac1008a271b76002c2088454800b00242a4854f0a22127c2aa89130abe01740028a270a66094c01184b3001a3e1400d8993003e04844ea807504160ecc06a8f1b0186024a011c65f0a2212fc23c80ea800b00242aa85ab000a10cc2188009093e14447c28a2b1dc20ebc4ea81330a4d002628884b916c228e400480270046244c28890430042197c0178fe91b9a0c64167854b0ae610d47c288c5001a13bc4c9803906f200d201ccdcd070216240008675039606fa017c5950166157c0228a0d1b5a0c9c01790390ae23e145158049070a085c0914009804e008c00584550a22244c0118a390072393c00486e48073373403d8204804f144401382050de1009e821811d0072144484f865f1226002c1f483ed0c06383c6dd80df086a11bc2ba82cf0d3e078c24383da8047144405990430abe28e401180270b2615c47f484f6804f002c51c85111f06244c010846f059e009c01ac52518f9009e51c8419008200e448982cf0a2212e4299824d004e0cec01a40239f5e39f200fc4a10cbe14440cf801f08f212fa010c00b1472008a00dc4ef1e560e12006c65f007a022400680050036002c288846f0b2a01347d8802103422a542af849f0ae605ba026c9130106002c006846f007a0154489865f02d2006c22b85110abe013424f8f75016605bc0ca85630af612b414d8c7500ca371c2dc404d801a00f42888089152900f6006800b0a22016c23b400d997204ac0028511001a00f41078fd313a900f62889061001a04ac002891300161444109804d007a014c238403d800a393c2c9801b1226157c214855b0af215c401e404d8a2204ac002821304a600342a48074801b197c2888435000a393c00d8913011211b40b3816900be0c0401081a120a20134250800d01e6383c0818ba0809b197c2c989130016157c821809912de156c819831f00de1152010c1670102197c2888ec3097e13a42508479137604f400640058a22013476185490016244c7ba80610942239c0a082a90036258c370814b0486094c10380750292058c02f8005161a01a2002c913060200147f880c5053610b441a40058016144425f8f751226079c0348fe9129a2b5c01082850c3201cc00289bd055e1bf2030ca950112014c179404d8a222d8200dc5110aae12e4072801a807b0c04043401b80c200f4030801b0a223f4c0b381fe807b197c2ab8511018e32e40dc8fd312262c3401c80a3053601fa00dc5572086018465c85110a9a3f4c36c8e4f0972154c00581e7011e006c03880bb027a04b40a98a391072106c34f81172059006e2ab90431c9e002c083810907d2106c14b8152800b006c0268aa70df200f40d78004811f197c28880c7197206e47e9891301463fa457f829b0172041a030c00b08de09242ab904300c201fc6f687a5085a20aa03fc5570a222bfc05c80bf065501862a6891300c237344b9829a80c3155c821854d1bda018414b8dbb0822054a030c5110aae02cc489800b00aa0a6c1398deb0ff6018203dc00b023a115203bc1631b2d018620d8b1e80bf15e403d4055889a0aa4086404b856e199432585e105ba097c0e08dae8093014c22f40278a1a030c01a81e30a1a030c27682bb004e13b401f84b31d561434061803502763b74005812d08a6113486d846f085a087434f82a512e2057407e810303ce2be4128858b009208a40d7827b090a0282024cb23175a308c66b809100c100fe28680c3006a04ec23e81e2806b04ec2868edd001600d4226846f07b60134243403585a2009e28682890289006e5dc8bab03962bba002cb1d19a21e5c6664003807e0ab400d8cb90006205427287808007006c0018cb9004e0c040798fe90a1a0614070800b007e0ab401a800500fa01243d18747048e)) (q (ReplayFast.packedGroup 6 0x224402c80050016001c3e680119c1640a40e08abc800f01640028029003e1efa000c005003e001c0018059004200640008011003e1c04014873c80030004036401d80020c9200cc0070013012403280088023032c00e40078002217c00280590022000c3e68caf003219040038d7700163cba00cc01f0dd60fe401288728023016437f802b00320042004c0010011007e0138131003d009e00780268057000c39d402780b204c40158515004e1ef2015c13100062232013c2b70089005601580148043000442f401d80820152006c03d1a9a35ac0268b5a8003000c02c8001003a11ec0068241004e018401a400d800200740168021007631f2000c05f001a012c2a5804900020fc200ed04b10dd002e017805b004a017c03e801d0a26001400585050a5500be0178515111100be28a8033003a00a6574819b0c823df43268daf039229fa00ec7cd0a2a1efc02d802500be0124028800980fa010415040018012000200bc1050001004601c801700223ff423f8f4d15c100660cd871e802f00447fe828f20523df40a8804f0031001e003888c8003016400040158062019a000c03f00a60054000800f002e07ec029800f005200ba00bc001001e2c3c0de81bb0116007437b80468003014c02f8015001e0c9400080030086018c00b8343005a00da021c001010a37d41a280378042340402b8d028043008403487c2803f010c00f402180860082011c043004500a601b802880d3010c1ac4067944200a2032d0150051018673e802880a33734014404b9b7600a2024c573005100ee20680288073010c383403380862002016c043059d006e5ef8028802b106401440139192116445e400580861fe2000c0291ee200a451c80290086006c0008051002a00140458085119e2cc40098d150c020ec41d98d1b1a463d9c115856b1a0e00b47c88049009633ac4e18eab04ae17bc79b8bb0802700540028085119e00e2002c029000a00a400d800100a200540298411143207ec0d28d13067e079c68a801305ee03ec0808d4f007630bc5fd8bb118ee069c0578033135205e42e9402d829e31da00dc029002a2e640148a391db100560148005194e0374653805303ce0054675801b176208340e68b3101f604046178bfb18ee26bc13290350382000200dcd4f039a2cc200ac02900a62a2400a8bb11a9e082410380cd000208c400d8b99037202b400e802e802b00a40f38ca700a600b45cc8253049a018407d810121be018c6178bfb18ee344c00a8017015e26a40dc83430bde000468a82f702f5018601480530822033400081b9003a4074017405f882200a202ec4170051016e809802880b328e4014404380520a64014800500523f8c01f8e1d01ba0164021887280b338740d28ca880ab001c06040478682004a01fcb99005100f601e8047007e2d1a01ecb55007a351a017c34300250036014802f089e383c1208dbb0aea15cc2b185a71f3e0014167800c804b180c014400d801a009463e85d109ce0cea006c0291f3e0032029c5910051002607f8008808b06bc1344035804e00bc207805907de0c5c02d8034807300e40228055166100e60298b36806b00d47eb803880b702dc4b585cf14650166013802f07e1014e0298d2080af0d2c415405586aa20aa029c357105501361b1882a8097015c415404980b220aa023c36f105501161ae882a808713b4415404189e620aa01fc361105500f61b4882a807310cc4364035886e21b2018c44d10d900be225886c80571654436400d8ff2001400188bd1186066c006401f805e00143ff4003800615e47ee8028801f00140144009813620aa001c0090ae2373400485711b76002420880090ae216346dd8005064a000c21181050c65002600180390062003c023829b122600ac7d386410c9a27e4156800916fe025a007c0030a6a286c00485c4800702942bb80031b9a1fbc65c8243001d000e1218135192232e400f846b13aa000c007c00f03ba00aa00fc2430b920ab409a803f1ffe141400f8db7000600d200fcc911ffe16a428285c904860ab42bb851b007e164c1d889891b7a007c0208137006b00d401e40418b920b0c260403fa01200a201ecd83005d00e608c888e801f0464007403582323e6a018c1190f8100be08c8802805704643c14029823221d2013c3c910d9006604f82210031008e3ca85371049008613283591031000e2b88593173204942e48c910a3608f413a8021000636f41d880228007000c06c40238006259a010c003214d007e0018ddc8037000c2d6401987521b7a009c4071055004615b8644800f0c4441540039482000c00887688007157c0f381a50006079c003882b00262b4c4ac8d4f2196249435e801a8027001c415855f0aba0064007893d143e353c808400383ce004c00f80071056168c2af85a50ac21684514802115a607c4001806b15222f2403e849513fa11ec1fc81030dc623bc07a401f800e157c2a0853d0aba050c53b8db3130d004e003855f0ac20c9400980070abe15742b084f503ce07940119053021d004e50981ed14a9001e1a480070052007c054838104aa009c13280110abe15740d2800f005e23e44eb810301fa004a00fc029003e00a4003855d12f600ac0088fed12123c747b988a3111d00ae008802080530d242d185a50b4200a41328031152200d4082810301fa) (q (ReplayFast.packedGroup 1 0x21ca000c00f00060024000805900461f34002800b00210006003802500ba000c0008015000e0024012801d002e0904009800c80130024003c003003e) (ReplayFast.packedGroup 0 0x801b003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30459 : (runProg 6 (evenMask 217) (s30459,get4 s30459 0) p30459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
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
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h43 h64 h76 h80 h84 h90 h93 h102 h104 h107 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R (R (R (R Z4518 u38 38) u43 43) u102 102) u107 107)
  have u5 := (R (R (R (R Z4519 u38 38) u43 43) u102 102) u107 107)
  have u69 := (R (R (R (R Z4520 u38 38) u43 43) u102 102) u107 107)
  have u26 := (R (R (R (R (R Z5364 u38 38) u43 43) u90 90) u102 102) u107 107)
  have u29 := (R (R (R (R (R Z5533 u38 38) u43 43) u93 93) u102 102) u107 107)
  have u53 := (R (R (R (R (R Z5721 u38 38) u43 43) u102 102) u107 107) u117 117)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s30459 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5603 u38 38) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1113,Z6350,Z1113,Z1113⟩,⟨Z2259,(R Z7140 u104 104),Z2259,Z2259⟩,Z3386⟩,⟨⟨(R u71 Z320 71),(R (R Z5732 u38 38) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1381,(R Z6544 u28 28),Z1381,Z1381⟩,⟨Z2459,(R (R Z7459 u80 80) u116 116),Z2459,Z2459⟩,Z3665⟩,⟨⟨(R u76 Z587 76),Z5982,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1694 65),(R Z6782 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u53 Z2741 53) u61 61),(R Z7733 u28 28),(R (R u53 Z2741 53) u61 61),(R (R u53 Z2741 53) u61 61)⟩,Z4961⟩,⟨⟨(R u65 Z840 65),(R Z6162 u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6912 u104 104),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R (R Z3092 u58 58) u64 64),(R (R Z5280 u43 43) u107 107)⟩⟩,⟨⟨⟨Z35,Z5637,Z35,Z35⟩,⟨(R u7 Z1139 7),(R Z6384 u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2300,(R Z7217 u28 28),Z2300,Z2300⟩,Z3446⟩,⟨⟨(R u7 Z343 7),Z5767,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z6594 u116 116),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R u121 Z2541 121),(R Z7512 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3756⟩,⟨⟨Z638,Z6018,Z638,Z638⟩,⟨Z1754,Z6815,Z1754,Z1754⟩,⟨(R u120 Z2859 120),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R Z5007 u38 38) u102 102)⟩,⟨⟨Z909,(R Z6214 u104 104),Z909,Z909⟩,⟨(R u7 Z1992 7),(R Z6942 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3204 126),Z5433⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5672 u43 43) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1175 71),(R Z6432 u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2358 62),(R Z7288 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3563⟩,⟨⟨(R u65 Z428 65),(R (R Z5800 u43 43) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1585,Z6660,Z1585,Z1585⟩,⟨Z2613,(R Z7591 u28 28),Z2613,Z2613⟩,Z3835⟩,⟨⟨(R Z700 u80 80),Z6056,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1814 u67 67),Z6856,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u121 Z2951 121),Z7799,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z5209⟩,⟨⟨(R u20 Z971 20),(R Z6254 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z2055 u56 56),(R Z7025 u116 116),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3257,(R (R Z5462 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5709 u38 38) u102 102),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z6484,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2429,(R Z7381 u116 116),Z2429,Z2429⟩,Z3615⟩,⟨⟨(R Z514 u12 12),Z5855,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6708,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2662 u116 116),(R (R Z7650 u28 28) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3879⟩,⟨⟨(R u71 Z745 71),Z6108,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1830,(R Z6886 u80 80),Z1830,Z1830⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7834 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z5253⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R Z6308 u80 80),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R Z2162 u58 58),(R Z7069 u80 80),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3339,Z5498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5610,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1118,Z6360,Z1118,Z1118⟩,⟨Z2280,(R Z7158 u104 104),Z2280,Z2280⟩,Z3413⟩,⟨⟨(R u71 Z331 71),(R (R Z5738 u38 38) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1389,(R (R Z6552 u28 28) u104 104),Z1389,Z1389⟩,⟨Z2472,(R (R Z7477 u80 80) u116 116),Z2472,Z2472⟩,Z3691⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5992 u28 28),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u65 Z1701 65),(R (R Z6791 u80 80) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u53 Z2781 53) 62),(R Z7737 u28 28),(R u62 (R u53 Z2781 53) 62),(R u62 (R u53 Z2781 53) 62)⟩,Z4981⟩,⟨⟨(R u65 Z849 65),(R Z6176 u80 80),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1888 53),Z6923,(R u53 Z1888 53),(R u53 Z1888 53)⟩,Z3107,Z5290⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5652,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1146 7),(R Z6394 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2322,(R Z7243 u104 104),Z2322,Z2322⟩,Z3471⟩,⟨⟨(R u71 Z366 71),Z5774,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1546 126),(R Z6610 u104 104),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2560,(R (R Z7529 u28 28) u116 116),Z2560,Z2560⟩,Z3778⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z6026,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R Z1761 u102 102),(R Z6837 u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 Z2908 120),(R Z7777 u104 104),(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z5015⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6224,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R Z6961 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3208 126),Z5437⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5679 u43 43) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1199 20),Z6446,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u126 Z2377 126),(R (R Z7297 u28 28) u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3569⟩,⟨⟨Z440,(R (R Z5806 u43 43) u107 107),Z440,Z440⟩,⟨Z1597,Z6672,Z1597,Z1597⟩,⟨Z2623,(R (R Z7595 u28 28) u116 116),Z2623,Z2623⟩,Z3860⟩,⟨⟨Z705,Z6076,Z705,Z705⟩,⟨Z1818,(R Z6861 u116 116),Z1818,Z1818⟩,⟨(R u121 Z2955 121),(R (R Z7810 u104 104) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z5214⟩,⟨⟨(R u20 Z977 20),Z6272,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u121 Z2115 121),(R Z7038 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3261 u128 128),(R (R Z5473 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R (R Z5715 u38 38) u102 102),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R (R Z1363 u25 25) u28 28),Z6500,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨Z2437,(R (R Z7413 u28 28) u80 80),Z2437,Z2437⟩,Z3632⟩,⟨⟨(R u76 Z520 76),Z5958,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1643,(R Z6716 u80 80),Z1643,Z1643⟩,⟨Z2674,(R Z7688 u28 28),Z2674,Z2674⟩,Z3883⟩,⟨⟨(R u71 Z751 71),Z6120,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1834,Z6890,Z1834,Z1834⟩,⟨(R u57 Z3022 57),(R (R Z7844 u104 104) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R (R Z5259 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨Z1077,(R Z6316 u80 80),Z1077,Z1077⟩,⟨Z2173,(R Z7075 u80 80),Z2173,Z2173⟩,Z3353,Z5588⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z5618 u43 43) u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1125,Z6368,Z1125,Z1125⟩,⟨(R u76 Z2284 76),(R Z7168 u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3424⟩,⟨⟨(R u7 Z335 7),(R (R Z5746 u38 38) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1393,(R (R Z6562 u28 28) u116 116),Z1393,Z1393⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z7489,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3708⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z6000,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1726,(R Z6801 u104 104),Z1726,Z1726⟩,⟨(R u126 Z2816 126),(R Z7741 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4991 u38 38) u102 102)⟩,⟨⟨(R u65 Z856 65),Z6184,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z6928,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,(R (R Z3123 u116 116) u128 128),Z5297⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5657 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1161 71),Z6404,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2342,(R (R Z7255 u28 28) u116 116),Z2342,Z2342⟩,Z3503⟩,⟨⟨(R u1 Z392 1),Z5788,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u29 Z1555 29),Z6632,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2585 u58 58),(R Z7564 u116 116),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3801⟩,⟨⟨Z654,Z6034,Z654,Z654⟩,⟨Z1765,(R (R Z6843 u28 28) u104 104),Z1765,Z1765⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z7787 u104 104),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,(R (R Z5027 u43 43) u107 107)⟩,⟨⟨Z943,(R Z6234 u80 80),Z943,Z943⟩,⟨(R u71 Z2021 71),(R (R Z6996 u28 28) u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3230,Z5449⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5692,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 Z1223 120),(R Z6456 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u126 Z2390 126),(R (R Z7302 u80 80) u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3575⟩,⟨⟨(R u76 Z470 76),Z5830,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1602 u93 93),(R Z6680 u104 104),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2652,(R Z7603 u116 116),Z2652,Z2652⟩,Z3864⟩,⟨⟨(R u7 Z714 7),(R Z6084 u104 104),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1822,(R Z6867 u116 116),Z1822,Z1822⟩,⟨(R u121 Z2959 121),Z7820,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z5238 u43 43) u107 107)⟩,⟨⟨(R u20 Z986 20),(R Z6286 u116 116),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u121 Z2128 121),(R Z7058 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3320,(R (R Z5479 u43 43) u107 107)⟩⟩,⟨⟨⟨Z290,(R (R (R (R Z5719 u38 38) u43 43) u102 102) u107 107),Z290,Z290⟩,⟨Z1369,Z6520,Z1369,Z1369⟩,⟨(R Z2449 u107 107),(R (R Z7439 u80 80) u104 104),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3641⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z5966,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6729 u116 116),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u20 Z2681 20),(R Z7713 u104 104),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z4931⟩,⟨⟨(R Z780 u12 12),Z6136,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1838,Z6894,Z1838,Z1838⟩,(R u121 Z3045 121),(R (R Z5263 u38 38) u102 102)⟩,⟨⟨Z1095,(R (R Z6330 u80 80) u104 104),Z1095,Z1095⟩,⟨Z2185,(R Z7097 u28 28),Z2185,Z2185⟩,Z3373,Z5593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5624 u43 43) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,Z6376,Z1129,Z1129⟩,⟨(R u76 Z2288 76),(R Z7186 u116 116),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3430⟩,⟨⟨(R u7 Z339 7),(R (R Z5755 u43 43) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u76 Z1439 76),(R Z6584 u104 104),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2509 57),Z7498,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3729⟩,⟨⟨(R Z621 u5 5),(R Z6010 u104 104),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1741,Z6807,Z1741,Z1741⟩,⟨(R Z2850 u56 56),(R Z7753 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R (R (R Z5003 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R u26 (R u20 Z878 20) 26),(R Z6196 u28 28),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R u7 Z1984 7),(R Z6937 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z5306⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5663 u43 43) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1169 71),Z6416,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2347,(R Z7276 u116 116),Z2347,Z2347⟩,Z3512⟩,⟨⟨(R u65 Z421 65),(R (R Z5794 u43 43) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u29 Z1566 29),(R Z6648 u116 116),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2608 u116 116),(R Z7586 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3824⟩,⟨⟨Z686,(R Z6042 u80 80),Z686,Z686⟩,⟨(R Z1791 u43 43),Z6849,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2945 57),Z7791,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z5042⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6242,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R Z2051 u38 38) u56 56),(R Z7007 u116 116),(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z5456 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5700,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u121 Z1276 121),Z6472,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2404,(R Z7322 u28 28),Z2404,Z2404⟩,Z3594⟩,⟨⟨(R u76 Z481 76),Z5842,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1606,Z6690,Z1606,Z1606⟩,⟨Z2658,(R Z7628 u116 116),Z2658,Z2658⟩,Z3874⟩,⟨⟨(R u7 Z722 7),(R Z6094 u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1826,(R Z6879 u116 116),Z1826,Z1826⟩,⟨(R u121 Z2963 121),(R (R Z7825 u104 104) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z5245⟩,⟨⟨Z1023,(R Z6296 u80 80),Z1023,Z1023⟩,⟨Z2151,(R Z7063 u104 104),Z2151,Z2151⟩,Z3324,Z5489⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z5725 u38 38) u102 102),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1375,(R Z6534 u28 28),Z1375,Z1375⟩,⟨(R Z2453 u107 107),(R (R (R Z7451 u28 28) u80 80) u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3647⟩,⟨⟨(R u76 Z580 76),Z5974,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u1 Z1666 1),Z6757,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u53 Z2729 53),(R Z7724 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z4954⟩,⟨⟨Z811,(R Z6150 u104 104),Z811,Z811⟩,⟨Z1859,Z6898,Z1859,Z1859⟩,(R u121 Z3057 121),Z5275⟩,⟨⟨Z1103,(R Z6338 u80 80),Z1103,Z1103⟩,⟨Z2242,(R Z7126 u116 116),Z2242,Z2242⟩,Z3380,(R (R (R (R Z5599 u38 38) u43 43) u102 102) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5606 u38 38) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1114,Z6352,Z1114,Z1114⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z7143 u116 116),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3388⟩,⟨⟨(R u71 Z321 71),(R (R Z5733 u38 38) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1384,(R Z6546 u28 28),Z1384,Z1384⟩,⟨Z2461,(R (R Z7469 u80 80) u104 104),Z2461,Z2461⟩,Z3666⟩,⟨⟨(R u76 Z588 76),Z5984,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1695 65),(R (R Z6783 u28 28) u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u53 Z2744 53) u61 61),(R Z7734 u28 28),(R (R u53 Z2744 53) u61 61),(R (R u53 Z2744 53) u61 61)⟩,Z4965⟩,⟨⟨(R u65 Z843 65),(R Z6164 u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6918,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5283 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5638,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1141 7),Z6386,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2306,(R Z7225 u116 116),Z2306,Z2306⟩,Z3449⟩,⟨⟨(R u7 Z344 7),Z5768,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z6596 u116 116),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R u121 Z2542 121),(R Z7520 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3757⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z6020,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1758,(R Z6816 u116 116),Z1758,Z1758⟩,⟨(R u120 Z2860 120),(R (R Z7762 u28 28) u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6216 u104 104),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R (R Z6944 u80 80) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3205 126),(R (R Z5434 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5673 u43 43) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,Z6434,Z1182,Z1182⟩,⟨(R u62 Z2360 62),(R Z7290 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3564⟩,⟨⟨(R u65 Z430 65),(R (R Z5801 u43 43) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1586,Z6664,Z1586,Z1586⟩,⟨Z2617,(R (R Z7592 u28 28) u104 104),Z2617,Z2617⟩,Z3854⟩,⟨⟨(R Z701 u80 80),(R Z6062 u28 28),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6858 u104 104),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u121 Z2952 121),(R Z7801 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z5210⟩,⟨⟨(R u20 Z973 20),(R Z6256 u28 28),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z2056 u38 38) u56 56),(R (R Z7029 u104 104) u116 116),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,(R Z3258 u128 128),(R (R Z5463 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5710 u38 38) u102 102),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6486 u116 116),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2430,(R Z7398 u80 80),Z2430,Z2430⟩,Z3616⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5868,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1633,(R Z6712 u116 116),Z1633,Z1633⟩,⟨(R Z2663 u116 116),(R Z7671 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3880⟩,⟨⟨(R u71 Z746 71),(R Z6112 u80 80),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1831,Z6887,Z1831,Z1831⟩,⟨Z3018,(R (R Z7835 u104 104) u116 116),Z3018,Z3018⟩,Z5256⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z6310 u28 28) u80 80),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2164,(R (R Z7072 u28 28) u80 80),Z2164,Z2164⟩,Z3341,Z5502⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5611,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1121,(R Z6362 u28 28),Z1121,Z1121⟩,⟨(R u76 Z2281 76),(R Z7161 u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3415⟩,⟨⟨(R u71 Z332 71),(R (R Z5741 u38 38) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1390,(R Z6554 u28 28),Z1390,Z1390⟩,⟨(R Z2477 u64 64),(R (R (R Z7481 u80 80) u104 104) u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3692⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5994,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u65 Z1703 65),Z6793,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2790 62),(R Z7738 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4984⟩,⟨⟨(R u65 Z851 65),Z6178,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1893 u5 5) u38 38),Z6924,(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,(R (R Z3118 u116 116) u128 128),Z5291⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5654 u38 38) u43 43) u102 102) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1148 7),(R Z6396 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2332,(R Z7246 u116 116),Z2332,Z2332⟩,Z3472⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5777,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z1547 u90 90) u93 93),Z6614,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2576,Z7535,Z2576,Z2576⟩,Z3780⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z6028,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1762,(R Z6839 u28 28),Z1762,Z1762⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z7780 u116 116),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,(R (R Z5021 u43 43) u107 107)⟩,⟨⟨Z917,(R Z6226 u116 116),Z917,Z917⟩,⟨(R u71 Z2016 71),Z6962,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3209 126),Z5438⟩⟩,⟨⟨⟨Z87,Z5680,Z87,Z87⟩,⟨(R Z1206 u56 56),Z6448,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u126 Z2380 126),(R Z7298 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3570⟩,⟨⟨(R u26 Z459 26),(R (R Z5809 u43 43) u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1598,(R Z6674 u104 104),Z1598,Z1598⟩,⟨Z2632,(R Z7596 u28 28),Z2632,Z2632⟩,Z3861⟩,⟨⟨(R u7 Z707 7),Z6078,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1819,(R Z6864 u104 104),Z1819,Z1819⟩,⟨(R u121 Z2956 121),(R Z7813 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z5216⟩,⟨⟨(R u20 Z980 20),(R Z6276 u104 104),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u121 Z2117 121),(R Z7048 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3317,(R (R Z5474 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R (R Z5716 u38 38) u102 102),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨(R (R Z1364 u25 25) u28 28),Z6508,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2441,(R (R Z7418 u80 80) u104 104),Z2441,Z2441⟩,Z3633⟩,⟨⟨(R u76 Z522 76),Z5960,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1654 u128 128),Z6717,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u20 Z2675 20),(R (R Z7692 u28 28) u104 104),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3886⟩,⟨⟨(R Z754 u80 80),Z6124,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1835,(R Z6891 u28 28),Z1835,Z1835⟩,⟨(R u57 Z3029 57),(R (R Z7846 u104 104) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z5260 u38 38) u102 102)⟩,⟨⟨Z1079,(R Z6318 u80 80),Z1079,Z1079⟩,⟨Z2177,(R (R Z7077 u80 80) u104 104),Z2177,Z2177⟩,Z3355,(R (R Z5589 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5619 u43 43) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1126,Z6370,Z1126,Z1126⟩,⟨Z2285,(R Z7173 u80 80),Z2285,Z2285⟩,Z3425⟩,⟨⟨(R u7 Z336 7),(R (R Z5752 u38 38) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u76 Z1426 76),Z6572,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z7490,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3713⟩,⟨⟨Z599,Z6002,Z599,Z599⟩,⟨(R Z1734 u38 38),Z6803,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2825,(R (R Z7743 u28 28) u104 104),Z2825,Z2825⟩,Z4997⟩,⟨⟨Z859,Z6188,Z859,Z859⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6932 u80 80),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u126 (R u121 Z3151 121) 126),Z5301⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5658 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1163 71),Z6408,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2344,(R Z7260 u104 104),Z2344,Z2344⟩,Z3505⟩,⟨⟨(R u1 Z398 1),(R (R Z5789 u43 43) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u29 Z1557 29),(R Z6636 u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2596,(R Z7568 u28 28),Z2596,Z2596⟩,Z3803⟩,⟨⟨Z657,Z6036,Z657,Z657⟩,⟨(R Z1787 u43 43),(R Z6844 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z7788 u104 104),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,Z5029⟩,⟨⟨Z958,(R Z6236 u80 80),Z958,Z958⟩,⟨(R u71 Z2022 71),(R Z6997 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3231,Z5453⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5693,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1224 120),Z6460,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u126 Z2393 126),(R Z7303 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3579⟩,⟨⟨Z473,Z5831,Z473,Z473⟩,⟨(R Z1603 u93 93),(R (R Z6682 u104 104) u116 116),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2655,(R Z7616 u116 116),Z2655,Z2655⟩,Z3866⟩,⟨⟨(R u7 Z716 7),Z6086,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1823,(R Z6874 u104 104),Z1823,Z1823⟩,⟨(R u121 Z2960 121),(R Z7821 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z5239⟩,⟨⟨(R u20 Z989 20),(R Z6288 u116 116),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z2131 u107 107),Z7059,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3321,(R (R Z5480 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R (R (R Z5720 u38 38) u43 43) u102 102) u107 107),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1370,Z6524,Z1370,Z1370⟩,⟨(R Z2450 u107 107),(R (R Z7442 u80 80) u116 116),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3642⟩,⟨⟨(R u76 Z574 76),Z5968,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6732,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u20 Z2682 20),(R Z7716 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z4935⟩,⟨⟨Z782,Z6138,Z782,Z782⟩,⟨Z1846,Z6895,Z1846,Z1846⟩,(R u121 Z3046 121),(R (R Z5266 u38 38) u102 102)⟩,⟨⟨(R Z1098 u30 30),(R (R Z6332 u80 80) u104 104),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2186,(R Z7105 u116 116),Z2186,Z2186⟩,Z3375,Z5596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5631,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1132 7),Z6378,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2289 u107 107),(R Z7193 u80 80),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3441⟩,⟨⟨(R u7 Z340 7),(R (R Z5756 u43 43) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6586,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7499 u116 116),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3733⟩,⟨⟨Z626,(R Z6012 u104 104),Z626,Z626⟩,⟨Z1746,(R Z6808 u28 28),Z1746,Z1746⟩,⟨(R u120 Z2856 120),(R (R Z7754 u28 28) u104 104),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z5004 u38 38) u102 102)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z6200,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u7 Z1986 7),(R Z6938 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3197 126),Z5312⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5667,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1171 71),Z6422,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2348,(R Z7278 u104 104),Z2348,Z2348⟩,Z3531⟩,⟨⟨(R u65 Z422 65),(R (R Z5795 u43 43) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u29 Z1568 29),Z6650,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2610 u116 116),(R Z7588 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3825⟩,⟨⟨Z687,(R Z6044 u80 80),Z687,Z687⟩,⟨Z1794,(R Z6851 u104 104),Z1794,Z1794⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z7792 u116 116),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,Z5046⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6244,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z2052 u38 38),(R Z7017 u104 104),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R (R Z3235 u61 61) u64 64),(R (R Z5457 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5701,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u121 Z1277 121),(R Z6476 u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2423 u43 43),(R Z7353 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3596⟩,⟨⟨Z484,Z5845,Z484,Z484⟩,⟨Z1614,(R Z6694 u116 116),Z1614,Z1614⟩,⟨Z2659,(R Z7630 u116 116),Z2659,Z2659⟩,Z3875⟩,⟨⟨(R u7 Z723 7),(R Z6096 u116 116),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1827,(R Z6881 u116 116),Z1827,Z1827⟩,⟨(R u121 Z2964 121),(R Z7828 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z5246⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),(R Z6298 u80 80),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨(R Z2157 u58 58),Z7064,(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3326,Z5492⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z5727 u38 38) u102 102),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1376,(R Z6536 u28 28),Z1376,Z1376⟩,⟨Z2454,(R (R Z7456 u80 80) u104 104),Z2454,Z2454⟩,Z3651⟩,⟨⟨(R u76 Z581 76),Z5976,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u1 Z1672 1),(R Z6764 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u53 Z2735 53),(R (R Z7725 u104 104) u116 116),(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R (R Z4955 u38 38) u102 102)⟩,⟨⟨(R u1 Z814 1),(R Z6152 u104 104),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6899 u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R u121 Z3059 121),(R (R Z5277 u43 43) u107 107)⟩,⟨⟨Z1105,(R Z6340 u80 80),Z1105,Z1105⟩,⟨Z2253,(R (R Z7132 u28 28) u104 104),Z2253,Z2253⟩,Z3382,(R (R Z5600 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5607 u38 38) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1115,Z6354,Z1115,Z1115⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z7153 u104 104),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,Z3390⟩,⟨⟨(R u71 Z322 71),(R (R Z5736 u38 38) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1387,(R Z6548 u28 28),Z1387,Z1387⟩,⟨Z2463,(R (R Z7472 u80 80) u116 116),Z2463,Z2463⟩,Z3689⟩,⟨⟨(R u76 Z592 76),Z5988,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1698 65),(R Z6786 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2772,(R Z7735 u28 28),Z2772,Z2772⟩,Z4979⟩,⟨⟨(R u65 Z845 65),Z6170,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z6919,Z1871,Z1871⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5284 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5642,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1143 7),Z6390,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2310,(R Z7233 u104 104),Z2310,Z2310⟩,Z3469⟩,⟨⟨(R u71 Z361 71),Z5769,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1541 126),Z6600,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2547 121),(R Z7522 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3762⟩,⟨⟨(R Z647 u69 69),(R Z6022 u116 116),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1759 u102 102),Z6818,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2868,(R (R Z7764 u28 28) u116 116),Z2868,Z2868⟩,(R (R Z5011 u38 38) u102 102)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6218,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),Z6946,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3206 126),Z5435⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5675 u43 43) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1187 20),Z6440,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u62 Z2364 62),(R Z7293 u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3566⟩,⟨⟨(R u65 Z431 65),(R (R Z5802 u43 43) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1588,(R Z6666 u116 116),Z1588,Z1588⟩,⟨Z2619,(R Z7593 u28 28),Z2619,Z2619⟩,Z3858⟩,⟨⟨(R Z702 u80 80),Z6068,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R (R Z1816 u67 67) u107 107),Z6859,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u121 Z2953 121),(R Z7808 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z5211 u38 38) u102 102)⟩,⟨⟨(R u20 Z974 20),Z6260,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2083,(R Z7032 u116 116),Z2083,Z2083⟩,(R Z3259 u128 128),(R (R Z5464 u43 43) u107 107)⟩⟩,⟨⟨⟨Z247,(R (R Z5711 u38 38) u102 102),Z247,Z247⟩,⟨Z1341,(R Z6488 u116 116),Z1341,Z1341⟩,⟨Z2431,(R (R Z7409 u80 80) u116 116),Z2431,Z2431⟩,Z3619⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z5954,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1634,Z6713,Z1634,Z1634⟩,⟨(R Z2664 u116 116),(R Z7676 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3881⟩,⟨⟨(R u71 Z748 71),Z6114,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1832,Z6888,Z1832,Z1832⟩,⟨(R u57 Z3019 57),Z7837,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z5257⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R Z6312 u28 28) u80 80),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨Z2167,(R Z7073 u80 80),Z2167,Z2167⟩,Z3351,Z5508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5615,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1123,(R Z6364 u28 28),Z1123,Z1123⟩,⟨Z2282,(R (R Z7165 u104 104) u116 116),Z2282,Z2282⟩,Z3417⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5742 u38 38) u102 102),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1391,(R Z6558 u28 28),Z1391,Z1391⟩,⟨Z2481,(R (R Z7484 u80 80) u116 116),Z2481,Z2481⟩,Z3696⟩,⟨⟨(R u76 Z596 76),Z5996,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1704 65),Z6795,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z7739 u28 28) u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z4985⟩,⟨⟨(R u65 Z853 65),Z6180,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u117 117),Z6925,(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z1920 u69 69) u102 102) u117 117)⟩,(R (R Z3119 u116 116) u128 128),Z5292⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5655 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1149 7),Z6398,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2334,(R Z7248 u28 28),Z2334,Z2334⟩,Z3475⟩,⟨⟨Z387,Z5778,Z387,Z387⟩,⟨Z1553,Z6620,Z1553,Z1553⟩,⟨(R Z2582 u58 58),(R (R Z7559 u104 104) u116 116),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3787⟩,⟨⟨Z652,Z6030,Z652,Z652⟩,⟨(R Z1763 u102 102),(R Z6840 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7782 u104 104),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R (R Z5022 u43 43) u107 107)⟩,⟨⟨(R u20 Z922 20),(R Z6228 u116 116),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2018 71),(R Z6969 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u126 Z3210 126) u128 128),Z5441⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5685,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 Z1212 120),Z6452,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u126 Z2384 126),(R Z7299 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3572⟩,⟨⟨(R Z462 u12 12),(R (R Z5810 u43 43) u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1600 u93 93),(R Z6676 u104 104),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2635,Z7598,Z2635,Z2635⟩,Z3862⟩,⟨⟨(R u7 Z710 7),Z6080,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1820,Z6865,Z1820,Z1820⟩,⟨(R u121 Z2957 121),(R Z7815 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z5220⟩,⟨⟨(R u20 Z982 20),Z6278,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u121 Z2119 121),Z7054,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3318,(R (R Z5475 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),(R (R (R (R Z5717 u38 38) u43 43) u102 102) u107 107),(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,⟨(R (R Z1365 u25 25) u28 28),Z6512,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨Z2443,(R (R Z7421 u80 80) u116 116),Z2443,Z2443⟩,Z3635⟩,⟨⟨(R u76 Z525 76),Z5962,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6718,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u20 Z2676 20),(R (R Z7695 u28 28) u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩,(R (R Z4425 u38 38) u102 102)⟩,⟨⟨Z774,Z6128,Z774,Z774⟩,⟨Z1836,Z6892,Z1836,Z1836⟩,⟨(R u57 Z3031 57),(R (R Z7848 u104 104) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z5261 u38 38) u102 102)⟩,⟨⟨Z1082,(R Z6324 u80 80),Z1082,Z1082⟩,⟨Z2180,(R Z7078 u80 80),Z2180,Z2180⟩,Z3359,Z5591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5620 u43 43) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1127,Z6372,Z1127,Z1127⟩,⟨(R u76 Z2286 76),Z7179,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3427⟩,⟨⟨(R u7 Z337 7),(R (R Z5753 u43 43) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1427,Z6576,Z1427,Z1427⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z7491 u28 28),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3715⟩,⟨⟨(R u29 Z609 29),Z6004,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R Z1735 u38 38),(R Z6804 u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u53 Z2836 53),(R (R Z7749 u28 28) u104 104),(R u53 Z2836 53),(R u53 Z2836 53)⟩,Z5000⟩,⟨⟨Z864,Z6192,Z864,Z864⟩,⟨Z1977,(R Z6933 u80 80),Z1977,Z1977⟩,(R u126 (R u121 Z3156 121) 126),Z5302⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5661 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1165 71),(R Z6410 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2345,(R Z7263 u116 116),Z2345,Z2345⟩,Z3509⟩,⟨⟨(R u65 Z415 65),(R (R Z5790 u43 43) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1558,Z6644,Z1558,Z1558⟩,⟨Z2605,(R Z7576 u116 116),Z2605,Z2605⟩,Z3806⟩,⟨⟨Z663,Z6038,Z663,Z663⟩,⟨Z1788,(R Z6845 u28 28),Z1788,Z1788⟩,⟨(R u57 Z2939 57),(R (R Z7789 u104 104) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z5035⟩,⟨⟨Z961,Z6238,Z961,Z961⟩,⟨(R u71 Z2023 71),(R (R Z6999 u28 28) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z5454 u38 38) u102 102)⟩⟩,⟨⟨⟨Z141,Z5696,Z141,Z141⟩,⟨(R u120 Z1228 120),Z6462,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2396 u102 102),(R (R Z7305 u80 80) u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3589⟩,⟨⟨(R u76 Z477 76),Z5837,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1604,(R (R Z6684 u104 104) u116 116),Z1604,Z1604⟩,⟨Z2656,(R Z7621 u116 116),Z2656,Z2656⟩,Z3868⟩,⟨⟨(R u7 Z719 7),Z6090,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1824,(R Z6875 u104 104),Z1824,Z1824⟩,⟨(R u121 Z2961 121),(R Z7823 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z5241⟩,⟨⟨(R (R u20 Z991 20) u28 28),Z6292,(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨Z2136,Z7060,Z2136,Z2136⟩,Z3322,Z5481⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R (R (R (R Z5723 u38 38) u43 43) u102 102) u107 107),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1372,(R Z6528 u116 116),Z1372,Z1372⟩,⟨Z2451,(R (R Z7444 u28 28) u80 80),Z2451,Z2451⟩,Z3644⟩,⟨⟨(R u76 Z575 76),(R Z5970 u80 80),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1659,(R Z6733 u80 80),Z1659,Z1659⟩,⟨(R u20 Z2686 20),(R Z7718 u104 104),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z4936⟩,⟨⟨(R Z783 u12 12),Z6144,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1848,(R Z6896 u104 104),Z1848,Z1848⟩,(R u121 Z3048 121),(R (R Z5267 u38 38) u102 102)⟩,⟨⟨(R Z1101 u30 30),(R Z6334 u80 80),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2187,(R Z7116 u116 116),Z2187,Z2187⟩,Z3376,Z5597⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5633,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1135 7),Z6380,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2295,(R (R Z7197 u80 80) u104 104),Z2295,Z2295⟩,Z3443⟩,⟨⟨(R u7 Z341 7),(R (R Z5759 u43 43) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u29 Z1461 29),Z6588,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7503,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3752⟩,⟨⟨Z629,Z6014,Z629,Z629⟩,⟨Z1752,Z6809,Z1752,Z1752⟩,⟨(R u120 Z2857 120),(R Z7755 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R Z5005 u38 38) u102 102)⟩,⟨⟨(R u26 Z882 26),Z6208,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1987 7),(R Z6939 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3198 126),Z5431⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5670,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1172 71),Z6424,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2351 62),(R Z7281 u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3534⟩,⟨⟨(R u65 Z424 65),(R (R Z5796 u43 43) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1571,Z6652,Z1571,Z1571⟩,⟨Z2611,(R Z7589 u28 28),Z2611,Z2611⟩,Z3830⟩,⟨⟨Z696,Z6046,Z696,Z696⟩,⟨Z1797,Z6853,Z1797,Z1797⟩,⟨(R u121 Z2949 121),(R Z7794 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z5050⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6248,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z7020 u116 116),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R Z3237 u61 61),(R (R Z5458 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5707,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6478,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2425,(R Z7358 u28 28),Z2425,Z2425⟩,Z3613⟩,⟨⟨(R Z491 u90 90),Z5846,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6702 u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2660 u116 116),(R Z7643 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3876⟩,⟨⟨(R u7 Z725 7),Z6098,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1828,Z6884,Z1828,Z1828⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7830 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z5247 u38 38) u102 102)⟩,⟨⟨(R u53 (R u29 Z1038 29) 53),(R Z6300 u80 80),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨(R Z2159 u58 58),(R Z7066 u116 116),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3328,Z5493⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5730 u38 38) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1378,(R Z6538 u28 28),Z1378,Z1378⟩,⟨Z2455,(R Z7457 u80 80),Z2455,Z2455⟩,Z3661⟩,⟨⟨(R u76 Z582 76),Z5978,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u65 Z1689 65),(R Z6779 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2738 53),(R Z7726 u104 104),(R u53 Z2738 53),(R u53 Z2738 53)⟩,(R (R Z4957 u43 43) u107 107)⟩,⟨⟨(R u1 Z817 1),Z6154,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6900,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z3071,(R (R Z5278 u43 43) u107 107)⟩,⟨⟨Z1108,(R (R Z6342 u80 80) u116 116),Z1108,Z1108⟩,⟨Z2254,(R Z7133 u28 28),Z2254,Z2254⟩,Z3384,(R (R Z5601 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5608 u43 43) u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1116,Z6356,Z1116,Z1116⟩,⟨Z2279,(R Z7156 u116 116),Z2279,Z2279⟩,Z3412⟩,⟨⟨(R u71 Z330 71),(R (R Z5737 u38 38) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1388,(R (R Z6550 u28 28) u104 104),Z1388,Z1388⟩,⟨Z2467,(R (R Z7474 u80 80) u104 104),Z2467,Z2467⟩,Z3690⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5990 u28 28),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u65 Z1700 65),(R (R Z6788 u80 80) u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u53 Z2777 53) 62),(R (R Z7736 u28 28) u104 104),(R u62 (R u53 Z2777 53) 62),(R u62 (R u53 Z2777 53) 62)⟩,(R (R Z4980 u38 38) u102 102)⟩,⟨⟨(R u65 Z847 65),Z6172,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u53 Z1885 53),(R Z6922 u28 28),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z5287⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5646,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1145 7),Z6392,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2318 u61 61),(R Z7236 u116 116),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3470⟩,⟨⟨(R u71 Z363 71),Z5773,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1542 126),Z6608,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2548 121),(R (R Z7526 u28 28) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3763⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R Z6024 u116 116),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R Z1760 u102 102),(R Z6829 u28 28),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2877 u117 117),(R (R Z7766 u28 28) u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R (R Z5012 u43 43) u107 107)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6220,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R Z6957 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3207 126),Z5436⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5678 u43 43) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1193 20),(R Z6444 u116 116),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u62 Z2367 62),(R Z7294 u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3568⟩,⟨⟨Z436,(R (R Z5805 u43 43) u107 107),Z436,Z436⟩,⟨Z1589,(R Z6668 u116 116),Z1589,Z1589⟩,⟨Z2620,(R Z7594 u28 28),Z2620,Z2620⟩,Z3859⟩,⟨⟨(R Z704 u80 80),Z6070,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R Z1817 u67 67) u107 107),Z6860,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u121 Z2954 121),(R Z7809 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z5213 u43 43) u107 107)⟩,⟨⟨(R u20 Z976 20),Z6268,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u57 Z2089 57),Z7037,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3260 u128 128),Z5468⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5712 u38 38) u102 102),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1358,Z6492,Z1358,Z1358⟩,⟨Z2435,(R Z7412 u80 80),Z2435,Z2435⟩,Z3620⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z5956,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1637,Z6715,Z1637,Z1637⟩,⟨(R u20 Z2670 20),(R Z7683 u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3882⟩,⟨⟨(R u71 Z749 71),Z6118,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1833,Z6889,Z1833,Z1833⟩,⟨(R u57 Z3020 57),(R Z7838 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z5258 u38 38) u102 102)⟩,⟨⟨Z1076,(R Z6314 u80 80),Z1076,Z1076⟩,⟨Z2171,(R Z7074 u80 80),Z2171,Z2171⟩,Z3352,(R (R Z5587 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5617 u43 43) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1124,Z6366,Z1124,Z1124⟩,⟨(R u76 Z2283 76),(R Z7166 u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3422⟩,⟨⟨Z334,(R (R Z5745 u38 38) u102 102),Z334,Z334⟩,⟨Z1392,(R Z6560 u28 28),Z1392,Z1392⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z7486 u80 80) u116 116),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3707⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5998,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1712,(R Z6796 u28 28),Z1712,Z1712⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7740 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z4989⟩,⟨⟨(R u65 Z854 65),Z6182,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u117 117),(R Z6927 u104 104),(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117)⟩,(R Z3120 u128 128),Z5296⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5656 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1158 71),Z6400,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2336,(R (R Z7252 u28 28) u104 104),Z2336,Z2336⟩,Z3501⟩,⟨⟨(R u1 Z389 1),Z5782,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u29 Z1554 29),(R Z6622 u116 116),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2584 u58 58),(R Z7562 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3792⟩,⟨⟨Z653,Z6032,Z653,Z653⟩,⟨(R Z1764 u102 102),(R Z6841 u28 28),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z7785 u116 116),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,(R (R Z5023 u43 43) u107 107)⟩,⟨⟨(R u20 Z926 20),Z6232,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2019 71),(R Z6992 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3211,(R (R Z5445 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5688,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u120 Z1217 120),(R Z6454 u28 28),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u126 Z2386 126),(R Z7300 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3574⟩,⟨⟨(R u76 Z467 76),Z5822,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1601 u93 93),(R Z6678 u104 104),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2651,Z7602,Z2651,Z2651⟩,Z3863⟩,⟨⟨(R u7 Z713 7),(R Z6082 u104 104),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1821,Z6866,Z1821,Z1821⟩,⟨(R u121 Z2958 121),(R Z7818 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z5236 u38 38) u102 102)⟩,⟨⟨(R u20 Z983 20),Z6284,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u121 Z2126 121),Z7055,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3319,(R (R Z5476 u43 43) u107 107)⟩⟩,⟨⟨⟨Z287,(R (R (R (R Z5718 u38 38) u43 43) u102 102) u107 107),Z287,Z287⟩,⟨Z1368,(R Z6516 u104 104),Z1368,Z1368⟩,⟨(R Z2448 u107 107),(R (R Z7429 u80 80) u104 104),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3637⟩,⟨⟨Z531,Z5964,Z531,Z531⟩,⟨(R (R Z1656 u80 80) u128 128),Z6722,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2680,(R Z7700 u104 104),Z2680,Z2680⟩,(R (R Z4926 u38 38) u102 102)⟩,⟨⟨(R Z779 u12 12),(R Z6130 u28 28),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1837,Z6893,Z1837,Z1837⟩,⟨(R u57 Z3033 57),(R Z7849 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z5262 u38 38) u102 102)⟩,⟨⟨Z1088,(R Z6328 u80 80),Z1088,Z1088⟩,⟨Z2183,(R (R Z7080 u80 80) u116 116),Z2183,Z2183⟩,Z3372,Z5592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5623 u43 43) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,Z6374,Z1128,Z1128⟩,⟨(R u76 Z2287 76),(R Z7183 u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3428⟩,⟨⟨(R u7 Z338 7),(R (R Z5754 u43 43) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u76 Z1430 76),Z6580,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2507,(R Z7496 u104 104),Z2507,Z2507⟩,Z3725⟩,⟨⟨(R u29 Z618 29),Z6008,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1740,Z6806,Z1740,Z1740⟩,⟨(R u53 Z2837 53),(R (R Z7752 u28 28) u116 116),(R u53 Z2837 53),(R u53 Z2837 53)⟩,(R (R Z5002 u38 38) u102 102)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z6194 u28 28),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u7 Z1981 7),(R (R Z6936 u28 28) u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 Z3191 62),Z5305⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5662 u38 38) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1167 71),(R Z6412 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2346,(R Z7273 u104 104),Z2346,Z2346⟩,Z3510⟩,⟨⟨(R u65 Z418 65),(R (R Z5791 u43 43) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1560,(R Z6646 u116 116),Z1560,Z1560⟩,⟨(R Z2607 u116 116),(R Z7578 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3823⟩,⟨⟨Z683,Z6040,Z683,Z683⟩,⟨(R Z1790 u43 43),(R (R Z6846 u28 28) u116 116),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2940 57),(R Z7790 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z5036⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6240,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z2024 u104 104),(R Z7004 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R (R Z3233 u61 61) u64 64),(R (R (R (R Z5455 u38 38) u43 43) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z5697,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R Z1229 u84 84),Z6468,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2401,Z7316,Z2401,Z2401⟩,Z3591⟩,⟨⟨(R u76 Z479 76),Z5838,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1605 u93 93),(R Z6688 u104 104),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2657,(R (R Z7625 u104 104) u116 116),Z2657,Z2657⟩,Z3873⟩,⟨⟨(R u7 Z720 7),Z6092,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,(R (R Z6876 u104 104) u116 116),Z1825,Z1825⟩,⟨(R u121 Z2962 121),(R Z7824 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z5242⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R Z6294 u80 80),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z2145,Z7061,Z2145,Z2145⟩,Z3323,Z5487⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R (R (R (R Z5724 u38 38) u43 43) u102 102) u107 107),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1373,Z6532,Z1373,Z1373⟩,⟨(R Z2452 u107 107),(R (R (R Z7448 u28 28) u80 80) u104 104),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3645⟩,⟨⟨(R u76 Z576 76),(R Z5972 u80 80),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u1 Z1663 1),(R Z6746 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2722 53),(R Z7721 u116 116),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z4953⟩,⟨⟨(R Z784 u12 12),Z6148,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1853,Z6897,Z1853,Z1853⟩,(R u121 Z3055 121),(R (R Z5268 u43 43) u107 107)⟩,⟨⟨(R Z1102 u30 30),(R Z6336 u80 80),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2188,(R Z7123 u104 104),Z2188,Z2188⟩,Z3378,(R (R Z5598 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5636,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1137 7),(R Z6382 u104 104),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2297,Z7203,Z2297,Z2297⟩,Z3445⟩,⟨⟨(R u7 Z342 7),(R (R Z5760 u43 43) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z6592,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z7508,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3754⟩,⟨⟨Z632,Z6016,Z632,Z632⟩,⟨Z1753,(R Z6813 u104 104),Z1753,Z1753⟩,⟨(R u120 Z2858 120),(R (R Z7757 u28 28) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z5006 u38 38) u102 102)⟩,⟨⟨Z897,Z6212,Z897,Z897⟩,⟨(R u7 Z1990 7),(R (R Z6941 u80 80) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3199 126),(R (R Z5432 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5671,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1174 71),Z6428,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2354 62),(R (R Z7285 u104 104) u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3550⟩,⟨⟨(R u65 Z427 65),(R (R Z5797 u43 43) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1584,(R Z6656 u104 104),Z1584,Z1584⟩,⟨(R Z2612 u116 116),(R Z7590 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3833⟩,⟨⟨(R Z699 u80 80),Z6052,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z6854 u116 116),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u121 Z2950 121),(R Z7798 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z5056⟩,⟨⟨(R Z969 u67 67),Z6252,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z7022 u104 104),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,Z3254,(R (R Z5459 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R (R (R Z5708 u38 38) u43 43) u102 102) u107 107),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z6480,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2426 u43 43),(R (R Z7360 u28 28) u116 116),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3614⟩,⟨⟨Z493,Z5852,Z493,Z493⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6704 u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2661 u116 116),(R Z7648 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3878⟩,⟨⟨(R u71 Z742 71),Z6104,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1829,Z6885,Z1829,Z1829⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7832 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z5249 u43 43) u107 107)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z6304 u80 80),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R Z2161 u58 58),(R Z7068 u80 80),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3333,Z5497⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z5731 u38 38) u102 102),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1379,(R Z6542 u28 28),Z1379,Z1379⟩,⟨Z2458,(R Z7458 u80 80),Z2458,Z2458⟩,Z3663⟩,⟨⟨(R u76 Z586 76),Z5980,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1692 65),(R Z6780 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u53 Z2740 53) u61 61),(R Z7728 u116 116),(R (R u53 Z2740 53) u61 61),(R (R u53 Z2740 53) u61 61)⟩,Z4960⟩,⟨⟨(R u1 Z823 1),Z6160,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1868 u116 116),Z6901,(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z3079,(R (R Z5279 u43 43) u107 107)⟩,⟨⟨Z1110,(R (R Z6344 u80 80) u116 116),Z1110,Z1110⟩,⟨Z2256,(R (R Z7135 u28 28) u116 116),Z2256,Z2256⟩,Z3385,(R (R Z5602 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30459 ok30459)
